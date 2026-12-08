----------------------------- MODULE LogDrive -----------------------------
EXTENDS Storage, Const, TLC, FiniteSets, FiniteSetsExt, Sequences, SequencesExt

(*
    WeakTail variables (weakTailOp, weakTailRes) are functions [instance -> [driveid -> state]]
    The drive can be a tree, such as the below, with 4 drive ids:

    (0 :> [type |-> STRIPED, childDrives |-> {1, 2, 3}])
    (1 :> [type |-> PRIMITIVE, childDrives |-> {}])
    (2 :> [type |-> PRIMITIVE, childDrives |-> {}])
    (3 :> [type |-> PRIMITIVE, childDrives |-> {}])

    With the above drive configuration, when the 0th drive kicks off a weak tail op,
    it kicks of a weak tail in each child drive. The weak tail of drive 0 will
    complete once the weak tail has completed in drives 1, 2 and 3.

    In this module:
    * T -> contiguous tail
    * N -> non-contiguous tail
    * H -> holeset
*)
 
VARIABLES weakTailOp,
          weakTailRes

\* Auxilliary variables for invariants
VARIABLES writeTrace,
          weakTailTrace,
          tailTrace

traceVars == <<writeTrace, weakTailTrace, tailTrace>>
wtVars == <<weakTailOp, weakTailRes>>
ldVars == <<wtVars, traceVars>>

BlankTailDesc == [N |-> 0, H |-> {}]

BlankWeakTailOp ==
    [state       |-> WT_IDLE,
     remaining   |-> {},
     observed    |-> {},
     result      |-> BlankTailDesc,
     repairHoles |-> {}]

\* ---------------------------------------------------
\* STRIPED DRIVE HELPERS
\* ---------------------------------------------------

Children(d) == Drives[d].childDrives
ChildCount(d) == Cardinality(Children(d))

\* 0-based position of child in ascending drive-ID order.
ChildRank(d, child) ==
    Quantify(Children(d), LAMBDA c : c < child)

\* Returns the immediate child drive, not necessarily a PRIMITIVE.
StripeOf(addr, d) ==
    LET rank == addr % ChildCount(d)
    IN CHOOSE child \in Children(d) :
            ChildRank(d, child) = rank

\* Converts a drive-local addr to the selected child's local addr.
StripeAddr(addr, d) ==
    addr \div ChildCount(d)

\* Converts a child's local addr back to its parent's addr space.
ParentAddr(d, child, addr) ==
    (addr * ChildCount(d)) + ChildRank(d, child)

ParentAddrSet(d, child, addrs) ==
    {ParentAddr(d, child, addr) : addr \in addrs}


\* ---------------------------------------------------
\* GENERAL HELPERS
\* ---------------------------------------------------

\* Recursive operator to determine if an address is written,
\* starting at drive d.
RECURSIVE IsWritten(_,_)
IsWritten(addr, d) ==
    \/ /\ Drives[d].type = PRIMITIVE
       /\ StorageAddrWritten(addr, d)
    \/ /\ Drives[d].type = STRIPED
       /\ LET stripe     == StripeOf(addr, d)
              stripeAddr  == StripeAddr(addr, d)
          IN IsWritten(stripeAddr, stripe)
    \/ /\ Drives[d].type = QUORUM
       /\ Quantify(Drives[d].childDrives, LAMBDA child : IsWritten(addr, child)) >= WQ(d)
       
WrittenAddresses ==
    { addr \in Addresses : IsWritten(addr, 0) }    

RECURSIVE FirstHole(_)
FirstHole(addr) ==
    IF addr >= NumAddresses
    THEN Sentinel
    ELSE IF IsWritten(addr, 0)
         THEN FirstHole(addr + 1)
         ELSE addr

\* The true atomic tail, required for invariants
TrueTail == FirstHole(0)

\* Convert the tail desc to the contig tail, T
T(result) ==
    IF result.H = {} THEN result.N
    ELSE Min(result.H)

\* The weak tail op of an instance is complete once the root drive weak tail is complete
LD_WeakTailDone(i) == weakTailOp[i][0].state = WT_DONE
\* The weak tail result of an instance is the root drive weak tail result
LD_WeakTailResult(i) == weakTailRes[i][0]

\* ---------------------------------------------------
\* TRACE HELPERS
\* Records partial orders and tail history for invariants
\* ---------------------------------------------------

\* Record all changes in the true tail
RecordTrueTail ==
    LET nextTail == (TrueTail)' 
    IN
        tailTrace' = IF nextTail = Last(tailTrace) THEN
                          tailTrace
                     ELSE 
                          Append(tailTrace, nextTail)

RecordWrite(addr) ==
    /\ IF ~writeTrace[addr].started THEN
            writeTrace' = [writeTrace EXCEPT ![addr] =
                               [started           |-> TRUE,
                                writesDoneAtStart |-> WrittenAddresses]]
       ELSE UNCHANGED writeTrace
    /\ RecordTrueTail
    /\ UNCHANGED <<weakTailTrace>>
    
CompletedTailInstances == 
    {i \in Instances : weakTailOp[i][0].state = WT_DONE}
        
RecordTailStart(i) ==
    /\ weakTailTrace' = [weakTailTrace EXCEPT ![i] = 
                            [tailTraceStart     |-> Len(tailTrace),
                             tailTraceStop      |-> 0,
                             writesDoneAtStart  |-> WrittenAddresses,
                             writesStartedAtEnd |-> {},
                             tailsDoneAtStart   |-> CompletedTailInstances]]
    /\ UNCHANGED <<tailTrace, writeTrace>>
    
RecordTailStop(i) ==
    /\ weakTailTrace' = [weakTailTrace EXCEPT ![i].tailTraceStop = Len(tailTrace),
                                              ![i].writesStartedAtEnd = {a \in Addresses : writeTrace[a].started}]
    /\ UNCHANGED <<tailTrace, writeTrace>>

MaybeRecordTailStop(i, d) ==
    IF d = 0 THEN
        RecordTailStop(i)
    ELSE
        UNCHANGED traceVars

\* ---------------------------------------------------
\* WINDOW HELPERS
\* The K that each drive's weakTail is called with
\* ---------------------------------------------------

\* The drive that has d as a child. The root (0) has no parent.
ParentDrive(d) == CHOOSE p \in DriveIDs : d \in Children(p)

(*
  The K that drive d's weakTail is called with, following the paper:

  * the root gets WindowSize;
  * a QUORUM passes its own K to each child drive (Section 3.4);
  * a STRIPED drive passes K/S to each stripe (Algorithm 1, line 11).
*)
RECURSIVE DriveWindow(_)
DriveWindow(d) ==
    IF d = 0 THEN WindowSize
    ELSE LET p == ParentDrive(d)
         IN IF Drives[p].type = STRIPED
            THEN DriveWindow(p) \div ChildCount(p)
            ELSE DriveWindow(p)

\* Constant-level and zero-arity, so TLC computes it once at startup rather
\* than on every scan step.
DriveK == [d \in DriveIDs |-> DriveWindow(d)]

(*
  The local addresses reachable on drive d, given global Addresses = 0..(NumAddresses - 1):

  * the root gets Addresses;
  * a QUORUM passes its address set unchanged to each child drive;
  * a STRIPED drive passes each child only the local addresses mapped to it.
*)
RECURSIVE DriveAddrSet(_)
DriveAddrSet(d) ==
    IF d = 0 THEN Addresses
    ELSE LET p == ParentDrive(d)
         IN IF Drives[p].type = STRIPED
            THEN {StripeAddr(a, p) : a \in {x \in DriveAddrSet(p) : StripeOf(x, p) = d}}
            ELSE DriveAddrSet(p)

DriveAddresses == [d \in DriveIDs |-> DriveAddrSet(d)]

\* The two variant switches (declared in Const.tla).
ASSUME /\ UseUnionMaxStripes \in BOOLEAN
       /\ UseAlg3LiteralQuorumN \in BOOLEAN

\* Algorithm 1, line 10: assert K mod S = 0, at every striped level.
ASSUME \A d \in DriveIDs :
           Drives[d].type = STRIPED => DriveK[d] % ChildCount(d) = 0


\* ------------------------------------------------------------
\* ACTIONS
\* ------------------------------------------------------------    

(*
    ACTION: LD_Write

    Write a non-specific value to this address. For logdrives
    composed of quorum/stripe + primitives, this action writes
    to a single primitive at a time. Thus if there are three primitives,
    then this action will be invoked three times (once per primitive).
*)
RECURSIVE Write0(_,_,_)
Write0(i, d, addr) ==
    \/ /\ Drives[d].type = PRIMITIVE
       /\ StorageWrite(addr, d)
    \/ /\ Drives[d].type = STRIPED
       /\ LET stripe     == StripeOf(addr, d)
              stripeAddr  == StripeAddr(addr, d)
          IN Write0(i, stripe, stripeAddr)
    \/ /\ Drives[d].type = QUORUM
       /\ \E child \in Drives[d].childDrives :
              Write0(i, child, addr) 

LD_Write(i, addr) ==
    /\ Write0(i, 0, addr)
    /\ RecordWrite(addr)
    /\ UNCHANGED <<weakTailOp, weakTailRes>>

(*
    ACTION: LD_StartWeakTail

    Updates the state of each logdrive in the tree:
     * PRIMITIVE drives are set to WT_SCANNING (kicks off an unordered scan)
     * STRIPED/QUORUM are set to WT_CHILD (waiting on child weak tails)

    For invariant checking, the true atomic tail and some partial
    order info is logged. 

    Note this abstract spec scans each primitive's reachable local address
    space (DriveAddresses[d]), rather than using the §3.2 read-max + window
    scan.
*)

LD_StartWeakTail(i) ==
    /\ weakTailOp[i][0].state = WT_IDLE
    /\ weakTailOp' = [weakTailOp EXCEPT ![i] =
                        [d \in DriveIDs |->
                            IF Drives[d].type = PRIMITIVE THEN
                                IF DriveAddresses[d] = {}
                                THEN [BlankWeakTailOp EXCEPT !.state = WT_DONE]
                                ELSE [BlankWeakTailOp EXCEPT !.state = WT_SCANNING,
                                                             !.remaining = DriveAddresses[d]]
                            ELSE [BlankWeakTailOp EXCEPT !.state = WT_CHILD]]]
    /\ RecordTailStart(i)
    /\ StorageStutter
    /\ UNCHANGED weakTailRes

(*
    ACTION: LD_DriveWeakTail

    Drive a started weak tail forwards. It starts by executing
    sub-actions of PRIMITIVE drives, until enough weak tails have
    completed for STRIPED/QUORUM drives to compute their weak tails.
    Essentially a bottom-up approach to modeling weak tails.

    This action has the following sub-actions:
        * Primitive
            * ObserveOne(i, d)
        * Striped
            * ComputeStripedWeakTail(i, d)
        * Quorum
            * ComputeQuorumWeakTail(i, d)
*)

(*
    SUB-ACTION: ObserveOne

    A single address is read in one PRIMITIVE logdrive. If it is the 
    last address to read, then the tailDesc is computed and
    stored in weakTailRes, and the weak tail of this drive is complete.
*)

\* window is the K this primitive's weakTail was called with (DriveK[d]).
CalculateTail(observed, window) ==
    LET tail  == IF observed = {} THEN 0 ELSE Max(observed) + 1
        first == MaxVal(0, tail - window)
    IN
        [N |-> tail,
         H |-> first..(tail - 1) \ observed]

ObserveOne(i, d) ==
    /\ Drives[d].type = PRIMITIVE
    /\ weakTailOp[i][d].state = WT_SCANNING
    /\ \E addr \in weakTailOp[i][d].remaining :
        LET remaining2 == weakTailOp[i][d].remaining \ {addr}
            observed2  == IF StorageAddrWritten(addr, d)
                          THEN weakTailOp[i][d].observed \union {addr}
                          ELSE weakTailOp[i][d].observed
            result     == CalculateTail(observed2, DriveK[d])
        IN  IF remaining2 = {} THEN
                /\ weakTailOp' = [weakTailOp EXCEPT ![i][d] = [BlankWeakTailOp EXCEPT !.state = WT_DONE]]
                /\ weakTailRes' = [weakTailRes EXCEPT ![i][d] = result]
                /\ MaybeRecordTailStop(i, d)
            ELSE
                /\ weakTailOp' = [weakTailOp EXCEPT 
                                       ![i][d].state = WT_SCANNING,
                                       ![i][d].remaining = remaining2,
                                       ![i][d].observed  = observed2]
                /\ UNCHANGED <<weakTailRes, traceVars>>
    /\ StorageStutter                        

(*
    SUB-ACTION: ComputeStripedWeakTail

    All child logdrives of a StripedLogDrive have completed their weak
    tail ops. Now the StripedLogDrive computes its own tail result based
    on the child results, using one of two merges:

    * MergeStripes (UseUnionMaxStripes = FALSE) is the paper's Algorithm 1
      (Appendix A.3) as published. It is unsafe: under a QUORUM parent it
      can report an acknowledged write as a hole, violating
      LD_WeakTailRangeGuarantee (B1). Its hole set is also not clipped
      below N, so T can be overstated on a striped drive with no quorum
      above it.
    * MergeStripesUnionMax (UseUnionMaxStripes = TRUE) is a correction
      that departs from the paper.

    The paper's Section 3.3 prose describes a different merge again (the
    max of the stripe tails plus the union of the hole sets, B2). It is not
    modeled here.

    Algorithm 1 also calls each stripe's weakTail with K/S (see DriveK).
*)

(*
    MergeStripes: the paper's Algorithm 1.
    The paper's sentinel handling (seeding the min with SN, skipping stripes
    whose N reached the local sentinel, and dropping holes at or above it)
    is omitted as a bounded-model abstraction.

    * N is the min child N, where each child N is converted to this 
    parent's address space.
    From the paper:
    𝑇cand ← {𝑆𝑁 }
    for 𝑖 ← 0 to 𝑆 − 1 do
      if N(𝑖)obs < 𝑁 then
        𝑇cand ← 𝑇cand ∪ { 𝑆·N(𝑖)obs + 𝑖 }
      end if
    end for
    N glob obs ← min 𝑇cand    
    
    * H is the union of the child H, converted to this parent's
    address space.
    From the paper (substitute i for stripe) :
    for 𝑖 ← 0 to 𝑆 − 1 do
      for all 𝑎 ∈ H(𝑖)obs with 𝑎 < 𝑁 do
        H glob obs ← H glob ∪ { 𝑆 · 𝑎 + 𝑖 }
      end for
    end for
*)

MergeStripes(i, d) ==
    [N |-> Min({ParentAddr(d, stripe, weakTailRes[i][stripe].N) : 
                    stripe \in Drives[d].childDrives}),
     H |-> UNION {ParentAddrSet(d, stripe, weakTailRes[i][stripe].H) : 
                    stripe \in Drives[d].childDrives}]

(*
  MergeStripesUnionMax: a correction to Algorithm 1, not from the paper.

  Each stripe's result says exactly which of its own local addresses are
  written: local address a is written iff a < N /\ a \notin H. The union-max
  merge rebuilds the parent's view from the union of those written sets.

  * N is one past the highest written parent address across all stripes,
    a MAX over stripes. Algorithm 1 takes the MIN of the stripes' N values,
    which hides written addresses above the lowest stripe tail (B1).

  * H is every parent address in the window below N that its own stripe
    reports as unwritten. That includes addresses at or above the owning
    stripe's N, which a plain union of stripe hole sets misses (B2), and it
    never includes anything at or above the parent's N (the clipping issue).
*)

\* One past the highest parent address written in this stripe, or 0 if the
\* stripe has nothing written. A child's N - 1 is always written, since N is
\* one past its highest written address (or the bottom of an all-written
\* prefix, for a quorum child with nothing written in its window).
StripeTop(i, d, stripe) ==
    LET n == weakTailRes[i][stripe].N
    IN IF n = 0 THEN 0
       ELSE ParentAddr(d, stripe, n - 1) + 1

\* TRUE if the stripe owning parent address addr reports it unwritten.
StripeReportsUnwritten(i, d, addr) ==
    LET stripe    == StripeOf(addr, d)
        localAddr == StripeAddr(addr, d)
    IN \/ localAddr >= weakTailRes[i][stripe].N
       \/ localAddr \in weakTailRes[i][stripe].H

MergeStripesUnionMax(i, d) ==
    LET globalN == Max({StripeTop(i, d, s) : s \in Children(d)})
        first   == MaxVal(0, globalN - DriveK[d])
    IN [N |-> globalN,
        H |-> {addr \in first..(globalN - 1) :
                   StripeReportsUnwritten(i, d, addr)}]

\* UseUnionMaxStripes selects the merge (see the SUB-ACTION comment above).
ComputeStripedWeakTail(i, d) ==
    /\ Drives[d].type = STRIPED
    /\ \A child \in Drives[d].childDrives :
          weakTailOp[i][child].state = WT_DONE
    /\ LET result == IF UseUnionMaxStripes
                     THEN MergeStripesUnionMax(i, d)
                     ELSE MergeStripes(i, d)
       IN /\ weakTailOp' = [weakTailOp EXCEPT ![i][d].state = WT_DONE]
          /\ weakTailRes' = [weakTailRes EXCEPT ![i][d] = result]
          /\ MaybeRecordTailStop(i, d)
          /\ StorageStutter

(*
    SUB-ACTION: ComputeQuorumWeakTail

    A quorum QF of child logdrives have completed their weak tail ops. 
    Now the QuorumLogDrive computes its own tail result based on the child results.
    
    First the max N of the child weak tails is determined. This dictates the
    write window. Each address in the window is iterated over to determine it's
    global status (written or unwritten). 
    
    Global status computed for each address:
    * Unwritten count >= RQ then it is globally unwritten.
    * Written count >= WQ, then it is globally written
    * Else, we don't know, so we treat it as written and repair it (writing to WQ)
    
    This sub-action itself has three sub-sub-actions:
    1. MergeQuorum (compute the quorum weak tail result)
    2. Repair write
    3. Repairs complete
*)

ComputeGlobalStatus(i, d, driveIds, first, last) ==
    [addr \in first..last |->
        LET countUnwritten == Quantify(driveIds, LAMBDA child : 
                                    \/ addr >= weakTailRes[i][child].N
                                    \/ addr \in weakTailRes[i][child].H)
            countWritten   == Quantify(driveIds, LAMBDA child : 
                                    /\ addr < weakTailRes[i][child].N
                                    /\ addr \notin weakTailRes[i][child].H)
        IN CASE countUnwritten >= RQ(d) -> [state |-> UNWRITTEN, repair |-> FALSE]
             [] countWritten >= WQ(d) -> [state |-> WRITTEN, repair |-> FALSE]
             [] OTHER -> [state |-> WRITTEN, repair |-> TRUE]]

\* The paper states that it is the lowest unwritten address where every higher
\* address is also unwritten. In TLA+, it is more efficient to compute it
\* in terms of the highest written address + 1, or the first address in the window
\* if all are unwritten.
\* With UseAlg3LiteralQuorumN = TRUE, N is computed as Algorithm 3's text reads
\* literally: the smallest address in the window with everything above it
\* unwritten, which is the highest written address itself (B4).
GlobalN(first, gStatus) ==
    IF \E a \in DOMAIN gStatus : gStatus[a].state = WRITTEN THEN
        \* One past the highest written address (or the address itself, for B4)
        (IF UseAlg3LiteralQuorumN THEN 0 ELSE 1) + CHOOSE a \in DOMAIN gStatus :
                  /\ gStatus[a].state = WRITTEN
                  /\ \A b \in DOMAIN gStatus :
                         gStatus[b].state = WRITTEN => b <= a
    ELSE
          first

MergeQuorum(i, d, completed) ==
    LET maxN      == Max({weakTailRes[i][child].N : child \in completed})
        first     == MaxVal(0, maxN - DriveK[d])
        last      == maxN - 1
        globalStatus == ComputeGlobalStatus(i, d, completed, first, last)
        globalN   == GlobalN(first, globalStatus)
        holeSet   == {addr \in DOMAIN globalStatus : /\ addr < globalN
                                                     /\ globalStatus[addr].state = UNWRITTEN}
        repairSet == {addr \in DOMAIN globalStatus : /\ globalStatus[addr].state = WRITTEN
                                                     /\ globalStatus[addr].repair = TRUE}
        result    == [N |-> globalN, H |-> holeSet]
    IN IF repairSet = {} THEN 
            /\ weakTailOp' = [weakTailOp EXCEPT ![i][d].state = WT_DONE]
            /\ weakTailRes' = [weakTailRes EXCEPT ![i][d] = result]
            /\ MaybeRecordTailStop(i, d)
       ELSE
            /\ weakTailOp' = [weakTailOp EXCEPT ![i][d] =
                                    [BlankWeakTailOp EXCEPT !.state       = WT_REPAIR,
                                                            !.result      = result,
                                                            !.repairHoles = repairSet]]
            /\ UNCHANGED <<weakTailRes, traceVars>>

ComputeQuorumWeakTail(i, d) ==
    /\ Drives[d].type = QUORUM
    /\ \* CASE 1 - FQ of child weak tails is complete, so compute the weak tail
       \/ /\ weakTailOp[i][d].state = WT_CHILD
          /\ Quantify(Drives[d].childDrives, LAMBDA c : weakTailOp[i][c].state = WT_DONE) >= FQ(d)
          /\ LET completed == {c \in Drives[d].childDrives : weakTailOp[i][c].state = WT_DONE}
             IN /\ MergeQuorum(i, d, completed)
                /\ StorageStutter
       \* CASE 2 - In hole repair, perform one repair write 
       \/ /\ weakTailOp[i][d].state = WT_REPAIR
          /\ \E addr \in weakTailOp[i][d].repairHoles :
                /\ Write0(i, d, addr)
                /\ RecordWrite(addr)
          /\ UNCHANGED wtVars  
       \* CASE 3 - In hole repair, and all holes repaired, finish the op
       \/ /\ weakTailOp[i][d].state = WT_REPAIR
          /\ \A addr \in weakTailOp[i][d].repairHoles : IsWritten(addr, d)
          /\ weakTailOp' = [weakTailOp EXCEPT ![i][d] = [BlankWeakTailOp EXCEPT !.state = WT_DONE]]
          /\ weakTailRes' = [weakTailRes EXCEPT ![i][d] = weakTailOp[i][d].result]
          /\ MaybeRecordTailStop(i, d)
          /\ StorageStutter

(*
    ACTION-ROOT of DriveWeakTail

    Recursively call sub-actions of the logdrive(s).
*)

RECURSIVE DriveWeakTail0(_,_)
DriveWeakTail0(i, d) ==
    /\ weakTailOp[i][d].state /= WT_DONE
    /\ \/ /\ Drives[d].type = PRIMITIVE
          /\ ObserveOne(i, d)
       \/ /\ Drives[d].type = STRIPED
          /\ \/ \E child \in Drives[d].childDrives : DriveWeakTail0(i, child)
             \/ ComputeStripedWeakTail(i, d)
       \/ /\ Drives[d].type = QUORUM
          /\ \/ \E child \in Drives[d].childDrives : DriveWeakTail0(i, child) 
             \/ ComputeQuorumWeakTail(i, d)

LD_DriveWeakTail(i) ==
    /\ weakTailOp[i][0].state \notin {WT_IDLE, WT_DONE}
    /\ DriveWeakTail0(i, 0)

(*
    ACTION: LD_Stutter
    
    No changes occur in the logdrive (only elsewhere)
*)
LD_Stutter ==
    /\ StorageStutter
    /\ UNCHANGED ldVars

\*********************************************************************
\* Properties
\*********************************************************************

\* All properties apply to the root logdrive (0) only.

\* INV: LD_WeakTailRangeGuarantee
\* The derived contiguous tail of a weakTail result lies between
\* the true tail when the weak tail started (Tstart) and the true
\* tail when the weak tail finished (Tstop)
LD_WeakTailRangeGuarantee ==
    \A i \in Instances :
        weakTailOp[i][0].state = WT_DONE =>
            LET tail      == T(weakTailRes[i][0])
                Tstart == tailTrace[weakTailTrace[i].tailTraceStart]
                Tstop  == tailTrace[weakTailTrace[i].tailTraceStop]
            IN
                tail >= Tstart /\ tail <= Tstop

\* INV: LD_WeakTailMonotonicity
\* Given two non-overlapping completed weak tails, wt1 and wt2,
\* the derived contiguous tail T of wt2 cannot be lower than 
\* that of wt1 (given wt1 completed before wt2 started)
LD_WeakTailMonotonicity ==
    \A i \in Instances :
        weakTailOp[i][0].state = WT_DONE =>
            \A i0 \in weakTailTrace[i].tailsDoneAtStart :
                T(weakTailRes[i][0]) >= T(weakTailRes[i0][0])

(* 
    INV: LD_WeakTailIsRealTimeConsistent
    
    This invariant should be violated, demonstrating that LogDrive weakTail
    is not linearizable!

    A weakTail result partitions addresses into:
      included: addr < N and addr \notin H
      excluded: addr >= N or addr \in H

    Because each address has at most one write, this also partitions the write
    operations. For the result to have a valid linearization point, its included
    writes must form a prefix of some total order that preserves real-time
    precedence. Consequently, if an included write has a real-time predecessor,
    that predecessor must also be included.

    For example, suppose write(2) completes before write(1) starts:

        write(2) -> write(1)

    The candidate linearization points for weakTail are:

        | write(2), write(1)   included {},     excluded {1, 2}
        write(2) | write(1)    included {2},    excluded {1}
        write(2), write(1) |   included {1, 2}, excluded {}

    The following execution produces a result that corresponds to none of
    those candidate points:

        1. weakTail starts
        2. weakTail reads address 2 as unwritten
        3. write(2) completes
        4. write(1) starts
        5. write(1) completes
        6. weakTail reads address 1 as written
        7. weakTail returns [N |-> 2, H |-> {}]

    This result has included = {1} and excluded = {2}. However,
    WriteBefore(2, 1) is true, so write(2) must precede write(1) in every valid
    total order. There is therefore no valid linearization point that includes
    write(1) while excluding write(2).

    For every excluded/included pair, ~WriteBefore(ex, inc) must therefore
    hold. The negation intentionally permits overlapping writes, whose order
    may be chosen when constructing the total order.
*)
WriteBefore(a, b) ==
    a \in writeTrace[b].writesDoneAtStart

WeakTailIncluded(i, addr) ==
      /\ addr < weakTailRes[i][0].N
      /\ addr \notin weakTailRes[i][0].H
      
WeakTailExcluded(i, addr) ==
    ~WeakTailIncluded(i, addr)  

LD_WeakTailIsRealTimeConsistent ==
    \A i \in Instances :
        weakTailOp[i][0].state = WT_DONE =>
            \* Writes completed before weakTail started must be reported written.
            /\ \A addr \in weakTailTrace[i].writesDoneAtStart : WeakTailIncluded(i, addr)
            \* Writes reported written must have started before weakTail completed.
            /\ \A addr \in Addresses : 
                    WeakTailIncluded(i, addr) =>
                        addr \in weakTailTrace[i].writesStartedAtEnd
            \* No excluded write can be a real-time predecessor of an included write
            /\ \A ex, inc \in Addresses :
                (/\ WeakTailExcluded(i, ex)
                 /\ WeakTailIncluded(i, inc)) =>
                    ~WriteBefore(ex, inc)

\*********************************************************************
\* Types and type correctness
\*********************************************************************

TailDescType == [N: Tails, H: SUBSET Addresses]

WeakTailTraceType ==
    [tailTraceStart: 0..(NumAddresses + 1),
     tailTraceStop: 0..(NumAddresses + 1),
     writesDoneAtStart: SUBSET Addresses,
     writesStartedAtEnd: SUBSET Addresses,
     tailsDoneAtStart: SUBSET Instances]
     
BlankWeakTailTrace ==
    [tailTraceStart     |-> 0,
     tailTraceStop      |-> 0,
     writesDoneAtStart  |-> {},
     writesStartedAtEnd |-> {},
     tailsDoneAtStart   |-> {}]

WriteTraceEntryType ==
    [started : BOOLEAN, writesDoneAtStart : SUBSET Addresses]

WeakTailOpType ==
    [state       : {WT_IDLE, WT_CHILD, WT_SCANNING, WT_REPAIR, WT_DONE},
     remaining   : SUBSET Addresses,
     observed    : SUBSET Addresses,
     result      : TailDescType,
     repairHoles : SUBSET Addresses]
     
LD_TypeOK ==
     /\ StorageTypeOK
     /\ weakTailOp \in [Instances -> [DriveIDs -> WeakTailOpType]]
     /\ weakTailRes \in [Instances -> [DriveIDs -> TailDescType]]
     /\ tailTrace \in Seq(Tails)
     /\ Len(tailTrace) <= NumAddresses + 1
     /\ writeTrace \in [Addresses -> WriteTraceEntryType]
     /\ weakTailTrace \in [Instances -> WeakTailTraceType]

\*********************************************************************
\* Module init
\*********************************************************************

LD_Init ==
    /\ StorageInit
    /\ weakTailOp = [i \in Instances |->
                        [d \in DriveIDs |-> BlankWeakTailOp]]
    /\ weakTailRes = [i \in Instances |-> 
                        [d \in DriveIDs |-> BlankTailDesc]]
    /\ tailTrace = <<TrueTail>>
    /\ writeTrace = [addr \in Addresses |-> [started |-> FALSE, writesDoneAtStart |-> {}]]
    /\ weakTailTrace = [i \in Instances |-> BlankWeakTailTrace]

=============================================================================
