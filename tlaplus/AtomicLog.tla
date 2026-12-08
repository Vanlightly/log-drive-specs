----------------------------- MODULE AtomicLog -----------------------------

(*
    This spec models the AtomicLog as a scaled out set of instances, where
    each instance is composed of an AtomicLog + LogDrive-tree.
    
    The LogDrive is composable, where each drive is formed from a tree of drives.
    Each drive has a type (PRIMITIVE, STRIPED, QUORUM) and a set of childDrives.
     * PRIMITIVE drives have no children and operate over backing storage.
     * STRIPED and QUORUM drives operate over a set of child drives.
     
    For example: 
     (0 :> [type |-> STRIPED, childDrives |-> {1, 2, 3}])
     (1 :> [type |-> PRIMITIVE, childDrives |-> {}])
     (2 :> [type |-> PRIMITIVE, childDrives |-> {}])
     (3 :> [type |-> PRIMITIVE, childDrives |-> {}])
    
    Or could just be one primitive:
     (0 :> [type |-> PRIMITIVE, childDrives |-> {}])
    
    The 0th drive is always the root drive. The AtomicLog operates on
    the root drive.
    
    All instances share the same LogDrive configuration. A PRIMITIVE drive
    exists on each instance, but has one backing storage. 
    
    Example: a single PRIMITIVE drive.
    
     +----------------------------+   +----------------------------+
     | AtomicLog instance 1       |   | AtomicLog instance 2       |
     |        (stateless)         |   |        (stateless)         |
     |                            |   |                            |
     |  +----------------------+  |   |  +----------------------+  |
     |  | root LogDrive 0      |  |   |  | root LogDrive 0      |  |
     |  | type = PRIMITIVE     |  |   |  | type = PRIMITIVE     |  |
     |  |     (stateless)      |  |   |  |     (stateless)      |  |
     |  +----------+-----------+  |   |  +-----------+----------+  |
     +-------------|--------------+   +--------------|-------------+
                   |                                 |
                   +---------------+-----------------+
                                   |
                                   v
                     +---------------------------+
                     | backing storage for       |
                     | PRIMITIVE drive 0         |
                     |                           |
                     | shared persistent state   |
                     +---------------------------+

    Example: a single STRIPED drive with three child PRIMITIVE drives.

    +--------------------------------+               +---------------------------------+
    | AtomicLog instance 1           |               | AtomicLog instance 2            |
    |        (stateless)             |               |        (stateless)              |
    |                                |               |                                 |
    |  +--------------------------+  |               |  +--------------------------+   |
    |  | root LogDrive 0          |  |               |  | root LogDrive 0          |   |
    |  | type = STRIPED           |  |               |  | type = STRIPED           |   |
    |  | children = {1, 2, 3}     |  |               |  | children = {1, 2, 3}     |   |
    |  |       (stateless)        |  |               |  |       (stateless)        |   |
    |  +----+---------+--------+--+  |               |  +--+---------+---------+----+  |
    |       |         |        |     |               |     |         |         |       |
    |   +---v---+ +---v---+ +--v----+|               |+----v--+  +---v---+ +---v---+   |
    |   |PRIM 1 | |PRIM 2 | |PRIM 3 ||               ||PRIM 1 |  |PRIM 2 | |PRIM 3 |   |
    |   +---+---+ +---+---+ +---+---+|               |+---+---+  +---+---+ +---+---+   |
    +-------|---------|---------|----+               +-----|----------|---------|------+
            |         |         |                          |          |         |
            |         |         |                          |          |         |
            |         |         +----------+    +----------+          |         |
            |         +----------------+   |    |   +-----------------+         |
            +----------------------+   |   |    |   |   +-----------------------+
                                   |   |   |    |   |   |
                                   v   v   v    v   v   v
                            +---------------------------------+
                            |     Shared persistent state     |
                            |                                 |
                            | +--------+ +--------+ +--------+|
                            | |Backing | |Backing | |Backing ||
                            | |storage | |storage | |storage ||
                            | |PRIM 1  | |PRIM 2  | |PRIM 3  ||
                            | +--------+ +--------+ +--------+|
                            +---------------------------------+

    This spec specifies two main actions in AtomicLog:
     1. Append (AcquireSlot, AppendWrite, CompleteSlot)
     2. CheckTail
    
    Each instance can:
     * append multiple times (sequencer ensures one address can only be written 
       to once by any instance)
     * perform one checktail
     
    There is a single sequencer, which would live on one instance in the real world.
    
    This spec does not model the Virtual Consensus portion, nor the weak seal. It
    only verifies linearizability of appends and checktails.
    
    In this spec:
    * T -> contiguous tail
    * N -> non-contiguous tail
*)

EXTENDS Integers, FiniteSets, LogDrive, Storage, Const

VARIABLES
    appends,        \* The addresses being written or having been written per instance. 
    checkTail,      \* The checktail op per instance
    windowStart,    \* aka, sequencer's T
    sequencer       \* map of slots to slot states
    
alVars == <<appends, checkTail, windowStart, sequencer>>
vars == <<alVars, ldVars, storVars>> 

\* -----------------------------------------------
\* HELPERS
\* -----------------------------------------------

RECURSIVE FirstUncompleted(_,_)
FirstUncompleted(seq, address) ==
    IF address >= NumAddresses \/ seq[address] /= SLOT_COMPLETED
    THEN address
    ELSE FirstUncompleted(seq, address + 1)

SequencerContigTail(seq) == FirstUncompleted(seq, 0)

WindowEnd       == MinVal(windowStart + WindowSize - 1, NumAddresses - 1)
ActiveWindow    == windowStart..WindowEnd
LastCompletedSlot == windowStart - 1
MinFreeSlot       == IF ~\E address \in Addresses : sequencer[address] = SLOT_FREE
                     THEN Sentinel
                     ELSE CHOOSE addr \in Addresses :
                            /\ sequencer[addr] = SLOT_FREE
                            /\ ~\E addr1 \in Addresses :
                                /\ sequencer[addr1] = SLOT_FREE
                                /\ addr1 < addr

\* -----------------------------------------------
\* ACTIONS
\* -----------------------------------------------

(* 
    ACTION: Append
    
    Sub-actions:
     1. AcquireSlot
     2. AppendWrite
     3. CompleteSlot
*)

(*
    SUB-ACTION: AcquireSlot
    
    An instance acquires the lowest free slot
*)

HasNext ==
    \E addr \in ActiveWindow : sequencer[addr] = SLOT_FREE

NextSlot ==
    CHOOSE addr \in ActiveWindow :
        /\ sequencer[addr] = SLOT_FREE
        /\ ~\E lower \in ActiveWindow :
            /\ lower < addr
            /\ sequencer[lower] = SLOT_FREE

AcquireSlot(i) ==
    /\ HasNext
    /\ LET slot == NextSlot IN
        /\ sequencer' = [sequencer EXCEPT ![slot] = SLOT_ACQUIRED]
        /\ appends' = [appends EXCEPT ![i] = @ \union {slot}]
        /\ LD_Stutter
        /\ UNCHANGED <<windowStart, checkTail>>

(*
    SUB-ACTION: WriteAppend
    
    An instance performs a write for a slot it has acquired. Note that the
    log drive write action writes to one shum at a time, so in composed log
    drive configs, such as STRIPED and QUORUM, this action will fire more
    than once for the same instance and address.
*)

WriteAppend(i, address) ==
    /\ address \in appends[i]
    /\ sequencer[address] = SLOT_ACQUIRED
    /\ LD_Write(i, address)
    /\ UNCHANGED <<appends, windowStart, sequencer, checkTail>>


(*
    SUB-ACTION: CompleteSlot
    
    Once an instance has completed a write of an acquired slot,
    it completes the slot, iff, all prior slots are also completed.
    Completing the slot advances the window.
*)
CompleteSlot(i, address) ==
    /\ address \in appends[i]
    /\ sequencer[address] = SLOT_ACQUIRED
    /\ \A addr \in 0..(address - 1) : sequencer[addr] = SLOT_COMPLETED
    /\ IsWritten(address, 0)
    /\ LET seq1 == [sequencer EXCEPT ![address] = SLOT_COMPLETED] IN
        /\ sequencer' = seq1
        /\ windowStart' = SequencerContigTail(seq1)
        /\ LD_Stutter
        /\ UNCHANGED <<appends, checkTail>>

(* 
    ACTION: CheckTail
    
    Has the following sub-actions:
    1. StartWeakTail
    2. DriveWeakTail
    3. CompleteWeakTail
*)

(*
    SUB-ACTION: StartCheckTail
    
    Kick off a weak tail in the logdrive, and record completed
    slots and prior tail results for later invariant checking.
*)

CompletedCheckTails ==
    {i \in Instances : checkTail[i].state = CT_DONE}


StartCheckTail(i) == 
    /\ checkTail[i].state = CT_IDLE
    /\ LD_StartWeakTail(i)
    /\ checkTail' = [checkTail EXCEPT ![i] =
                        [state                   |-> CT_INPROG,
                         maxCompletedSlotAtStart |-> LastCompletedSlot,
                         minFreeSlotAtEnd        |-> -1,
                         completedTailsAtStart   |-> CompletedCheckTails,
                         tail                    |-> -1]]
    /\ UNCHANGED <<appends, sequencer, windowStart>>

(*
    SUB-ACTION: DriveCheckTail
    
    Drive the logdrive weak tail forwards. It has multiple sub-actions
    of its own.
*)

DriveCheckTail(i) == 
    /\ checkTail[i].state = CT_INPROG
    /\ LD_DriveWeakTail(i)
    /\ UNCHANGED <<appends, checkTail, sequencer, windowStart>>

(*
    SUB-ACTION: CompleteCheckTail
    
    The root logdrive weak tail is complete. Record the result and
    the free slots on completion (for invariants).
*)

CompleteCheckTail(i) ==
    /\ checkTail[i].state = CT_INPROG
    /\ LD_WeakTailDone(i)
    /\ checkTail' = [checkTail EXCEPT ![i] =
            [@ EXCEPT !.state = CT_DONE,
                      !.minFreeSlotAtEnd = MinFreeSlot,
                      !.tail = T(LD_WeakTailResult(i))]]
    /\ LD_Stutter
    /\ UNCHANGED <<appends, sequencer, windowStart>>

\* -------------------------------------------------------------------------
\* Types and type correctness
\* -------------------------------------------------------------------------

CheckTailType ==
    [state                   : {CT_IDLE, CT_INPROG, CT_DONE},
     maxCompletedSlotAtStart : Addresses \union {-1},
     minFreeSlotAtEnd        : Addresses \union {-1, Sentinel},
     completedTailsAtStart   : SUBSET Instances,
     tail                    : -1..Sentinel]
     
BlankCheckTail ==
    [state                   |-> CT_IDLE,
     maxCompletedSlotAtStart |-> -1,
     minFreeSlotAtEnd        |-> -1,
     completedTailsAtStart   |-> {},
     tail                    |-> -1]
     
TypeOK ==
    /\ LD_TypeOK
    /\ windowStart \in Tails
    /\ checkTail \in [Instances -> CheckTailType]
    /\ sequencer \in [Addresses -> {SLOT_FREE, SLOT_ACQUIRED, SLOT_COMPLETED}]
    /\ appends \in [Instances -> SUBSET Addresses]     

\* -------------------------------------------------------------------------
\* Properties
\* AL = AtomicLog
\* -------------------------------------------------------------------------

\* INV: AL_SequencerConsistentWithStorage
\* Detect spec bugs that lead to divergence between
\* the sequencer state and actual storage state
AL_SequencerConsistentWithStorage ==
    \A address \in Addresses :
        address < windowStart => 
            /\ sequencer[address] = SLOT_COMPLETED
            /\ IsWritten(address, 0)

\* INV: AL_AppendLinearizationOrderIsAddressOrder
\* Verify that both slot acquisition and completion are in address order.
AL_AppendLinearizationOrderIsAddressOrder ==
    \A address \in Addresses :
        \* slot acquisition is in address order
        /\ sequencer[address] /= SLOT_FREE => 
            \A a \in 0..address : sequencer[a] /= SLOT_FREE
        \* slot completion is in address order
        /\ sequencer[address] = SLOT_COMPLETED => 
            \A a \in 0..address : sequencer[a] = SLOT_COMPLETED

(*
    INV: AL_CheckTailResultIsRealTimeConsistent

    A checkTail result partitions append addresses into:

    included: addr < tail
    excluded: addr >= tail

    Because AtomicLog appends are linearized in address order, the included
    addresses form a prefix of the address order. Every excluded address is
    therefore higher than every included address.

    ## checkTail-append linearizability ##################
    
    AL_AppendLinearizationOrderIsAddressOrder establishes the total order.
    
    Consider the LogDrive counterexample in which write(2) completes before
    write(1), while weakTail observes address 1 as written and address 2 as
    unwritten. At the AtomicLog level, append(1) and append(2) overlap. 
    Both append operations have already started before their corresponding
    LogDrive writes, and append(2) cannot complete before append(1) completes.

    The candidate placements of the checkTail linearization point are:

        | append(1), append(2)   included {},     excluded {1, 2}
        append(1) | append(2)    included {1},    excluded {2}
        append(1), append(2) |   included {1, 2}, excluded {}

    Thus, the LogDrive weakTail result [N |-> 2, H |-> {}] produces T=2, 
    which corresponds to a valid AtomicLog linearization point between 
    append(1) and append(2).

    We rely on AL_AppendLinearizationOrderIsAddressOrder to establish one
    canonical total append order (address order). This ordering rule already 
    prevents an excluded append from preceding an included append, so AtomicLog 
    does not need the explicit pairwise check used at the LogDrive level,
    leaving only two boundary conditions for checkTail-append linearizability:

    1. The first condition ensures that checkTail result T is not placed 
       before an append that completed before checkTail started.
    2. The second ensures that checkTail is not placed after an included
        append that had not started when checkTail completed.

    ## checkTail-checkTail linearizability ##################

    Let C1 and C2 denote the two checkTail linearization points, with
    C1 preceding C2 in real time. The candidate placements are:

        C1, C2, append(1), append(2)   included(C1) = {},     included(C2) = {}
        C1, append(1), C2, append(2)   included(C1) = {},     included(C2) = {1}
        C1, append(1), append(2), C2   included(C1) = {},     included(C2) = {1, 2}
        append(1), C1, C2, append(2)   included(C1) = {1},    included(C2) = {1}
        append(1), C1, append(2), C2   included(C1) = {1},    included(C2) = {1, 2}
        append(1), append(2), C1, C2   included(C1) = {1, 2}, included(C2) = {1, 2}

    In every valid placement, the prefix included by C2 contains the
    prefix included by C1. Equivalently:

        C2.tail >= C1.tail

    For example, if C1 returns T=2 while C2 returns T=1, their results
    require:

        C2, append(1), C1, append(2)

    but real-time precedence requires C1 to precede C2. Overlapping checkTail
    operations do not have a prescribed real-time order and may instead be 
    ordered by their returned tails.

    This motivates the third conjunct: for all checkTails (C1) that prededed
    checkTail[i] (C2), C2.tail >= C1.tail
*)
AL_CheckTailIncluded(i, addr) == addr < checkTail[i].tail
\* AL_CheckTailExcluded(i, addr) == addr >= checkTail[i].tail
    
AL_CheckTailResultIsRealTimeConsistent ==
    \A i \in Instances :
        checkTail[i].state = CT_DONE =>
            \* 1) Appends completed before checkTail started must be included.
            /\ LET maxSlot == checkTail[i].maxCompletedSlotAtStart
               IN AL_CheckTailIncluded(i, maxSlot)
            \* 2) Included appends must have started before checkTail completed.
            /\ \A addr \in Addresses :
                   AL_CheckTailIncluded(i, addr) =>
                       addr < checkTail[i].minFreeSlotAtEnd
            \* 3) Each completed checkTail result is greater than or equal to 
            \*    its real-time predecessors
            /\ \A iPrecede \in checkTail[i].completedTailsAtStart :
                    checkTail[i].tail >= checkTail[iPrecede].tail

(*
    Bug-specific invariants. Each is a single clause of the checkTail
    contract, so a bug in the paper's algorithms shows up as a violation of
    exactly one of them (see PAPER_BUGS.md, "Reproducing the bugs").
*)

\* INV: AL_CheckTailIncludesCompletedAppends
\* An append that completed (was acknowledged) before the checkTail started
\* must be below the returned tail. Violated by B1 and B4: a quorum reports
\* an acknowledged slot as unwritten. This is the first conjunct of
\* AL_CheckTailResultIsRealTimeConsistent, on its own.
AL_CheckTailIncludesCompletedAppends ==
    \A i \in Instances :
        checkTail[i].state = CT_DONE =>
            AL_CheckTailIncluded(i, checkTail[i].maxCompletedSlotAtStart)

\* INV: AL_CheckTailPrefixIsWritten
\* Every address below the returned tail is written in the drive. A reader
\* that reads below the tail must not find an unwritten slot. Violated by B3:
\* the striped tail is overstated, so unwritten slots lie below it.
\* Written is monotonic, so this holds from completion onwards.
AL_CheckTailPrefixIsWritten ==
    \A i \in Instances :
        checkTail[i].state = CT_DONE =>
            \A addr \in Addresses :
                AL_CheckTailIncluded(i, addr) => IsWritten(addr, 0)

\*********************************************************
\* Liveness
\*********************************************************

AL_AllAppendsComplete ==
    <>[](\A addr \in Addresses : sequencer[addr] = SLOT_COMPLETED)
    
AL_AllCheckTailsComplete ==
    <>[](\A i \in Instances : checkTail[i].state = CT_DONE)

\* -------------------------------------------------------------------------
\* Init, Next and Spec 
\* -------------------------------------------------------------------------

Init ==
    /\ LD_Init
    /\ appends = [i \in Instances |-> {}]
    /\ windowStart = 0
    /\ sequencer = [address \in Addresses |-> SLOT_FREE]
    /\ checkTail = [i \in Instances |-> BlankCheckTail]

Next ==
    \E i \in Instances :
        \* APPEND
        \/ AcquireSlot(i)
        \/ \E address \in Addresses :
            \/ WriteAppend(i, address)
            \/ CompleteSlot(i, address)
        \* CHECKTAIL
        \/ StartCheckTail(i)
        \/ DriveCheckTail(i)
        \/ CompleteCheckTail(i)

Fairness ==
    \A i \in Instances :
        /\ WF_vars(AcquireSlot(i))
        /\ \A address \in Addresses :
            /\ WF_vars(WriteAppend(i, address))
            /\ WF_vars(CompleteSlot(i, address))
        /\ WF_vars(StartCheckTail(i))
        /\ WF_vars(DriveCheckTail(i))
        /\ WF_vars(CompleteCheckTail(i))

Symmetry == Permutations(Instances)

Spec == Init /\ [][Next]_vars
LivenessSpec == Init /\ [][Next]_vars /\ Fairness

=============================================================================
