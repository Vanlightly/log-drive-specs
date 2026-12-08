# Bugs in the Paper (`osdi26-vickers.pdf`)

This document catalogs four bugs (B1–B4) found in the LogDrive algorithms in *The LogDrive: Composable Durability for Cloud-Based Shared Logs* (https://www.usenix.org/system/files/osdi26-vickers.pdf), how this spec fixes or reproduces each one, and step-by-step counterexamples (all 0-based, matching the paper). For general modeling deviations and configuration guidance, see [`README.md`](README.md).

## Summary

The paper describes **two different striped tails**, and they fail in different ways:

- **§3.3 prose:** the `StripedLogDrive` takes the maximum global non-contiguous tail returned by any stripe, plus the union of the stripes' hole sets. The SLD.1 proof sketch argues from that maximum.
- **Appendix A.3, Algorithm 1:** it builds a candidate set seeded with `SN`, adds `S·N(i)+i` for each stripe, and takes the **minimum**. The appendix proof assumes the global non-contiguous tail is the minimum of the stripe tails.

The spec's `MergeStripes` is a transcription of **Algorithm 1**, not of the prose. The spec does not model the prose merge.

| Bug | Where in the paper | What is wrong | In this spec |
|---|---|---|---|
| B1 | Algorithm 1 (striped tail) | Global N is the minimum of the stripe tails, so a quorum can lose acknowledged writes | Reproducible with `UseUnionMaxStripes = FALSE`; fixed by union-max |
| B2 | §3.3 prose (striped tail) | Maximum tail plus union of holes reports unwritten slots as written | Not reproducible (prose merge not modeled); union-max also covers it |
| B3 | Algorithm 1 (striped tail) | Stripe hole sets are not clipped below the global N, so T can exceed the true tail | Reproducible with `UseUnionMaxStripes = FALSE`; fixed by union-max |
| B4 | Algorithm 3 (quorum tail) | N is computed as the highest written address, one too low | Reproducible with `UseAlg3LiteralQuorumN = TRUE`; the default `GlobalN` follows §A.1 |

B1 to B3 concern the striped tail, and union-max fixes all three. B4 concerns the quorum tail and is unrelated to striping.

---

## Bug details & counterexamples

*Diagram legend:* left column = action & drive-level results, middle = drive slots (`|` separates quorum/drive groups, `○` = unwritten, `●` = written, blank = other stripe), right column = global 0-based slot index & slot-specific state (`acq` = `SLOT_ACQUIRED`, `✓` = `SLOT_COMPLETED`).

### B1: Algorithm 1 loses acknowledged writes under a quorum

The global non-contiguous tail should be one past the highest written address across all stripes. Algorithm 1 takes the minimum of the stripe tails instead. Specifically, in **Appendix A.3, Algorithm 1 (`StripedWeakTail`, p. 1679 / PDF p. 18, lines 15–21)**:

```text
15:  T_cand <- {SN}
16:  for i <- 0 to S - 1 do
17:      if N_obs^(i) < N then
18:          T_cand <- T_cand ∪ { S · N_obs^(i) + i }
19:      end if
20:  end for
21:  N_obs^glob <- min T_cand
```

The proof of **Theorem [SLD.1]** (§A.3, p. 1680 / PDF p. 19) asserts the same formula directly:

> "Applying the unstriped `weakTail` semantics globally to $o^{\text{glob}}$ therefore yields:
> - a global observed non-contiguous tail
>   $\mathcal{N}_{\text{obs}}^{\text{glob}} = \min\!\big(\{S \cdot a + i \mid i \in \{0, \dots, S-1\},\; a = \mathcal{N}_{\text{obs}}^{(i)} < N\} \cup \{SN\}\big)$"

When one stripe's run of written slots ends early, the minimum falls below the real tail and written slots above it are reported unwritten. A striped drive on its own is still safe, because the contiguous tail is derived correctly. A `QuorumLogDrive` is not safe, because it reads each child's N and hole set to count copies. The quorum can then miss an acknowledged write, so an acknowledged append is lost, and a seal can end the segment below it.

Reproduce it with `QuorumOverStrippedDriveTree` (QLD 0 over SLD 1, 2, 3, each over two PLDs, as in the counterexample below) and `UseUnionMaxStripes = FALSE`. The minimal shape is: slot 0 on PLD 6 and 8, slot 1 on PLD 5 and 7, a weak tail that merges from SLD 1 and 3, and an N of 1 when the true tail is 2.

*Counterexample (`AtomicLog_B1.cfg`, 0-based).* The drive tree is QLD 0 (WQ=2), whose children are SLD 1, 2 and 3. SLD 1 has children PLD 4 and 5, SLD 2 has PLD 6 and 7, and SLD 3 has PLD 8 and 9. QLD is a QuorumLogDrive, SLD a StripedLogDrive and PLD a primitive drive. In each SLD the lower-numbered PLD (rank 0) holds the even slots and the higher-numbered one (rank 1) holds the odd slots. Slot 0 is written to PLD 6 and PLD 8, and slot 1 to PLD 5 and PLD 7. Both appends are acknowledged, so the true tail is 2.

```text
                                              SLD 1   SLD 2   SLD 3
Action & result                             | 4   5 | 6   7 | 8   9 |  slot
---------------------------------------------------------------------------------------------
Init                                        | ○     | ○     | ○     |  0
                                            |     ○ |     ○ |     ○ |  1
---------------------------------------------------------------------------------------------
AcquireSlot(0)                              | ○     | ○     | ○     |  0  acq
                                            |     ○ |     ○ |     ○ |  1
---------------------------------------------------------------------------------------------
AcquireSlot(1)                              | ○     | ○     | ○     |  0  acq
                                            |     ○ |     ○ |     ○ |  1  acq
---------------------------------------------------------------------------------------------
WriteAppend(0) -> PLD 6                     | ○     | ●     | ○     |  0  acq
                                            |     ○ |     ○ |     ○ |  1  acq
---------------------------------------------------------------------------------------------
WriteAppend(0) -> PLD 8                     | ○     | ●     | ●     |  0  acq
                                            |     ○ |     ○ |     ○ |  1  acq
---------------------------------------------------------------------------------------------
CompleteSlot(0)  winStart=1                 | ○     | ●     | ●     |  0  ✓
                                            |     ○ |     ○ |     ○ |  1  acq
---------------------------------------------------------------------------------------------
WriteAppend(1) -> PLD 5                     | ○     | ●     | ●     |  0  ✓
                                            |     ● |     ○ |     ○ |  1  acq
---------------------------------------------------------------------------------------------
WriteAppend(1) -> PLD 7                     | ○     | ●     | ●     |  0  ✓
                                            |     ● |     ● |     ○ |  1  acq
---------------------------------------------------------------------------------------------
CompleteSlot(1)  winStart=2                 | ○     | ●     | ●     |  0  ✓
                                            |     ● |     ● |     ○ |  1  ✓
---------------------------------------------------------------------------------------------
StartCheckTail   maxComp=1                  | ○     | ●     | ●     |  0  ✓
  scanning all PLDs                         |     ● |     ● |     ○ |  1  ✓
---------------------------------------------------------------------------------------------
Scan PLD 4, 5                               | ○     | ●     | ●     |  0  ✓
  PLD 4: N=0 (g=0), PLD 5: N=1 (g=3)        |     ● |     ● |     ○ |  1  ✓
---------------------------------------------------------------------------------------------
Merge SLD 1                                 | ○     | ●     | ●     |  0  ✓
  N = min(0, 3) = 0  (BUG)                  |     ● |     ● |     ○ |  1  ✓  <- hidden!
---------------------------------------------------------------------------------------------
Scan PLD 8, 9                               | ○     | ●     | ●     |  0  ✓
  PLD 8: N=1 (g=2), PLD 9: N=0 (g=1)        |     ● |     ● |     ○ |  1  ✓
---------------------------------------------------------------------------------------------
Merge SLD 3                                 | ○     | ●     | ●     |  0  ✓
  N = min(2, 1) = 1                         |     ● |     ● |     ○ |  1  ✓
---------------------------------------------------------------------------------------------
Merge QLD 0   {SLD 1, 3}                    | ○     | ●     | ●     |  0  ✓  repair (ok)
  maxN=1 -> QLD 0: N=1, H={}                |     ● |     ● |     ○ |  1  ✓  0 votes!
---------------------------------------------------------------------------------------------
CompleteCheckTail                           | ○     | ●     | ●     |  0  ✓
  tail = 1                                  |     ● |     ● |     ○ |  1  ✓  <-- VIOLATION (>= 1)
```

In summary:

| Drive | Written | N it reports (min-merge for an SLD) |
|---|---|---|
| SLD 1 | PLD 4: none, PLD 5: slot 1 | N=0, hides slot 1 |
| SLD 2 | PLD 6: slot 0, PLD 7: slot 1 | N=2 |
| SLD 3 | PLD 8: slot 0, PLD 9: none | N=1 |

QLD 0 merges the results of SLD 1 and SLD 3. SLD 1 hides slot 1 and SLD 3 has no copy of it, so slot 1 gets no vote. `checkTail` returns 1, below the acknowledged append at slot 1.

### B2: the §3.3 prose reports unwritten slots as written *(prose only; not in the spec)*

Each stripe's hole set only holds holes below its own tail. The global holes between the stripes' tails appear in no stripe's set. Taking the maximum tail with the union of hole sets therefore claims those slots are written. This can overstate the tail even with no quorum, and it breaks Lemma LD.1. The spec avoids it because it never uses the prose merge, and the corrected merge (`MergeStripesUnionMax`) covers this case.

*Counterexample (not in the spec, 0-based).* An SLD 0 over PLD 1 and PLD 2, where PLD 1 holds the even addresses and PLD 2 the odd ones. Written addresses are 0, 1, 2, 3 and 5. PLD 1 has local tail 2 and no holes, which is global 4. PLD 2 has local tail 3 and no holes, which is global 7. The prose merge takes the maximum tail, 7, with no holes, so `checkTail` returns 7. The true tail is 4, because addresses 4 and 6 are unwritten.

```text
                                            SLD 0
Action & result                           | 1   2 |  slot
---------------------------------------------------------------------------------------
Write 0..3                                | ●     |  0
                                          |     ● |  1
                                          | ●     |  2
                                          |     ● |  3
                                          | ○     |  4  <- true tail = 4
                                          |     ○ |  5
                                          | ○     |  6
---------------------------------------------------------------------------------------
Write 5 -> PLD 2                          | ●     |  0
                                          |     ● |  1
                                          | ●     |  2
                                          |     ● |  3
                                          | ○     |  4  unwritten (above PLD 1's N)
                                          |     ● |  5
                                          | ○     |  6  unwritten (above PLD 1's N)
---------------------------------------------------------------------------------------
Scan PLD 1, 2                             | ●     |  0
  PLD 1 (even): N=2, H={} (global 4)      |     ● |  1
  PLD 2 (odd):  N=3, H={} (global 7)      | ●     |  2
                                          |     ● |  3
                                          | ○     |  4
                                          |     ● |  5
                                          | ○     |  6
---------------------------------------------------------------------------------------
Merge SLD 0 (§3.3 prose)                  | ●     |  0
  N = max(4, 7) = 7, H = {}               |     ● |  1
  tail = 7                                | ●     |  2
                                          |     ● |  3
                                          | ○     |  4  <-- VIOLATION: unwritten < 7
                                          |     ● |  5
                                          | ○     |  6  <-- VIOLATION: unwritten < 7
```

### B3: Algorithm 1 does not clip the hole set below N

Algorithm 1 unions the stripe hole sets without limiting them to addresses below the global N. H can therefore contain addresses at or above N. The paper derives the contiguous tail as `min(H)` whenever H is non-empty, so T can exceed the true tail. That can happen on a striped drive with no quorum above it. It is also not a valid tail result under §A.1, which requires every hole to be below N. A quorum parent hides it, because the quorum ignores holes at or above a child's N. A minimal case needs S=2, K ≥ 4 and only one address written, at the top of the window. Reproduce it with a plain 2-stripe root and `UseUnionMaxStripes = FALSE`.

*Counterexample (`AtomicLog_B3.cfg`, 0-based).* SLD 0 over PLD 1 and PLD 2 (`TwoStripedDriveTree`), K=4, so each PLD's window is 2. Only slot 3 is written (local address 1 on PLD 2).

```text
                                            SLD 0
Action & result                           | 1   2 |  slot
---------------------------------------------------------------------------------------
Init                                      | ○     |  0
                                          |     ○ |  1
                                          | ○     |  2
                                          |     ○ |  3
---------------------------------------------------------------------------------------
AcquireSlot(0)                            | ○     |  0  acq
                                          |     ○ |  1
                                          | ○     |  2
                                          |     ○ |  3
---------------------------------------------------------------------------------------
AcquireSlot(1)                            | ○     |  0  acq
                                          |     ○ |  1  acq
                                          | ○     |  2
                                          |     ○ |  3
---------------------------------------------------------------------------------------
AcquireSlot(2)                            | ○     |  0  acq
                                          |     ○ |  1  acq
                                          | ○     |  2  acq
                                          |     ○ |  3
---------------------------------------------------------------------------------------
AcquireSlot(3)                            | ○     |  0  acq
                                          |     ○ |  1  acq
                                          | ○     |  2  acq
                                          |     ○ |  3  acq
---------------------------------------------------------------------------------------
WriteAppend(3) -> PLD 2                   | ○     |  0  acq
                                          |     ○ |  1  acq
                                          | ○     |  2  acq
                                          |     ● |  3  acq
---------------------------------------------------------------------------------------
StartCheckTail   maxComp=-1               | ○     |  0  acq
  scanning all PLDs (K=4, K/S=2)          |     ○ |  1  acq
                                          | ○     |  2  acq
                                          |     ● |  3  acq
---------------------------------------------------------------------------------------
Scan PLD 1, 2                             | ○     |  0  acq
  PLD 1: N=0, H={}  (global 0)            |     ○ |  1  acq
  PLD 2: N=2, H={0} (global N=5, H={1})   | ○     |  2  acq
                                          |     ● |  3  acq
---------------------------------------------------------------------------------------
Merge SLD 0                               | ○     |  0  acq
  N = min(0, 5) = 0, H = {1}              |     ○ |  1  acq  <-- BUG: hole >= N=0
                                          | ○     |  2  acq
                                          |     ● |  3  acq
---------------------------------------------------------------------------------------
CompleteCheckTail                         | ○     |  0  acq  <-- VIOLATION: unwritten < 1
  tail = min(H) = 1  (true tail = 0)      |     ○ |  1  acq
                                          | ○     |  2  acq
                                          |     ● |  3  acq
```

In summary:

| | local result | in global addresses |
|---|---|---|
| PLD 1 (empty) | N=0 | N=0 |
| PLD 2 (local 1 written) | N=2, H={0} | N=5, H={1} |

The merge takes N=min(0, 5)=0 and H={1}. H is not clipped below N, so the contiguous tail is min(H)=1. The true tail is 0, so `checkTail` returns a tail above an unwritten slot.

### B4: Algorithm 3 computes the quorum's N one too low (error in pseudocode text)

§3.1 and §A.1 define N as the first unwritten address after which all addresses are unwritten: `N = min{ a | S[a] = unwritten and for all b > a, S[b] = unwritten }`. Algorithm 3 (p. 1681) computes it as `N = min{ a | a >= L and for all b > a, globalStatus[b] = unwritten }`. That drops the requirement that `a` itself is unwritten. Read literally it returns the highest written address, which is one below the definition. The correct result is one past the highest written address. The spec's `GlobalN` uses highest written + 1, matching §3.1 and §A.1, unless `UseAlg3LiteralQuorumN = TRUE`. This looks like an error in the pseudocode's text, not in the algorithm's intent, and we haven't checked what the paper's implementation does.

*Counterexample (`AtomicLog_B4.cfg`, 0-based).* QLD 0 (WQ=2) directly over PLD 1, 2 and 3 (`QuorumDriveTree`), with slot 0 written to PLD 1 and PLD 2 and acknowledged. PLD 1 and 2 report N=1, and PLD 3 reports N=0. QLD 0 merges all three, and slot 0 is written on 2 of 3, so it is globally written. Algorithm 3 read literally gives N = the highest written address = 0, not 1, with no holes. `checkTail` returns 0, so the acknowledged slot 0 is excluded.

```text
                                              QLD 0
Action & result                             | 1 | 2 | 3 |  slot
---------------------------------------------------------------------------------------
Init                                        | ○ | ○ | ○ |  0
                                            | ○ | ○ | ○ |  1
---------------------------------------------------------------------------------------
AcquireSlot(0)                              | ○ | ○ | ○ |  0  acq
                                            | ○ | ○ | ○ |  1
---------------------------------------------------------------------------------------
WriteAppend(0) -> PLD 1                     | ● | ○ | ○ |  0  acq
                                            | ○ | ○ | ○ |  1
---------------------------------------------------------------------------------------
WriteAppend(0) -> PLD 2                     | ● | ● | ○ |  0  acq
                                            | ○ | ○ | ○ |  1
---------------------------------------------------------------------------------------
CompleteSlot(0)  winStart=1                 | ● | ● | ○ |  0  ✓
                                            | ○ | ○ | ○ |  1
---------------------------------------------------------------------------------------
StartCheckTail   maxComp=0                  | ● | ● | ○ |  0  ✓
  scanning all PLDs                         | ○ | ○ | ○ |  1
---------------------------------------------------------------------------------------
Scan PLD 1, 2, 3                            | ● | ● | ○ |  0  ✓
  PLD 1: N=1, PLD 2: N=1, PLD 3: N=0        | ○ | ○ | ○ |  1
---------------------------------------------------------------------------------------
Merge QLD 0   {PLD 1, 2, 3}                 | ● | ● | ○ |  0  ✓  2W >= WQ (WRITTEN)
  Alg. 3 literal: N = 0  (BUG: off by -1)   | ○ | ○ | ○ |  1
---------------------------------------------------------------------------------------
CompleteCheckTail                           | ● | ● | ○ |  0  ✓  <-- VIOLATION (>= 0)
  tail = 0                                  | ○ | ○ | ○ |  1
```

---

## The fix: union-max

`MergeStripesUnionMax` is a correction that departs from the paper. It does not claim to match the correction on any published corrections page.

- N is one past the highest written parent address across all stripes. This is a maximum over the stripes, not a minimum (fixes B1).
- H is every parent address in the window below N that its own stripe reports as unwritten. That includes addresses at or above the owning stripe's N (fixes B2) and never includes anything at or above N (fixes B3).

Each stripe's result says exactly which of its own local addresses are written: local address `a` is written if and only if `a < N` and `a ∉ H`. The merge relies only on that.

---

## Reproducing the bugs

`AtomicLog.tla` is the top-level spec for all of these. It models acknowledged appends (a slot reaches `SLOT_COMPLETED`) and `checkTail` over the LogDrive tree, so a bug in the weak tail shows up as an AtomicLog invariant violation. It does not model seal, so "the next segment overwrites an acknowledged entry" appears here as `checkTail` returning a tail below an acknowledged append.

Each bug has its own config and the AtomicLog invariant that catches it. Each config lists only that invariant plus `TypeOK`, so the checker stops on the bug it is meant to show. B2 is not modeled.

| Bug | Config | Invariant | Drive tree | Switch for the bug |
|---|---|---|---|---|
| B1 | `AtomicLog_B1.cfg` | `AL_CheckTailIncludesCompletedAppends` | `QuorumOverStrippedDriveTree` | `UseUnionMaxStripes = FALSE` |
| B3 | `AtomicLog_B3.cfg` | `AL_CheckTailPrefixIsWritten` | `TwoStripedDriveTree` | `UseUnionMaxStripes = FALSE` |
| B4 | `AtomicLog_B4.cfg` | `AL_CheckTailIncludesCompletedAppends` | `QuorumDriveTree` | `UseAlg3LiteralQuorumN = TRUE` |

- **B1 and B4 share an invariant.** Both make a quorum report an acknowledged append as unwritten, so the symptom is the same. The config tells them apart: B1 needs striped child drives under the quorum and the minimum merge, and B4 needs only a plain quorum with the literal N.
- **B3 needs a different invariant.** The tail is too high, not too low, so the acknowledged-append check passes. The failure is that an address below the returned tail is unwritten, which `AL_CheckTailPrefixIsWritten` catches. It needs `WindowSize = 4` and `NumAddresses = 4`, so that address 3 can be written while 0 to 2 are not.
- **Fixed controls.** Setting `UseUnionMaxStripes = TRUE` in the B1 and B3 configs, or `UseAlg3LiteralQuorumN = FALSE` in the B4 config, gives a run that should pass.
- **B1 search size.** B1's breadth-first space is large for TLC, so with TLC it is quickest to find by simulation: `java -cp tla2tools.jar tlc2.TLC -simulate -deadlock -depth 80 -config AtomicLog_B1.cfg AtomicLog.tla`. With `warpspec`, breadth-first search finds it in a few seconds: `warpspec check specs/logdrive/AtomicLog.tla specs/logdrive/AtomicLog_B1.cfg --cpu --no-deadlock`.
- **Window size for B1.** B1 uses `WindowSize = 2`, so each stripe's window is 1. B1 does not depend on the stripe window, because the problem is the minimum merge.
- **Other invariants.** `LD_WeakTailRangeGuarantee` also fires for B1, B3 and B4 at the LogDrive level. It is left out of the per-bug configs so the AtomicLog invariant is the one that reports.
