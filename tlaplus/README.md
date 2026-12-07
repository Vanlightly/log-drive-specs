# Notes

## Deviations from the paper

The spec departs from the paper in two ways. The first group is modeling choices that don't correct anything. The second group is bugs in the paper's algorithms, which the spec fixes or avoids.

### 1. Modeling deviations that are not bug fixes

- **1-based addresses.** The spec uses 1-based addresses because TLA+ is 1-based. The striping map is the paper's `S·a + i` shifted by one: a child's rank is its position by drive ID, its stripe is `(a-1) mod S`, and `ParentAddr` is the inverse. The window and tail arithmetic in `CalculateTail` and `MergeQuorum` carries a matching off-by-one.
- **No sentinel handling in the striped tail.** Algorithm 1 seeds its minimum with the sentinel `SN`, skips stripes whose tail has reached the local sentinel, and drops holes at or above it. The spec omits all three. Each primitive's local address space is `1..MaxAddress`, so a stripe never fills and the sentinel is never reached. This is a bounded-model abstraction, not a change to the algorithm.
- **Primitive weakTail is an unordered scan.** Primitives use the abstract unordered scan from §A.1. They don't use the §3.2 approach of a linearizable read of N followed by a window scan. The paper's Lemma LD.2 says the two give the same results, so this is a legitimate abstraction. The scan result's hole set is cut to the last K slots of the window.
- **Quorum N follows §A.1, not Algorithm 3's text** (see B4 below). This is a deliberate departure from the literal text. `UseAlg3LiteralQuorumN = TRUE` selects the literal reading instead.
- **Bounded configuration.** `MaxAddress`, `WindowSize` and the instance count are small, and the drive tree is fixed per config. Passing runs only cover those bounds.

### 2. Bugs in the paper that the spec fixes

The spec can reproduce the published behaviour or the corrected one. This is selected by `UseUnionMaxStripes`. Setting it to `FALSE` gives the paper's Algorithm 1 as published, and `TRUE` gives the corrected merge.

The paper describes **two different striped tails**, and they fail in different ways.

- **§3.3 prose:** the `StripedLogDrive` takes the maximum global non-contiguous tail returned by any stripe, plus the union of the stripes' hole sets. The SLD.1 proof sketch argues from that maximum.
- **Appendix A.3, Algorithm 1:** it builds a candidate set seeded with `SN`, adds `S·N(i)+i` for each stripe, and takes the **minimum**. The appendix proof assumes the global non-contiguous tail is the minimum of the stripe tails.

The spec's `MergeStripes` is a transcription of **Algorithm 1**, not of the prose. The spec does not model the prose merge.

There are four bugs, labelled B1 to B4 below:

| Bug | Where in the paper | What is wrong | In this spec |
|---|---|---|---|
| B1 | Algorithm 1 (striped tail) | Global N is the minimum of the stripe tails, so a quorum can lose acknowledged writes | Reproducible with `UseUnionMaxStripes = FALSE`; fixed by union-max |
| B2 | §3.3 prose (striped tail) | Maximum tail plus union of holes reports unwritten slots as written | Not reproducible (prose merge not modeled); union-max also covers it |
| B3 | Algorithm 1 (striped tail) | Stripe hole sets are not clipped below the global N, so T can exceed the true tail | Reproducible with `UseUnionMaxStripes = FALSE`; fixed by union-max |
| B4 | Algorithm 3 (quorum tail) | N is computed as the highest written address, one too low | Reproducible with `UseAlg3LiteralQuorumN = TRUE`; the default `GlobalN` follows §A.1 |

B1 to B3 concern the striped tail, and union-max fixes all three. B4 concerns the quorum tail and is unrelated to striping.

**B1: Algorithm 1 loses acknowledged writes under a quorum.**
The global non-contiguous tail should be one past the highest written address across all stripes. Algorithm 1 takes the minimum of the stripe tails instead. When one stripe's run of written slots ends early, the minimum falls below the real tail and written slots above it are reported unwritten. A striped drive on its own is still safe, because the contiguous tail is derived correctly. A `QuorumLogDrive` is not safe, because it reads each child's N and hole set to count copies. The quorum can then miss an acknowledged write, so an acknowledged append is lost, and a seal can end the segment below it.
Reproduce it with `QuorumOverStrippedDriveTree` (QLD 0 over SLD 1, 2, 3, each over two PLDs, as in the counterexample below) and `UseUnionMaxStripes = FALSE`. TLC reports `LD_WeakTailRangeGuarantee` failing. The minimal shape is: slot 1 on PLD 6 and 8, slot 2 on PLD 5 and 7, a weak tail that merges from SLD 1 and 3, and an N of 2 when the true tail is 3.

*Counterexample (the TLC trace for `AtomicLog_B1.cfg`, 1-based).* The drive tree is QLD 0 (WQ=2), whose children are SLD 1, 2 and 3. SLD 1 has children PLD 4 and 5, SLD 2 has PLD 6 and 7, and SLD 3 has PLD 8 and 9. QLD is a QuorumLogDrive, SLD a StripedLogDrive and PLD a primitive drive. In each SLD the lower-numbered PLD holds the odd slots and the higher-numbered one holds the even slots. Slot 1 is written to PLD 6 and PLD 8, and slot 2 to PLD 5 and PLD 7. Both appends are acknowledged, so the true tail is 3.

| Drive | Written | N it reports (min-merge for an SLD) |
|---|---|---|
| SLD 1 | PLD 4: none, PLD 5: slot 2 | N=1, hides slot 2 |
| SLD 2 | PLD 6: slot 1, PLD 7: slot 2 | N=3 |
| SLD 3 | PLD 8: slot 1, PLD 9: none | N=2 |

QLD 0 merges the results of SLD 1 and SLD 3. SLD 1 hides slot 2 and SLD 3 has no copy of it, so slot 2 gets no vote. `checkTail` returns 2, below the acknowledged append at slot 2.

**B2: the §3.3 prose reports unwritten slots as written.** *(Prose only; not in the spec.)*
Each stripe's hole set only holds holes below its own tail. The global holes between the stripes' tails appear in no stripe's set. Taking the maximum tail with the union of hole sets therefore claims those slots are written. This can overstate the tail even with no quorum, and it breaks Lemma LD.1. The spec avoids it because it never uses the prose merge, and the corrected merge (`MergeStripesUnionMax`) covers this case.

*Counterexample (paper's 0-based addresses; not in the spec).* An SLD 0 over PLD 1 and PLD 2, where PLD 1 holds the even addresses and PLD 2 the odd ones. Written addresses are 0, 1, 2, 3 and 5. PLD 1 has local tail 2 and no holes, which is global 4. PLD 2 has local tail 3 and no holes, which is global 7. The prose merge takes the maximum tail, 7, with no holes, so `checkTail` returns 7. The true tail is 4, because addresses 4 and 6 are unwritten.

**B3: Algorithm 1 does not clip the hole set below N.**
Algorithm 1 unions the stripe hole sets without limiting them to addresses below the global N. H can therefore contain addresses at or above N. The paper derives the contiguous tail as `min(H)` whenever H is non-empty, so T can exceed the true tail. That can happen on a striped drive with no quorum above it. It is also not a valid tail result under §A.1, which requires every hole to be below N. A quorum parent hides it, because the quorum ignores holes at or above a child's N. A minimal case needs S=2, K ≥ 4 and only one address written, at the top of the window. Reproduce it with a plain 2-stripe root and `UseUnionMaxStripes = FALSE`.

*Counterexample (the TLC trace for `AtomicLog_B3.cfg`, 1-based).* SLD 0 over PLD 1 and PLD 2 (`TwoStripedDriveTree`), K=4, so each PLD's window is 2. Only slot 4 is written. It is local address 2 on PLD 2.

| | local result | in global addresses |
|---|---|---|
| PLD 1 (empty) | N=1 | N=1 |
| PLD 2 (local 2 written) | N=3, H={1} | N=6, H={2} |

The merge takes N=min(1, 6)=1 and H={2}. H is not clipped below N, so the contiguous tail is min(H)=2. The true tail is 1, so `checkTail` returns a tail above an unwritten slot.

**B4: Algorithm 3 computes the quorum's N one too low (an error in the pseudocode text).**
The paper's addresses are 0-based, and this is independent of the spec's 1-based addressing. §3.1 and §A.1 define N as the first unwritten address after which all addresses are unwritten: `N = min{ a | S[a] = unwritten and for all b > a, S[b] = unwritten }`. Algorithm 3 computes it as `N = min{ a | a >= L and for all b > a, globalStatus[b] = unwritten }`. That drops the requirement that `a` itself is unwritten. Read literally it returns the highest written address, which is one below the definition. The correct result is one past the highest written address. The spec's `GlobalN` uses highest written + 1, matching §3.1 and §A.1, unless `UseAlg3LiteralQuorumN = TRUE`. This looks like an error in the pseudocode's text, not in the algorithm's intent, and we haven't checked what the paper's implementation does.

*Counterexample (the TLC trace for `AtomicLog_B4.cfg`, 1-based).* QLD 0 (WQ=2) directly over PLD 1, 2 and 3 (`QuorumDriveTree`), with slot 1 written to PLD 1 and PLD 2 and acknowledged. PLD 1 and 2 report N=2, and PLD 3 reports N=1. QLD 0 merges all three, and slot 1 is written on 2 of 3, so it is globally written. Algorithm 3 read literally gives N = the highest written address = 1, not 2, with no holes. `checkTail` returns 1, so the acknowledged slot 1 is excluded.

**The fix: union-max.**
`MergeStripesUnionMax` is a correction that departs from the paper. It does not claim to match the correction on any published corrections page.

- N is one past the highest written parent address across all stripes. This is a maximum over the stripes, not a minimum (fixes B1).
- H is every parent address in the window below N that its own stripe reports as unwritten. That includes addresses at or above the owning stripe's N (fixes B2) and never includes anything at or above N (fixes B3).

Each stripe's result says exactly which of its own local addresses are written: local address `a` is written if and only if `a < N` and `a ∉ H`. The merge relies only on that.

### 3. Per-stripe window (K/S) and the advice to use a window of 4

Algorithm 1 passes each stripe a window of K/S, and it asserts `K mod S = 0`. The spec follows the paper in this. `UseKOverSStripeWindow = TRUE` gives each drive its window from `DriveK`, a function of the tree:

- the root gets `WindowSize`;
- a quorum passes its own K to each child drive;
- a striped drive passes K/S to each stripe.

With `FALSE`, every stripe gets its parent's K. That is conservative and never wrong, but it hands stripes more slots than the paper does, so it never tests whether K/S is enough. K/S is not a bug fix, and B1 doesn't depend on it. B1 comes from the minimum merge and should appear for either value.

**Use `WindowSize = 4` (or any multiple of S with K/S ≥ 2) on the RAID-10 config.**

- With 2 stripes, `WindowSize = 2` gives each stripe a window of 1. A stripe with a window of 1 can never report a hole. Only a primitive's last slot is reported, so its hole set is always empty. That leaves the hole handling in both merges almost unexercised.
- With `WindowSize = 4`, each stripe has a window of 2 and the hole logic is exercised. Under a global window of K, a stripe's first hole and its highest written slot are at most K-1 global addresses apart, which is at most K/S-1 slots in that stripe, so a K/S window still contains the hole.
- A window of 4 needs `MaxAddress` large enough for the window to matter. A larger window and address range make the state space bigger, so use simulation (`-simulate`) or a depth limit if breadth-first search is too slow.
- `WindowSize` must be a multiple of the stripe count at every striped level, because of the `K mod S = 0` assumption. For example, `WindowSize = 3` with 2 stripes fails at startup.

To check a result, run all four combinations of the two switches. The expectation is that both runs with `UseUnionMaxStripes = FALSE` fail on B1, and both with it `TRUE` pass. A pass with K/S proves nothing unless the same config still hits B1 with the original merge, because small windows can cut down what the config reaches. If a pass came from simulation, confirm it with a breadth-first run on the same config.

### 4. Other things to know when reading the results

- **`LD_WeakTailIsRealTimeConsistent` is intentionally not checked.** It is expected to fail, because the LogDrive weakTail is not linearizable. Only its third conjunct shows non-linearizability. The first two conjuncts are part of the real weakTail contract: writes that completed before the weakTail started must be reported written, and writes reported written must have started before it ended. Keeping them in the combined invariant can make TLC stop on the expected failure before it reaches a real bug like B1. `LD_WeakTailRangeGuarantee` is the invariant that catches B1 in this spec.
- **Neither merge is the paper's prose.** The corrected merge is the spec author's correction, so a pass under `UseUnionMaxStripes = TRUE` is a pass for that correction and not for the paper.

## Reproducing the bugs

`AtomicLog.tla` is the top-level spec for all of these. It models acknowledged appends (a slot reaches `SLOT_COMPLETED`) and `checkTail` over the LogDrive tree, so a bug in the weak tail shows up as an AtomicLog invariant violation. It does not model seal, so "the next segment overwrites an acknowledged entry" appears here as `checkTail` returning a tail below an acknowledged append.

Each bug has its own config and the AtomicLog invariant that catches it. Each config lists only that invariant plus `TypeOK`, so TLC stops on the bug it is meant to show. B2 is not modeled.

| Bug | Config | Invariant | Drive tree | Switches for the bug |
|---|---|---|---|---|
| B1 | `AtomicLog_B1.cfg` | `AL_CheckTailIncludesCompletedAppends` | `QuorumOverStrippedDriveTree` | `UseUnionMaxStripes = FALSE` |
| B3 | `AtomicLog_B3.cfg` | `AL_CheckTailPrefixIsWritten` | `TwoStripedDriveTree` | `UseUnionMaxStripes = FALSE` |
| B4 | `AtomicLog_B4.cfg` | `AL_CheckTailIncludesCompletedAppends` | `QuorumDriveTree` | `UseAlg3LiteralQuorumN = TRUE` |

- **B1 and B4 share an invariant.** Both make a quorum report an acknowledged append as unwritten, so the symptom is the same. The config tells them apart: B1 needs striped child drives under the quorum and the minimum merge, and B4 needs only a plain quorum with the literal N.
- **B3 needs a different invariant.** The tail is too high, not too low, so the acknowledged-append check passes. The failure is that an address below the returned tail is unwritten, which `AL_CheckTailPrefixIsWritten` catches. It needs `WindowSize = 4` and `MaxAddress = 4`, so that address 4 can be written while 1 to 3 are not.
- **Fixed controls.** Setting `UseUnionMaxStripes = TRUE` in the B1 and B3 configs, or `UseAlg3LiteralQuorumN = FALSE` in the B4 config, gives a run that should pass.
- **B1 search size.** B1's breadth-first space is large, so it is quickest to find by simulation: `java -cp tla2tools.jar tlc2.TLC -simulate -deadlock -depth 80 -config AtomicLog_B1.cfg AtomicLog.tla`.
- **Window size for B1.** B1 uses `WindowSize = 2`, so each stripe's window is 1. B1 does not depend on the stripe window, because the problem is the minimum merge.
- **Other invariants.** `LD_WeakTailRangeGuarantee` also fires for B1, B3 and B4 at the LogDrive level. It is left out of the per-bug configs so the AtomicLog invariant is the one that reports.
