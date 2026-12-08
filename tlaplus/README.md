# Notes

## Deviations from the paper

The spec departs from *The LogDrive: Composable Durability for Cloud-Based Shared Logs* (https://www.usenix.org/system/files/osdi26-vickers.pdf) in two ways. The first group is modeling choices that don't correct anything. The second group is fixes for bugs in the paper's published algorithms (documented in full in [`PAPER_BUGS.md`](PAPER_BUGS.md)).

### 1. Modeling deviations that are not bug fixes

- **No sentinel handling in the striped tail.** Algorithm 1 seeds its minimum with the sentinel `SN`, skips stripes whose tail has reached the local sentinel, and drops holes at or above it. The spec omits all three as a bounded-model abstraction; each primitive scans only its reachable local addresses (`DriveAddresses[d]`).
- **Primitive weakTail is an unordered scan.** Primitives use the abstract unordered scan from §A.1. They don't use the §3.2 approach of a linearizable read of N followed by a window scan. The paper's Lemma LD.2 says the two give the same results, so this is a legitimate abstraction. The scan result's hole set is cut to the last K slots of the window.
- **Quorum N follows §A.1, not Algorithm 3's literal text** (see B4 in [`PAPER_BUGS.md`](PAPER_BUGS.md)). This is a deliberate departure from the literal pseudocode. `UseAlg3LiteralQuorumN = TRUE` selects the literal reading instead.
- **Bounded configuration.** `NumAddresses`, `WindowSize` and the instance count are small, and the drive tree is fixed per config. Passing runs only cover those bounds.

### 2. Departures that fix bugs in the paper

The spec includes two switches to select between the published pseudocode and the corrected behaviour:

- **`UseUnionMaxStripes`** (`TRUE` by default in `AtomicLog.cfg`): replaces Algorithm 1's minimum-tail merge (`MergeStripes`, which loses acknowledged writes under a quorum — B1 — and leaves holes unclipped above N — B3) with `MergeStripesUnionMax`. The spec does not model the §3.3 prose merge (B2), which `MergeStripesUnionMax` also avoids.
- **`UseAlg3LiteralQuorumN`** (`FALSE` by default in `AtomicLog.cfg`): selects whether `GlobalN` follows §A.1 (`highest written + 1`) or Algorithm 3's literal pseudocode (`highest written`, off by one — B4).

See [`PAPER_BUGS.md`](PAPER_BUGS.md) for full descriptions of B1–B4, ASCII counterexample traces, the union-max fix, and the per-bug reproduction configs (`AtomicLog_B1.cfg`, `AtomicLog_B3.cfg`, `AtomicLog_B4.cfg`).

### 3. Per-stripe window (K/S) and the advice to use a window of 4

Algorithm 1 passes each stripe a window of K/S, and it asserts `K mod S = 0`. The spec follows the paper in this via `DriveK`, a function of the tree:

- the root gets `WindowSize`;
- a quorum passes its own K to each child drive;
- a striped drive passes K/S to each stripe.

**Use `WindowSize = 4` (or any multiple of S with K/S ≥ 2) on the RAID-10 config.**

- With 2 stripes, `WindowSize = 2` gives each stripe a window of 1. A stripe with a window of 1 can never report a hole. Only a primitive's last slot is reported, so its hole set is always empty. That leaves the hole handling in both merges almost unexercised.
- With `WindowSize = 4`, each stripe has a window of 2 and the hole logic is exercised. Under a global window of K, a stripe's first hole and its highest written slot are at most K-1 global addresses apart, which is at most K/S-1 slots in that stripe, so a K/S window still contains the hole.
- A window of 4 needs `NumAddresses` large enough for the window to matter. A larger window and address range make the state space bigger, so use simulation (`-simulate`) or a depth limit if breadth-first search is too slow.
- `WindowSize` must be a multiple of the stripe count at every striped level, because of the `K mod S = 0` assumption. For example, `WindowSize = 3` with 2 stripes fails at startup.

To check a result, run both `UseUnionMaxStripes = FALSE` (expected to fail on B1) and `UseUnionMaxStripes = TRUE` (expected to pass). A pass proves nothing unless the same config still hits B1 with the original merge, because small windows can cut down what the config reaches. If a pass came from simulation, confirm it with a breadth-first run on the same config.

### 4. Other things to know when reading the results

- **`LD_WeakTailIsRealTimeConsistent` is intentionally not checked.** It is expected to fail, because the LogDrive weakTail is not linearizable. Only its third conjunct shows non-linearizability. The first two conjuncts are part of the real weakTail contract: writes that completed before the weakTail started must be reported written, and writes reported written must have started before it ended. Keeping them in the combined invariant can make TLC stop on the expected failure before it reaches a real bug like B1. `LD_WeakTailRangeGuarantee` is the invariant that catches B1 in this spec.
- **Neither merge is the paper's prose.** `MergeStripesUnionMax` is the spec author's correction, so a pass under `UseUnionMaxStripes = TRUE` is a pass for that correction and not for the paper.
