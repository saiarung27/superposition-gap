# Theorem F: ±1 output codes at every density

Status: proved here and in Lean (`sgn_sharp` and `sgn_upper` in `formal/SuperGap/SgnLimit.lean`).
No expert has reviewed it yet.

## Plain summary

In a random ±1 code each entry is 0, +1 or −1. A ReLU network has nonnegative outputs, so it can only
switch a feature on through its +1 entries. A feature without any +1 entry can never be read. Theorem F
says that this is the only obstacle: at every density up to (ln m)², a depth-2 network of width
O(√(m log m)) succeeds whenever every feature has a +1 entry, except with probability tending to 0.
Theorem C covered this only for density above a·ln m with a > 2. The hard case is density close to
2 ln m, where some features have a single +1 entry.

## Theorem F

For every fixed v ≥ 1 there is C such that for every η > 0 and all large m there is
n ≤ C√(m ln m) with the following property. For every p with pn ≤ (ln m)² and every permutation π, with
probability at least (1 − (1 − p/2)ⁿ)^m − η over the output code and the input code, there is a ReLU
network of depth 2, with at most 4n neurons per layer and 122n² bits, such that for every active set
A with |A| ≤ v the readout returns exactly π(A). No ReLU network, of any size, has a higher success
probability than (1 − (1 − p/2)ⁿ)^m.

## Proof in the window 1.999 ln m ≤ L ≤ 2.001 ln m

Outside the window: below it the bound (1 − (1 − p/2)ⁿ)^m tends to 0, and above it Theorem C for ±1
codes applies with a = 2.001. Write x = ln m, L = pn, and N_j for the number of nonzero entries of
column j. A column is **short** if it has fewer than τ = ⌈10⁻⁴x/v⌉ entries +1, else **long**.

**The problem.** A short column j may have one +1 entry, at position i_j. To be read it needs output at
least N_j/2 there. About √m other columns also have a nonzero entry at i_j, and those with fewer than
about N_j nonzero entries would be switched on by mistake.

**Three facts that make it work.**
1. A short column has only about half the usual number of nonzero entries: N_j ≤ 1.1x, against about
   2x for a typical column. (Its +1 half is missing.)
2. So only columns with at most 1.14x nonzero entries are in danger. They are rare: about m^{0.3} of the
   √m columns that meet i_j. Columns that meet the positions of two short columns are rarer still.
   Call these columns **bad**.
3. A bad column has at least 0.15x entries −1. Writing the constant weight 4 on all of them lowers its
   overlap by more than the weight on i_j raises it. The pushed positions of all bad columns together
   are few, about m^{0.35}·x of n ≈ √m, so every other column meets at most 9 of them. That changes
   its overlap by a constant only.

**What the network writes.**
- Long target j: weight w ≈ x/(1000v) on s = 40000v² of its +1 positions, as in Theorem C.
- Short target j: weight B ≈ 0.56x on i_j, and weight 4 on the −1 positions of every bad column that has
  +1 at i_j.

**Exact reading** (Lean: `read`, from the conditions `Typ`). Let y be the output for the target set A.
- Long target: gains at least 2ws ≥ 80vx. All losses together are below that by enough.
- Short target: gains 2B ≥ 1.12x and loses at most 0.01x, and N_j ≤ 1.1x.
- Wrong long column l, not bad, with +1 at some i_j, j ∈ A: then j is the only such short target, so the
  overlap counts at most 1.12x + 0.01x, less than N_l > 1.14x − 1.
- Wrong bad column l: for every j ∈ A with +1 at i_j, the pushed weight cancels B. What remains is at most
  0.01x < 0.3x ≤ N_l.
- Wrong short column: it does not meet i_j for any other short j, and it has fewer than τ entries +1,
  so it gains less than 0.01x.

**The conditions hold** (Lean: `Pr_typ`, `typ_terms`). Each bound uses independence of at most three
columns and one Chernoff estimate (`col_bd`). With P(short) ≤ e⁸·m^{−0.998}:

| Condition | Failure probability, up to powers of ln m |
| --- | --- |
| N_j between 0.3x and 8x for all j | m^{−0.1} |
| Short columns have N_j ≤ 1.1x | m^{−0.002} |
| A short column does not meet i_j of another short column | m^{−0.49} |
| Columns that meet some i_j have at least 0.15x entries −1 | m^{−0.04} |
| A column that meets i_j and is bad because of j does not meet column j elsewhere | m^{−0.19} |
| At most m^{0.35} bad columns | m^{−0.04} |
| Every column meets at most 9 positions of the other bad columns | m^{−0.5} |
| Two columns share at most 4 chosen positions | m^{−0.5} |
| At most m^{0.01} short columns | m^{−0.008} |

**The network** (Lean: `solv_of_typ`). The first layer holds two associative memories on 2n neurons
each: one lights the chosen positions of long targets, the other has one detector for each feature
with a short target. The second layer writes w on the lit positions and the stored vector for each
detected short target. There are at most m^{0.01} short targets, so the stored vectors cost less than
n² bits. ∎

## What this does and does not cover

- Any fixed v, all densities up to (ln m)², independent Bernoulli input code, one step.
- Stacking ±1 codes is not covered.
- The constants are very large and some exponents above are tiny (m^{−0.002}), so this is a statement
  about m → ∞ only.
