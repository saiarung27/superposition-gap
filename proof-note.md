# Closing the log gap for computation in superposition (working note)

22 December 2026. Private draft. Not reviewed by anyone else.

## Setting

This follows Adler and Shavit, arXiv:2409.15318v3, Section 2. A network is a constant number of layers z -> ReLU(Az + b), each of width at most n. Its input is a fixed encoding of a set of at most two active features. A task is given by the parameters. The bit count is the total description length of the parameters.

- **Neural Permutation:** given the encoding of S, output the encoding of pi(S), for a permutation pi of [m].
- **2-AND:** given m' distinct pairs, output the encoding of the set of pairs contained in S. As in the paper, m <= 2m'.

Known: with O(1) bits per parameter on average, n = Omega(sqrt(m' log m')). The paper's construction uses n = O(sqrt(m') log m').

**Claim.** Both tasks are solved exactly, on every input with at most two active features, by O(1) layers of width n = O(sqrt(m' log m')), with O(1) bits per parameter on average. (For the permutation, read m for m'.) With the lower bound, n = Theta(sqrt(m' log m')).

## Encoding

Let L = ceil(log2 m), and write i_1...i_L for the bits of feature i, most significant first. The code c(i) is the 0/1 vector made of:

1. the bits i_l;
2. the products (1 - i_k) i_l for all k != l;
3. a constant 1;
4. a Reed-Solomon codeword of i with each symbol written one-hot.

The set S is encoded as the sum of c(i) over i in S. The dimension is polylogarithmic in m. Part 4 is not used by the network. It lets a fixed linear map followed by a threshold read off any feature, as in the paper: an active feature scores at least K, and an inactive one at most 2(kappa - 1) < K, where K is the number of symbols and kappa the message length.

## Step 1: separate the two features

Let S = {i, j} with i < j. Let s_l = i_l + j_l, let q_kl be the sum of the products in part 2, and let cnt = |S|.

- d_l = [s_l = 1] marks the positions where i and j differ.
- f_l = ReLU(d_l - sum_{r<l} d_r) is 1 exactly at the first such position k*. There i has bit 0 and j has bit 1, because i < j.
- q_{k*,l} counts the features in S with bit 0 at k* and bit 1 at l. Only i has bit 0 at k*, so q_{k*,l} = i_l for l != k*, and i_{k*} = 0.
- So i_l = sum_k ReLU(2 f_k + q_kl - 2). If f_k = 1 the term is q_kl, and if f_k = 0 it is 0 because q_kl <= 2.
- j_l = s_l - i_l.

If |S| <= 1, the count sends the only feature to the first register and marks the second as empty. This takes O(1) layers and O(L^2) neurons.

## Step 2: look up a packed table

Let T have N = 2^R entries of W bits, with W <= N. Split an address into (a, b) with 2^A values of a and N / 2^A values of b.

- One layer makes one-hot vectors for a and for b, with weights in {-1, 0, 1}.
- The next layer has a neuron t_{b,w} = ReLU(sum_a T[a,b,w] [a] + [b] - 1) for each b and each payload bit w. Output bit w is the sum of t_{b,w} over b.

The widths are 2^A + N/2^A and (N/2^A) W. Choosing 2^A within a factor 2 of sqrt(NW) gives width O(sqrt(NW)). The large matrix has 0/1 entries.

**Permutation.** Look up pi(i) and pi(j) in two copies of the table, with N < 2m and W = L. The width is O(sqrt(m log m)).

## Step 3: 2-AND

After Step 1 the ordered pair x = (i, j) is a clean 2L-bit string. We need its index in the list, or "absent". Two-level hashing (Fredman, Komlos and Szemeredi) does this.

- **Level 1.** A GF(2)-linear hash into 2^R buckets, m' <= 2^R < 2m'. The expected sum of squared loads is at most 2m', so some choice gives at most 4m'.
- **Level 2.** A bucket with load r gets a block of 2^e >= r^2 cells, 2^e < 2 r^2, and a Toeplitz hash with O(L)-bit seed. The expected number of collisions is below 1/2, so some seed has none. The blocks have at most 8m' cells in total. Placed in decreasing order of size they are aligned, so adding the offset is a bitwise OR.
- **Table 1** stores the seed, a mask, the offset and a flag for each bucket: O(m') entries of O(L) bits. **Table 2** stores the key, the index and a flag for each cell: O(m') entries of O(L) bits.
- The network hashes x, reads Table 1, applies the stored hash, reads Table 2, and compares the stored key with x. If they agree it outputs the index.

A parity of r bits with sum z is z - 2ReLU(z-1) + 2ReLU(z-2) - ..., which is one layer of r - 1 neurons. All steps other than the two lookups use polylogarithmically many neurons. The width is O(sqrt(m' log m')).

## Step 4: write the output code

At most two features are active in the output. Parts 1 to 4 of c(t) come from the bits of t with polylogarithmically many neurons: products are ReLU(t_l - t_k), and Reed-Solomon symbols are parities. Add the codes of the active outputs. The output has the same form as the input, so networks can be chained.

## Bits

The table layers have 0/1 entries. The one-hot layers have O(n L) nonzero entries, all +-1. Everything else touches polylogarithmically many neurons, with weights of size O(L). Each layer therefore needs O(n^2) bits, which is O(1) per parameter.

## Prescribed random codes

The code above is designed. Suppose instead that the input and output codes are given to us at random. Feature k has code c(k) with one uniformly random position in each of w blocks of size q, so its weight is w and the dimension is n0 = wq. The output uses c'(k), either independent of c or equal to it.

**Lower bound.** Let a network with B bits of parameters compute the permutation pi exactly, with output code c'. Then B = Omega(m w log q) with high probability over the codes.

*Proof, c' independent of c.* Fix c and pi. The network's outputs on the m single-feature inputs are the m vectors c'(pi(k)), so the network determines c'. Each value of c' has probability q^(-wm). There are fewer than 2^(B+1) networks, so the chance that some network with B bits works is at most 2^(B+1) q^(-wm). This is tiny unless B >= m w log2 q - O(1).

*Proof, c' = c.* Fix pi with r cycles. The network and the codes of one feature per cycle determine all the other codes, since the network maps c(k) to c(pi(k)). For a fixed network, reveal the codes along the cycles: each of the m - r others must equal a determined value, which has probability q^(-w). So B >= (m - r) w log2 q - O(1). A random permutation has about ln m cycles.

With O(1) layers of width n and O(1) bits per parameter, n = Omega(sqrt(m w log q)). The first proof applies to the identity map too: this is the cost of the dictionary, not of the task.

*Independent 0/1 entries.* The paper draws each entry of the code as 1 with probability p = Theta(log m / n). Let K be half the expected number of ones, K = pnm/2 = Theta(m log m). With high probability the matrix has at least K ones, and each such matrix has probability at most p^K = 2^(-Theta(m log^2 m)) when n = m^(1/2+o(1)). So a network that outputs such a code exactly needs Omega(m log^2 m) bits, and n = Omega(sqrt(m) log m). **This matches the paper's construction.** Its upper bound is therefore optimal for the codes it uses.

**Upper bound, constant weight.** For a large enough constant w and n0 = Theta(sqrt(m log m)), with high probability over the codes, O(1) layers of width O(n0) with O(1) bits per parameter compute any permutation exactly on at most two active features.

1. In each block, find the first active position and the other one, using prefix sums (0/1 matrices, O(n0) neurons).
2. Three pairs of blocks each give an address for every feature. With enough slack in the table sizes, every feature can be given one of its three addresses with no clash (cuckoo hashing with three choices).
3. The cell stores the full code of its feature and the code of the image: O(w log q) = O(log m) bits. The table has O(m log m) bits, and rows and columns can be balanced as in Step 2.
4. For each address and each of the four first/other combinations, read the cell and accept it only if the stored code fits what was seen. With high probability no c(k) lies inside c(i) + c(j) for k outside {i, j}, because m^3 (2/q)^w -> 0. So exactly the active features are accepted, once each.
5. Write out the stored output positions as one-hot blocks and add.

For growing w, up to order log m, the same plan should give width O(sqrt(m w log m)), building row addresses from more than one block. That step is only sketched.

**Summary for Neural Permutation**, O(1) layers and O(1) bits per parameter:

| Code | Neurons |
|---|---|
| Designed by us | Theta(sqrt(m log m)) |
| Random, constant weight | Theta(sqrt(m log m)) |
| Random, independent entries, about log m ones each (the paper's) | Theta(sqrt(m) log m) |

So the missing log factor is the information content of the dictionary.

## Checks

- `test.py`: designed code, integer weights, exact comparison. Permutations up to m = 2^18 and 2-AND up to m' = 2^17 passed. Smaller sizes were tested on every input.
- `random_code.py`: random codes with w = 8, m from 64 to 8192. All passed, m = 64 and 128 on every input. **At these sizes the width (up to 24,576) is larger than m**, so these runs test correctness, not superposition. The constants are large.

Tests do not prove the claims.

## Weak points to attack

1. The networks decode to clean bits inside. The paper's definition (width below the number of features) allows this. With random codes, at least the input and output are no longer of our choosing.
2. The ingredients are known: packed tables, two-level and cuckoo hashing, counting arguments. The lower bound for random codes is close in spirit to classical capacity results for associative memories (Willshaw, Palm), which must be read and cited.
3. Item 2 of the random-code upper bound needs a precise citation or proof for three separate tables.
4. The 2-AND version for random codes is not written out.
5. At most two active features.
6. Nobody else has checked any of this.
