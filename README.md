# A simultaneous subcube theorem

Proof and formalization, 2026-12-13. The statement is Conjecture 1 in [Karpas's 2017 MathOverflow post](https://mathoverflow.net/questions/285963/two-possible-generalizations-of-a-theorem-of-kotlov-about-the-hamming-cube). The result concerns ordinary vertex connectivity, not Conjecture 2 about facet connectivity, and is independent of Frankl's union-closed sets conjecture. This is AI-assisted work; priority and journal significance are not claimed.

**Theorem.** Let \(S\subseteq\{0,1\}^n\) with \(2^k|S|<2^n\), where \(0\le k\le n\). There is a single connected component C of the induced graph on the undeleted vertices such that, for every k-element set of coordinate directions, C contains all vertices of some k-dimensional face in those directions. The position of the face can depend on the directions. The strict bound is best possible: deleting the points whose first k bits are all zero destroys every face parallel to those k axes.

**Proof.** Work with integer functions on the cube. Write \(x^i\) for the toggle of bit i and set
\[
 (\gamma_i f)(x)=(-1)^{\sum_{h<i}x_h} f(x^i).
\]
These real symmetric signed flips are involutions and anticommute in distinct directions, by comparing the order of two flips. They are the individual directions in the familiar signed cube adjacency matrix (compare Hao Huang, https://arxiv.org/pdf/1907.00847, Lemma 2.2). For integer weights \(a_{ji}\), put \(A_j=\sum_i a_{ji}\gamma_i\) for \(1\le j\le k\). We have
\[
 A_j^2=q_j I,\quad q_j=\sum_i a_{ji}^2,\qquad
 A_j A_l+A_l A_j=2\sum_i a_{ji}a_{li}\,I.
\]
Consequently every word in the A's is an integer linear combination of the \(2^k\) ordered square-free words, including the identity. For example move the lowest subscript left using the mixed relation, deleting any adjacent repetition by the square relation; terms with two fewer factors are handled first by induction.

Choose the weights so that for each ordered k-tuple \(J=(i_1,\dots,i_k)\) of distinct directions there is an integer \(m_J>1\) with \(a_{ji}\equiv \mathbf1_{\{i=i_j\}}\bmod m_J\). This needs no primality. Begin with all coefficients zero and \(M=1\). On adding a tuple, replace the matrix of coefficients by \((1+M)a-M E_J\), where \(E_J\) has the indicated coordinate rows, and set the new modulus to \(1+M\); then update M to \(M(1+M)\). All previous moduli divide the old M, so every old congruence is preserved. The construction even permits repeated entries in J.

Let W be the additive group of all integer functions f for which \((Af)(s)=0\) for all \(s\in S\) and all ordered square-free words A. The number of scalar homogeneous linear constraints is \(2^k|S|<2^n\), so W contains a nonzero integer function (one can solve over the rationals and clear denominators, or perform integer pivot elimination). The identity word gives \(f|_S=0\). The word relations imply \(A_jW\subseteq W\) for every j.

Fix a component C containing a nonzero value of some member of W. There is a largest positive integer d dividing every value \(g(x)\) with \(g\in W,\ x\in C\): the possible divisors include 1 and are bounded by the absolute value of the chosen nonzero integer. This step uses values on C only and does not assume that zeroing a function off C preserves W.

For any tuple J with modulus \(m=m_J\) let
\[
 D_J=\{x\in C:\ \exists g\in W,\ dm\nmid g(x)\}.
\]
It is nonempty since \(dm>d\). If \(x\in D_J\) with witness g then \(dm\nmid q_jg(x)\) for every j: indeed \(m\mid q_j-1\) and \(d\mid g(x)\). Set \(h=A_jg\in W\). Every neighbor of x is either in C, where all h-values are divisible by d, or in S, where they vanish. If \(dm\mid h(x^{i_j})\), then every term in the signed expansion of \(A_jh(x)\) is divisible by dm; all other coefficients are multiples of m. This contradicts \(A_jh(x)=q_jg(x)\). Hence the designated neighbor is not deleted, belongs to C and lies in \(D_J\), with witness h. Thus \(D_J\) is closed under all selected toggles, so the face through any vertex in \(D_J\) in the prescribed directions is wholly in C. C was fixed before J. ∎

**Scope and locality.** The argument never needs to restrict an invariant vector by setting it to zero off C before applying an operator: such a restriction can destroy cancellation at deleted vertices. We only evaluate twice on undeleted vertices, using that the full intermediate vector is itself in W and therefore vanishes on S. The proof is independent of union closure.

## Formal verification

[SimultaneousSubcubes.lean](SimultaneousSubcubes.lean) proves `Subcube.one_component` from cube adjacency and the deletion bound, with a single surviving root chosen before the direction tuple. The Lean statement quantifies over all direction tuples, including repeated coordinates, so it includes every prescribed set of distinct directions. It uses only `Std` and no placeholders or external certificates.

Use Lean **4.35.0**:

```sh
lean --trust=0 -DwarningAsError=true --stdin < SimultaneousSubcubes.lean
```

Two independent strict replays passed. The main theorem uses only `propext`, `Classical.choice`, and `Quot.sound`. File SHA-256: `f9c3ed6a6968ad798f00fbe96d0dc33240d57b74a95633f8ee7b3ce29df32afb`. The explicit construction at equality is part of the written proof; the strict implication is the formalized theorem.
