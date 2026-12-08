# Statements and check levels

Check levels count independent checks by AI agents: "same-family" means checkers built on the same model family as the derivation (Claude by Anthropic); "cross-family" means a checker built on a different family (Gemini by Google). No human expert has reviewed these proofs, and nothing here is formalized in Lean. Numbering follows [PROOF.md](PROOF.md).

Notation: C is certificate complexity, C⊕ is parity certificate complexity, OR is the binary OR gadget, f ∘ g is block composition.

| # | Statement | Check level | Computation in `verify.py` |
|---|---|---|---|
| Lemma 2.2 | A nonempty affine subspace A ⊆ F_2^{2n} with row-space dimension r ≥ 1 and minimum weight W contains a z with OR^n(z) = x_0 whenever 2·#{i : (x_0)_i = 0} ≤ W − k for some k ≥ r. | same-family 2 / cross-family 1 | all affine subspaces, n ≤ 3; relaxed by 1 fails |
| Lemma 2.3 | An affine subspace of F_2^{2n} of codimension r contains a point with at most ⌊r/2⌋ zero blocks. | same-family 2 / cross-family 1 | all affine subspaces, n ≤ 3; relaxed by 1 fails |
| Lemma 2.4 | If f ∘ OR has a parity certificate of size k and minimum weight W for one value and a parity certificate of size k′ for the other value, then W ≤ k + 2⌊k′/2⌋ − 1. | same-family 2 / cross-family 1 | all f, n ≤ 3 (dimension form); relaxed by 1 fails |
| Theorem 1 | C(f) ≤ 2·C⊕(f ∘ OR)² for every n ≥ 1 and every f. | same-family 2 / cross-family 1 | consistency only (n ≤ 3 cannot violate it) |
| Theorem 2 (a) | Pointwise bound C(f, x_0) ≤ Σ_{j=1}^{k_b} (j + 2⌊k_¬b/2⌋ − 1) for non-constant f. | same-family 2 / cross-family 1 | all non-constant f, n ≤ 3, all x_0 and lifts; relaxed by 1 fails |
| Theorem 2 (b) | C(f) ≤ (3k² − k)/2 with k = C⊕(f ∘ OR). | same-family 2 / cross-family 1 | consistency only |
| Corollary 3 | With [AFS, Theorem 5.5]: the exponent 2 cannot be lowered; the supremum of C(f)/C⊕(f ∘ OR)² over non-constant f is between 1/4 and 3/2. | arithmetic from Theorem 2 (b) and [AFS, Theorem 5.5]; checked in both families | f_2 of [AFS, Theorem 5.5] (and f_3 with `--deep`) |
| Corollary 4 | C(f) ≤ (3/2)·C⊕(f ∘ g)² for every gadget g that affinely projects to binary OR or AND. | same-family 1 / cross-family 1 | several 3-bit gadgets, all f with n ≤ 2 |
| Proposition 4.6 | C(f) ≤ C⊕(f ∘ g) for AND/OR gadgets g. Adaptation of the proof of [AFS, Theorem 5.12]; no novelty claimed. | same-family 1 / cross-family 1 | MAJ_3, all f with n ≤ 2 |
| Proposition 4.7 | For a non-affine disjunction (or conjunction) g of d ≥ 2 affine forms, C⊕(f_m ∘ g) ≤ max(2, d)·m (or for f_m†). Adaptation of the proof of [AFS, Theorem 5.5]; no novelty claimed. | same-family 1 / cross-family 1 | explicit certificates for several gadgets, m = 2 (m = 3 on samples with `--deep`) |

The English text of the note was checked once more in each family; the corrections from those checks are included. Results of [AFS] used in the proof (Lemmas 5.3/5.10 and 5.8) are cited, and Lemma 5.8 is re-proved in the form used (Section 2.1 of PROOF.md).

[AFS] Y. Alekseev, Y. Filmus, A. V. Smal. Lifting dichotomies. computational complexity 34, article 18 (2025).
