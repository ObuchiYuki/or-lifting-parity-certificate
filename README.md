# A quadratic bound for lifting certificate complexity to parity certificate complexity with the OR gadget

**For every Boolean function f, C(f) ≤ 2 · C⊕(f ∘ OR)², and more precisely C(f) ≤ (3k² − k)/2 with k = C⊕(f ∘ OR). The quadratic bound asked in Question 5.11 of Alekseev–Filmus–Smal, "Lifting dichotomies", holds with constant 2 (finer constant 3/2).**

[![verify](https://github.com/ObuchiYuki/or-lifting-parity-certificate/actions/workflows/verify.yml/badge.svg)](https://github.com/ObuchiYuki/or-lifting-parity-certificate/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24970472.svg)](https://doi.org/10.5281/zenodo.24970472)

**Author:** Yuki Obuchi  
**First published:** 2026-12-08  
**DOI:** [10.5281/zenodo.24970472](https://doi.org/10.5281/zenodo.24970472) (all versions)  
**Status:** research note (not peer-reviewed). The proofs are on paper only ([PROOF.md](PROOF.md)); there is no Lean formalization. [verify.py](verify.py) checks small instances by brute force.

## Setting

- f : {0,1}^n → {0,1} is a Boolean function and OR is the binary OR. The block composition f ∘ OR has 2n inputs z_{i,1}, z_{i,2}, and (f ∘ OR)(z) = f(z_{1,1} ∨ z_{1,2}, …, z_{n,1} ∨ z_{n,2}).
- **Certificate complexity** C(f, x) is the least number of input positions whose values at x force the value f(x); C(f) = max_x C(f, x).
- **Parity certificate complexity** C⊕(F, z) is the least number of linear forms over F_2 whose values at z force the value F(z) (that is, F is constant on the affine subspace through z that they define); C⊕(F) = max_z C⊕(F, z).

These are the definitions of Alekseev, Filmus and Smal [AFS]. There, Theorem 5.7 gives C(f) = O(C⊕(f ∘ OR)³), Theorem 5.5 gives functions f_m with C(f_m) = m² and C⊕(f_m ∘ OR) ≤ 2m, and Question 5.11 (and Section 7) asks whether the cubic bound can be improved to a quadratic one.

## Results

| | Statement |
| :--- | :--- |
| **Theorem 1** | C(f) ≤ 2 · C⊕(f ∘ OR)² for every n ≥ 1 and every f : {0,1}^n → {0,1}. |
| **Theorem 2 (a)** | For non-constant f, x_0, b = f(x_0), any z with OR^n(z) = x_0, k_b = C⊕(f ∘ OR, z), and k_¬b the largest C⊕(f ∘ OR, w) over inputs w of value ¬b: C(f, x_0) ≤ Σ_{j=1}^{k_b} (j + 2⌊k_¬b/2⌋ − 1). |
| **Theorem 2 (b)** | C(f) ≤ (3k² − k)/2 ≤ (3/2) k² with k = C⊕(f ∘ OR). |
| **Corollary 3** | With [AFS, Theorem 5.5]: the conclusion of [AFS, Proposition 5.6] holds without its hypothesis; the exponent 2 cannot be lowered; the supremum of C(f)/C⊕(f ∘ OR)² over non-constant f lies between 1/4 and 3/2. |
| **Corollary 4** | C(f) ≤ (3/2) · C⊕(f ∘ g)² for every gadget g that affinely projects to binary OR or to binary AND. |
| Proposition 4.6 | For AND/OR gadgets g, C(f) ≤ C⊕(f ∘ g) (an adaptation of the proof of [AFS, Theorem 5.12]). |
| Proposition 4.7 | For non-affine disjunctions or conjunctions g of d ≥ 2 affine forms, the functions of [AFS, Theorem 5.5] give C ≥ C⊕(· ∘ g)²/max(2, d)² (an adaptation of the proof of [AFS, Theorem 5.5]). |

Propositions 4.6 and 4.7 are direct adaptations of arguments of [AFS]; they are included to describe the scope of Corollary 4 (exponent 1 for AND/OR gadgets, exponent 2 for the other gadgets that Corollary 4 covers), not as new results.

## The idea

The proof keeps the framework of the proof of [AFS, Theorem 5.7]: the minimum weight lemma ([AFS, Lemmas 5.3/5.10]) and the covering lemma for parity certificates of large minimum weight ([AFS, Lemma 5.8]). It replaces one step. [AFS, Lemma 5.9] bounds the minimum weight of a parity certificate of size k′ for one value by k′ + 2(k″)², where k″ is the size of a parity certificate for the other value. We replace it by the linear bound k′ + 2⌊k″/2⌋ − 1 (Lemma 2.4), using two facts about affine subspaces of F_2^{2n} that do not involve f:

1. **Lemma 2.3.** An affine subspace of codimension r contains a point with at most ⌊r/2⌋ blocks equal to (0, 0) (set all free variables of an echelon form to 1).
2. **Lemma 2.2.** An affine subspace with row-space dimension r and minimum weight W contains a preimage under OR^n of every x_0 with 2 · #{i : x_i = 0} ≤ W − r (fix the zero blocks and apply the covering lemma).

A point of the certificate for the other value with few zero blocks (fact 1) would otherwise be covered by the certificate of large minimum weight (fact 2), a contradiction. With the linear bound, the parameter K in the proof of [AFS, Theorem 5.7] becomes 2k instead of k + 2k² + 1, which gives Theorem 1. Running the same elimination directly gives the constant 3/2 (Theorem 2).

[PROOF.md](PROOF.md) has the definitions, all proofs, remarks on equality cases, and open questions. [STATEMENTS.md](STATEMENTS.md) lists every statement with its check level. [paper/](paper/) has the same note in LaTeX.

## Verification

- There is no Lean formalization; the proofs are on paper only.
- The derivations were developed with AI assistance (Claude by Anthropic). The statements and their proofs were checked by AI agents: independent adversarial checks by agents of the same model family (including derivations from scratch before seeing the candidate proof), and a cross-family check by Gemini (Google). The written note had one more check in each family. No error was found in these checks.
- No human expert has reviewed the proofs, and the note is not peer-reviewed.
- The results of [AFS] that the proof uses (Lemmas 5.3/5.10 and 5.8) are cited; Lemma 5.8 is re-proved in the form used here (Section 2.1 of PROOF.md).

### verify.py

[verify.py](verify.py) uses only the Python standard library (3.10+) and exact integer arithmetic. It checks, by brute force:
- Lemmas 2.2, 2.3 and 2.4 on every affine subspace of F_2^{2n} for n ≤ 3 (and every f for Lemma 2.4), with a detection test: each lemma relaxed by 1 has violations;
- Theorem 2 (a) for every non-constant f with n ≤ 3, every x_0 and every lift z, with the same detection test;
- Theorem 1 and Theorem 2 (b) for every f with n ≤ 3; these small instances cannot violate the theorems (Remark 4.3 of PROOF.md), so this is a consistency check only;
- the equality examples of Remark 4.2, the functions f_2 of [AFS, Theorem 5.5] (C(f_2) = 4 and explicit parity certificates of size ≤ 4) and the facts of Remark 4.5;
- Proposition 4.6 for the AND/OR gadget MAJ_3, Corollary 4 for several 3-bit gadgets (all f with n ≤ 2), and the certificates of Proposition 4.7 for several gadgets with m = 2.

It checks small instances, not the theorems.

```sh
python3 verify.py          # about 25 seconds
python3 verify.py --deep   # adds m = 3 checks on samples, about 1 minute
```

## Scope and limits

- The result is about certificate complexity and parity certificate complexity. It gives no relation between decision tree depth DT(f) and parity decision tree depth DT⊕(f ∘ OR); in particular it does not give the hypothesis of [AFS, Proposition 5.6], only its conclusion.
- It makes no statement about relations (search problems).
- The smallest admissible constant is not determined: Corollary 3 places it between 1/4 and 3/2.
- Corollary 4 is an upper bound. The exponent 2 is not attained for every gadget it covers: for AND/OR gadgets the relation is linear (Proposition 4.6).

## Related work and literature search

- [AFS] Y. Alekseev, Y. Filmus, A. Smal, *Lifting dichotomies*, computational complexity 34:18 (2025); CCC 2024; ECCC TR24-037. The question appears in all versions (ECCC: Question 5.10; CCC: an unnumbered question after Theorem 16; journal: Question 5.11).
- [CMSS] A. Chattopadhyay, N. S. Mande, S. Sanyal, S. Sherif, *Lifting to parity decision trees via stifling*, ITCS 2023.
- [ZS] Z. Zhang, Y. Shi, *On the parity complexity measures of Boolean functions*, Theoretical Computer Science 411 (2010).
- In our literature search (all five versions of [AFS], citing works listed by OpenAlex, Semantic Scholar and Crossref, recent arXiv and ECCC listings, the authors' pages, and web searches) we did not find an earlier quadratic bound of this form. The argument is short and uses only elementary linear algebra over F_2 on top of the framework of [AFS], so an earlier or independent derivation may exist. This note makes no priority claim.

## How to cite

Use GitHub's "Cite this repository" button, or see [CITATION.cff](CITATION.cff).

> Yuki Obuchi. *A quadratic bound for lifting certificate complexity to parity certificate complexity with the OR gadget.* Research note, 2026. Zenodo. https://doi.org/10.5281/zenodo.24970472. https://github.com/ObuchiYuki/or-lifting-parity-certificate

## Acknowledgments

The argument was found, and the proofs, the write-up and the verifier were drafted and checked, with the help of AI assistants (Claude by Anthropic; Gemini by Google for an independent cross-family check).

## License

Code (`verify.py`): [MIT](LICENSE). Text (README, PROOF.md, STATEMENTS.md, `paper/`): [CC BY 4.0](LICENSE-docs).
