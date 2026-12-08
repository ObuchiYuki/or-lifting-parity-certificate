# A quadratic bound for lifting certificate complexity to parity certificate complexity with the OR gadget

Yuki Obuchi. Research note, first published 2026-12-08. Not peer-reviewed.

## Abstract

Let C(f) denote the certificate complexity of a Boolean function f, and C⊕(f ∘ OR) the parity certificate complexity of its block composition with the binary OR gadget. Alekseev, Filmus and Smal [AFS] proved C(f) = O(C⊕(f ∘ OR)³), exhibited functions f_m with C(f_m) = m² and C⊕(f_m ∘ OR) ≤ 2m, and asked (Question 5.11 of the journal version) whether the cubic bound can be improved to a quadratic one. We show that for every Boolean function f,

C(f) ≤ 2 · C⊕(f ∘ OR)²,

and more precisely C(f) ≤ (3k² − k)/2 with k = C⊕(f ∘ OR). So the quadratic bound asked in Question 5.11 holds with constant 2 (and with constant 3/2 in the finer form). The proof keeps the framework of [AFS] (its minimum weight lemma and its Lemma 5.8 on parity certificates of large minimum weight) and replaces one step: the upper bound k′ + 2(k″)² on the minimum weight of a parity certificate of size k′ in the presence of a parity certificate of size k″ for the opposite value ([AFS, Lemma 5.9]) is replaced by the linear bound k′ + 2⌊k″/2⌋ − 1. Combined with the separation of [AFS, Theorem 5.5], the exponent 2 cannot be lowered. The same upper bound, with constant 3/2, holds for every gadget that affinely projects to binary OR or to binary AND. We make no statement about decision tree depth or about relations.

## 1. Introduction

### 1.1 Definitions

We follow [AFS]. Throughout, n ≥ 1. For f : {0,1}^n → {0,1} and a gadget g : {0,1}^m → {0,1}, the block composition is (f ∘ g)(z_1, …, z_n) := f(g(z_1), …, g(z_n)) (written f ⋄ g in [AFS]). Throughout, OR is the binary OR. As in [AFS], f has inputs x_1, …, x_n and f ∘ OR has inputs z_{1,1}, z_{1,2}, …, z_{n,1}, z_{n,2}, where x_i corresponds to z_{i,1} ∨ z_{i,2}; the two variables z_{i,1}, z_{i,2} form block i, and each is the twin of the other. We write OR^n(z) := (z_{1,1} ∨ z_{1,2}, …, z_{n,1} ∨ z_{n,2}), and Z(x) := {i ∈ [n] : x_i = 0} for x ∈ {0,1}^n.

The following definitions are those of [AFS, Section 2.2 and Section 5.2], restated in our words.

- Certificate complexity. A certificate for an input x of f is a set S ⊆ [n] such that f(y) = f(x) for every y that agrees with x on S. C(f, x) is the least size of a certificate for x, and C(f) := max_x C(f, x).
- Parity certificate complexity. A parity certificate for an input x of f is a set of linear forms, together with their values at x, such that f is constant on the affine subspace on which all these forms take these values. C⊕(f, x) is the least number of linear forms in a parity certificate for x, and C⊕(f) := max_x C⊕(f, x).
- Minimum weight [AFS, Definition 5.2]. Write a parity certificate as a system Ax = b of affine equations. Its minimum weight is the least Hamming weight of a nonzero vector in the row space of A.

Conventions used in this note. The affine subspace defined by a parity certificate for an input contains that input, so it is nonempty. Its size is the number of linear forms; the dimension of its row space is at most its size (the forms may be linearly dependent, for instance after a restriction). For a nonempty affine subspace of F_2^N the row space is the annihilator of its direction space, so the dimension r of the row space (the codimension of the subspace) and the minimum weight W depend only on the subspace, not on the system chosen to present it. The minimum weight is the minimum over all nonzero vectors of the row space, not over the listed equations; it is defined when r ≥ 1. A parity certificate certifies the value b if the function equals b on its affine subspace.

Restrictions ([AFS, Section 2.1]). A blockwise partial assignment σ to the inputs of f ∘ OR sets, in every block, either both variables or none. OR^n(σ) denotes the partial assignment to x_1, …, x_n induced by applying OR to the blocks set by σ. If σ is blockwise and τ = OR^n(σ), then (f ∘ OR)|_σ = (f|_τ) ∘ OR on the blocks not set by σ.

### 1.2 Results of [AFS]

The following results are from the journal version of [AFS] (restated; ⋄ is written ∘).

- [AFS, Theorem 5.5]. Let n = m², and let f_m : {0,1}^n → {0,1} accept an m × m Boolean matrix if and only if no row has Hamming weight 1. Then C(f_m) = n and C⊕(f_m ∘ OR) ≤ 2m.
- [AFS, Proposition 5.6]. If DT⊕(f ∘ OR) = Θ(DT(f)) for all f, then C(f) = O(C⊕(f ∘ OR)²) for every f. (Its proof in [AFS] uses a result of [ZS].)
- [AFS, Theorem 5.7]. For every f : {0,1}^n → {0,1}, C(f) = O(C⊕(f ∘ OR)³).
- [AFS, Question 5.11] asks: "Can we improve this bound from cubic to quadratic". The question refers to the separation of Theorem 5.5 (in its text the separation is attributed to Proposition 5.6, which is the conditional quadratic upper bound). The same question is repeated in Section 7 (Open problems) of [AFS], in the form: can one show C(f) ≤ O(C⊕(f ∘ OR)²)?

The cubic bound and the question appear with the same content in all versions of [AFS] that we examined: in the three ECCC versions as Question 5.10, in the conference version as an unnumbered question after Theorem 16 (referring to Proposition 15), and in the journal version as Question 5.11.

### 1.3 Statements

**Theorem 1.** For every n ≥ 1 and every f : {0,1}^n → {0,1},

C(f) ≤ 2 · C⊕(f ∘ OR)².

**Theorem 2 (refinement).**

(a) Let f : {0,1}^n → {0,1} be non-constant, let x_0 ∈ {0,1}^n, b := f(x_0), and let z ∈ {0,1}^{2n} be any input with OR^n(z) = x_0. Put k_b := C⊕(f ∘ OR, z) and k_¬b := max{C⊕(f ∘ OR, w) : (f ∘ OR)(w) = ¬b}. Then

C(f, x_0) ≤ Σ_{j=1}^{k_b} (j + 2⌊k_¬b/2⌋ − 1) = k_b(k_b + 1)/2 + k_b(2⌊k_¬b/2⌋ − 1) ≤ k_b(k_b + 1)/2 + k_b(k_¬b − 1).

(b) For every f : {0,1}^n → {0,1}, with k := C⊕(f ∘ OR),

C(f) ≤ (3k² − k)/2 ≤ (3/2) · k² ≤ 2 · k².

Theorem 1 follows from Theorem 2 (b). We nevertheless give a separate proof of Theorem 1 in Section 3, because it is the proof of [AFS, Theorem 5.7] with a single lemma exchanged; Theorem 2 is proved in Section 4 by running the same elimination directly, without the auxiliary parameter.

**Corollary 3 (with [AFS, Theorem 5.5]).** The conclusion of [AFS, Proposition 5.6] holds without its hypothesis. For the functions f_m of [AFS, Theorem 5.5], C(f_m) = m² ≥ C⊕(f_m ∘ OR)²/4. Hence the exponent 2 in Theorem 1 cannot be replaced by a smaller one, and the supremum of C(f)/C⊕(f ∘ OR)² over non-constant f lies between 1/4 and 3/2.

**Corollary 4 (gadgets).** Let g : {0,1}^m → {0,1} be a gadget that affinely projects to binary OR or to binary AND (in the sense of [AFS, Section 5.4]). Then for every f : {0,1}^n → {0,1},

C(f) ≤ (3/2) · C⊕(f ∘ g)².

Scope of Corollary 4. The upper bound covers every gadget that affinely projects to OR or to AND; this includes the gadgets that the proof of [AFS, Theorem 5.15] places in case (ii) (non-affine gadgets that are not AND/OR; by [AFS, Lemma 5.14] they are disjunctions or conjunctions of affine forms) and also the AND/OR gadgets, which that proof places in case (iii). The complementary statement, that the exponent 2 cannot be lowered, is Corollary 3 for g = OR. It must not be read as a statement about every gadget covered by Corollary 4: within the gadgets covered by Corollary 4, the exponent is 1 for AND/OR gadgets (Proposition 4.6) and 2 for the gadgets of case (ii) (Corollary 4 and Proposition 4.7).

### 1.4 Relation to [AFS]

The proof of [AFS, Theorem 5.7] has three ingredients: the minimum weight lemma (Lemma 5.3, applied as Lemma 5.10), Lemma 5.8 (which we call the covering lemma), and an upper bound on the minimum weight of a parity certificate in terms of the sizes of parity certificates for 0 and 1 (Lemma 5.9: at most k′ + 2(k″)², where k′ is the size of the certificate and k″ is the size of a certificate for the opposite value). We use Lemmas 5.3/5.10 and 5.8 as they are and replace Lemma 5.9 by Lemma 2.4 below (at most k′ + 2⌊k″/2⌋ − 1). The parameter K in the proof of Theorem 5.7 then becomes 2k instead of k + 2k² + 1.

## 2. Three lemmas

Lemmas 2.2 and 2.3 are statements about affine subspaces of F_2^{2n}; they do not involve f.

### 2.1 Lemma 5.8 of [AFS] (the covering lemma)

**Lemma 2.1 ([AFS, Lemma 5.8], restated).** Let C be a parity certificate for f ∘ OR of size k and minimum weight at least k. Then there are k indices i_1, …, i_k such that for every input x with x_{i_1} = ⋯ = x_{i_k} = 1 some input z satisfying C has OR^n(z) = x. In particular, some input z satisfying C has OR^n(z) = (1, …, 1).

We use the following variant of its last sentence, with the size replaced by the dimension of the row space (which is at most the size); it does not involve f, and we prove it below along the lines of [AFS]: if U ⊆ F_2^{2m} is a nonempty affine subspace whose row space V has dimension r ≥ 1 and minimum weight at least r, then some z ∈ U satisfies OR^m(z) = (1, …, 1).

Proof of the variant, following the proof in [AFS]. Choose, for t = 1, …, r, a vector ℓ_t ∈ V and a variable p_t = z_{i_t, j_t} such that: p_t is in the support of ℓ_t; the earlier variables p_1, …, p_{t−1} are not in the support of ℓ_t; and the block i_t is different from i_1, …, i_{t−1}. This is possible: the vectors of V that vanish on p_1, …, p_{t−1} form a subspace of dimension at least r − (t − 1) ≥ 1; a nonzero vector ℓ_t in it has weight at least r > t − 1; its support avoids p_1, …, p_{t−1}, and inside the blocks i_1, …, i_{t−1} only the t − 1 twins of p_1, …, p_{t−1} remain, so the support contains a variable p_t of a new block. The matrix (ℓ_t(p_s)) is triangular with ones on the diagonal, so ℓ_1, …, ℓ_r is a basis of V. Now set the twins of p_1, …, p_r to 1 and all variables outside the blocks i_1, …, i_r to 1, and then determine p_r, p_{r−1}, …, p_1 in this order from the equations of ℓ_r, ℓ_{r−1}, …, ℓ_1 (the equation of ℓ_t contains p_t, possibly some of p_{t+1}, …, p_r, and otherwise only variables already set). The resulting z lies in U, and every block contains a variable equal to 1. (The second condition in the proof in [AFS] is written for both variables of the earlier blocks; the construction there, and the argument above, use it only for the earlier pivots. Since the twins are set to 1 before the pivots are determined, this is enough.) □

### 2.2 Certificates of large minimum weight cover every point with few zero blocks

**Lemma 2.2.** Let A ⊆ F_2^{2n} be a nonempty affine subspace, R its row space, r = dim R ≥ 1, and W the minimum weight of R. Let k ≥ r. If x_0 ∈ {0,1}^n satisfies

2 · |Z(x_0)| ≤ W − k,

then there is z ∈ A with OR^n(z) = x_0.

Proof. Since r ≤ k, we have 2|Z(x_0)| ≤ W − r. Write A = {z : Bz = d} with B an r × 2n matrix of rank r whose row space is R. Let T be the set of the 2|Z(x_0)| variables in the blocks of Z(x_0), and T^c its complement. For every nonzero u ∈ F_2^r, the vector u^T B has weight at least W, and its part on T has weight at most |T|, so its part on T^c has weight at least W − |T| ≥ r ≥ 1. Hence the matrix B_{T^c} (the columns of B in T^c) has rank r, the system B_{T^c} w = d has a nonempty solution set A_T ⊆ F_2^{T^c}, and the row space of A_T has dimension r and minimum weight at least W − |T| ≥ r (setting the variables of T to 0 does not change the right-hand side d; in particular T^c is not empty). By Lemma 2.1, applied on the blocks outside Z(x_0), there is w ∈ A_T such that every block outside Z(x_0) contains a variable equal to 1. Let z be 0 on T and w on T^c. Then Bz = B_{T^c} w = d, so z ∈ A, and OR^n(z) = x_0. □

Remark. If the row space is zero then A = F_2^{2n} and the conclusion holds for every x_0; the hypothesis r ≥ 1 is only needed for W to be defined.

### 2.3 Every affine subspace of small codimension contains a point with few zero blocks

**Lemma 2.3.** Let A′ ⊆ F_2^{2n} be a nonempty affine subspace of codimension r (0 ≤ r ≤ 2n). Then there is z′ ∈ A′ with |Z(OR^n(z′))| ≤ ⌊r/2⌋.

Proof. Bring a system defining A′ to reduced row echelon form. There are exactly r pivot variables, and each pivot variable is an affine function of the 2n − r free variables. Set all free variables to 1; this determines the pivot variables and gives a point z′ ∈ A′. A block that contains a free variable has OR equal to 1. A block with OR equal to 0 therefore consists of two pivot variables, and there are at most ⌊r/2⌋ such blocks. □

### 2.4 A linear bound on the minimum weight

**Lemma 2.4 (replacing [AFS, Lemma 5.9]).** Let f : {0,1}^n → {0,1} and b ∈ {0,1}. Suppose that f ∘ OR has a parity certificate A of size k and minimum weight W that certifies b, and a parity certificate A′ of size k′ that certifies ¬b. Then

W ≤ k + 2⌊k′/2⌋ − 1 ≤ k + k′ − 1.

Proof. The affine subspaces of A and A′ are nonempty, and they are disjoint, because f ∘ OR equals b on one and ¬b on the other. So neither is the whole space: the row spaces have dimensions r ≥ 1 and r′ ≥ 1, with r ≤ k and r′ ≤ k′, and W is defined. By Lemma 2.3 there is a point z′ of A′ with |Z(OR^n(z′))| ≤ ⌊r′/2⌋ ≤ ⌊k′/2⌋; for this point f(OR^n(z′)) = ¬b. Suppose that W ≥ k + 2⌊k′/2⌋. Then 2|Z(OR^n(z′))| ≤ W − k, and by Lemma 2.2 there is a point z of A with OR^n(z) = OR^n(z′). Then b = f(OR^n(z)) = f(OR^n(z′)) = ¬b, a contradiction. □

In the notation of [AFS, Lemma 5.9] (C′ of size k′ certifying b, C″ of size k″ certifying the opposite value) the statement reads: the minimum weight of C′ is at most k′ + 2⌊k″/2⌋ − 1. The proof gives the slightly stronger bound W ≤ r + 2⌊r′/2⌋ − 1 in terms of the dimensions of the row spaces.

## 3. Proof of Theorem 1

We repeat the proof of [AFS, Theorem 5.7]; the minimum weight lemma and its use are unchanged, and only the bound on the minimum weight and the value of K differ.

We use [AFS, Lemma 5.10] (which is [AFS, Lemma 5.3] for g = OR), restated: suppose that f ∘ OR has a parity certificate of size at most k at an input z, let K be a parameter, and suppose that C(f, OR^n(z)) > k · K. Then there is a blockwise partial assignment σ to the inputs of f ∘ OR, consistent with z, and a number k′ ≤ k, such that (f ∘ OR)|_σ has a parity certificate of size k′ at z|_σ whose minimum weight is at least K, and C(f|_{OR^n(σ)}, OR^n(z)|_{OR^n(σ)}) > k′K.

Proof of Theorem 1. Let F := f ∘ OR and k := C⊕(F). If k = 0 then F is constant; since OR is surjective, f is constant and C(f) = 0. Let k ≥ 1 and K := 2k. Suppose, for contradiction, that C(f, x_0) > kK for some x_0 ∈ {0,1}^n. Choose z with OR^n(z) = x_0. By the definition of k, F has a parity certificate at z of size at most k. By Lemma 5.10 of [AFS] there are a blockwise partial assignment σ consistent with z and a number k″ ≤ k such that, with τ := OR^n(σ),

- (1) F|_σ = (f|_τ) ∘ OR has a parity certificate A at z|_σ of size k″ and minimum weight at least K;
- (2) C(f|_τ, x_0|_τ) > k″K ≥ 0.

By (2), f|_τ is not constant. In particular the affine subspace of A is not the whole space, so its row space is nonzero and k″ ≥ 1. Let b := f(x_0); the certificate A certifies b. Since f|_τ is not constant, there is an input w of F|_σ with (F|_σ)(w) = ¬b. Let w̃ ∈ {0,1}^{2n} be the input that agrees with σ on the blocks set by σ and with w elsewhere; then F(w̃) = ¬b, and F has a parity certificate at w̃ of size at most k. Substituting the values of σ into its linear forms (and discarding forms that become constant) yields a set A′ of at most k linear forms in the remaining variables; its affine subspace contains w, and F|_σ equals ¬b on it. So A′ is a parity certificate for F|_σ of size at most k that certifies ¬b. (This is the fact, used in [AFS], that restriction does not increase C⊕.)

Applying Lemma 2.4 to the function f|_τ and the certificates A and A′, we get

2k = K ≤ W(A) ≤ k″ + 2⌊k/2⌋ − 1 ≤ 2k − 1,

a contradiction. Hence C(f, x_0) ≤ kK = 2k² for every x_0. □

## 4. Proof of Theorem 2 and of the corollaries; remarks; complements on gadgets

### 4.1 Proof of Theorem 2

(a) Let F := f ∘ OR. We maintain a pair (σ, A): a blockwise partial assignment σ consistent with z, and a set A of linear forms in the variables not set by σ that is a parity certificate for F|_σ = (f|_τ) ∘ OR at z|_σ, where τ := OR^n(σ). Let j denote the number of forms in A. Initially σ is empty and A is a parity certificate for F at z of size k_b. We repeat the following step.

If f|_τ is constant, stop. Otherwise the row space of A is not zero (if it were, F|_σ would be constant, and then f|_τ would be constant because OR is surjective), so j ≥ 1. As in Section 3, there is an input w with (F|_σ)(w) = ¬b, the input w̃ obtained by adding the values of σ satisfies F(w̃) = ¬b, hence C⊕(F, w̃) ≤ k_¬b, and substituting σ gives a parity certificate for F|_σ at w of size at most k_¬b that certifies ¬b. By Lemma 2.4,

W(A) ≤ j + 2⌊k_¬b/2⌋ − 1.

Take a vector v of weight W(A) in the row space of A. By one invertible row operation, replace one form of A by v (this changes neither the affine subspace nor the number of forms). Add to σ all blocks that meet the support of v, at most W(A) of them, with the values of z. After the substitution the equation of v is constant and is satisfied (z satisfies it), so it can be discarded; the remaining at most j − 1 forms, with the new values substituted, form a parity certificate for the new restriction at the restricted z.

The number j decreases strictly in every step, and each term j + 2⌊k_¬b/2⌋ − 1 with j ≥ 1 and k_¬b ≥ 1 is nonnegative. Hence the procedure stops, at the latest when j = 0, and the total number of blocks added to σ is at most Σ_{j=1}^{k_b} (j + 2⌊k_¬b/2⌋ − 1). When it stops, f|_τ is constant, equal to b; the coordinates set by τ, which carry the values of x_0, form a certificate for f at x_0. This proves the inequality; the closed form and the last inequality are arithmetic (2⌊k_¬b/2⌋ ≤ k_¬b).

(b) If f is constant, both sides are 0. Otherwise, for every x_0 we have k_b ≤ k and k_¬b ≤ k; the bound of (a) is nondecreasing in k_b and in k_¬b, so C(f, x_0) ≤ k(k + 1)/2 + k(2⌊k/2⌋ − 1) ≤ k(k + 1)/2 + k(k − 1) = (3k² − k)/2. □

### 4.2 Proof of Corollary 3

By Theorem 2 (b), C(f) = O(C⊕(f ∘ OR)²) for every f, which is the conclusion of [AFS, Proposition 5.6]. For f_m of [AFS, Theorem 5.5], C(f_m) = m² and C⊕(f_m ∘ OR) ≤ 2m, so C(f_m) ≥ C⊕(f_m ∘ OR)²/4; a bound of the form C(f) ≤ c · C⊕(f ∘ OR)^{2−ε} with constants c and ε > 0 would give m² ≤ c · (2m)^{2−ε}, which fails for large m. The two constants are 1/4 (from these functions) and 3/2 (from Theorem 2 (b)). □

### 4.3 Proof of Corollary 4

Recall from [AFS, Section 5.4]: g : {0,1}^m → {0,1} affinely projects to h : {0,1}^p → {0,1} if there are affine functions ℓ_1, …, ℓ_m : F_2^p → F_2 with g(ℓ_1(u), …, ℓ_m(u)) = h(u).

Suppose that g affinely projects to OR, and let Φ : F_2^2 → F_2^m be the affine map (ℓ_1, …, ℓ_m), so that g ∘ Φ = OR. Let Φ^n : F_2^{2n} → F_2^{mn} apply Φ in every block. Then (f ∘ OR)(u) = (f ∘ g)(Φ^n(u)). Given u_0, take a parity certificate for f ∘ g at Φ^n(u_0) of size at most C⊕(f ∘ g). For each of its linear forms ψ, the function ψ ∘ Φ^n is affine; let ψ′ be its linear part. The forms ψ′ define an affine subspace through u_0 that Φ^n maps into the affine subspace of the certificate, so f ∘ OR is constant on it. Hence C⊕(f ∘ OR) ≤ C⊕(f ∘ g), and Theorem 2 (b) gives C(f) ≤ (3/2) · C⊕(f ∘ g)².

Suppose that g affinely projects to AND, g ∘ Φ = AND. Let f†(x_1, …, x_n) := f(¬x_1, …, ¬x_n); then C(f†) = C(f). Let Ψ(u_1, u_2) := Φ(u_1 ⊕ 1, u_2 ⊕ 1), an affine map. Since ¬OR(u_1, u_2) = AND(u_1 ⊕ 1, u_2 ⊕ 1), we get (f† ∘ OR)(u) = (f ∘ g)(Ψ^n(u)), and as before C⊕(f† ∘ OR) ≤ C⊕(f ∘ g). Therefore C(f) = C(f†) ≤ (3/2) · C⊕(f† ∘ OR)² ≤ (3/2) · C⊕(f ∘ g)². □

### 4.4 Remarks

Remark 4.1 (comparison with the proof of [AFS, Lemma 5.9]). The proof in [AFS] is by induction on the size k″ of the certificate C″ for the opposite value. In the induction step, a constraint of C″ of weight at most k″ is satisfied by a partial assignment, which is completed to a blockwise partial assignment τ of at most 2k″ variables; [AFS, Lemma 5.4] is used to see that τ does not contradict C′; and the induction hypothesis is applied to the restricted certificates. Each of the up to k″ steps costs up to 2k″ in the minimum weight of C′, which gives the term 2(k″)². In the proof of Lemma 2.4 the induction is replaced by a single choice of a point: the certificate for the opposite value is not processed at all; we only take one of its points with at most ⌊k″/2⌋ zero blocks (Lemma 2.3), fix exactly those zero blocks to 0 in the other certificate, and apply the covering lemma once (this is Lemma 2.2). The cost in minimum weight is 2⌊k″/2⌋.

Remark 4.2 (equality in the lemmas). The lemmas cannot be improved in the stated form.

- Lemma 2.2: for n = 1 and A = {z_{1,1} ⊕ z_{1,2} = 1} we have r = 1, W = 2, and x_0 = (0) is not covered; the condition 2|Z(x_0)| ≤ W − r + 1 would allow it.
- Lemma 2.3: for every n and 0 ≤ r ≤ 2n, the subspace obtained by setting both variables of ⌊r/2⌋ blocks to 0, and, if r is odd, one further variable to 0, has codimension r, and each of its points has at least ⌊r/2⌋ zero blocks.
- Lemma 2.4: let f = OR_n, so that f ∘ OR is the OR of 2n variables. The single equation "the sum of all 2n variables equals 1" is a parity certificate of size k = 1 and minimum weight W = 2n certifying 1, and the 2n equations "z_{i,j} = 0" form a parity certificate of size k′ = 2n certifying 0. Here W = 2n = k + 2⌊k′/2⌋ − 1.
- Theorem 2 (a): for f = OR_1 (the identity on one bit) and x_0 = 0 we have k_0 = 2, k_1 = 1, and C(f, x_0) and the sum in Theorem 2 (a) are both equal to 1 (the last expression in Theorem 2 (a) is equal to 3).

These examples concern the individual steps. They do not determine the constant in Theorem 1 or Theorem 2 (b).

Remark 4.3 (computations). The accompanying script `verify.py` checks Lemmas 2.2–2.4 on all affine subspaces of F_2^{2n} for n ≤ 3, and Theorem 2 (a) on all non-constant functions with n ≤ 3 (all inputs x_0 and all lifts z). No violation is found, and in each case the version relaxed by 1 has violations. Such computations say nothing about Theorem 1 or Theorem 2 (b) themselves: a non-constant f has C⊕(f ∘ OR) ≥ 2 (by Lemma 2.3, the affine subspace of a parity certificate of size 1 contains a point z with OR^n(z) = (1, …, 1), so certificates of size 1 cannot exist for both values), hence 2k² ≥ 8 ≥ n ≥ C(f) whenever n ≤ 8, and (3k² − k)/2 ≥ 5 ≥ C(f) whenever n ≤ 5. The support for Theorems 1 and 2 (b) is the written proof.

Remark 4.4 (what is not obtained).

- Decision tree depth. We do not obtain the hypothesis of [AFS, Proposition 5.6] (DT⊕(f ∘ OR) = Θ(DT(f))), nor any linear relation between DT(f) and DT⊕(f ∘ OR). Only the conclusion of that proposition is obtained.
- Relations. Lemmas 2.2 and 2.3 do not involve f, but the proof of Lemma 2.4 uses that the set of inputs with the opposite value contains an affine subspace of small codimension (a parity certificate for the opposite value). We make no statement about search problems.
- A product form. The bound of Theorem 2 (a) contains the term k_b(k_b + 1)/2; we do not obtain a bound of the form C(f, x_0) = O(k_b · k_¬b).
- Gadgets. A quadratic gap is not obtained for every gadget covered by Corollary 4. For AND/OR gadgets the bound is linear: Proposition 4.6 below gives C(f) ≤ C⊕(f ∘ g), by the elimination of the proof of [AFS, Theorem 5.12] applied to certificates. For the gadgets that the proof of [AFS, Theorem 5.15] places in case (ii), the exponent 2 is attained: Proposition 4.7 below adapts the functions of [AFS, Theorem 5.5].

Remark 4.5 (on the proof of [AFS, Theorem 5.5 (ii)]). In that proof, a 0-input is certified through a row of Hamming weight 1, and the text says that this can be done using m constraints. A row of weight 1 can be certified by 2m − 1 parity constraints (one variable of the nonzero entry equal to 1 and the other 2(m − 1) variables of the row equal to 0), which suffices for (ii). By Lemma 2.3, every parity certificate of f ∘ OR certifying 0 has size at least 2m − 2, so m constraints do not suffice when m ≥ 3 (and a direct check shows that they do not suffice for m = 2 either). Neither the bound C⊕(f ∘ OR) ≤ 2m nor Corollary 3 is affected.

### 4.5 Gadgets: two complements

The two propositions below complete the picture for the gadgets covered by Corollary 4. Both are direct adaptations of arguments of [AFS], and we do not claim novelty for them: the proof of Proposition 4.6 is the elimination in the proof of [AFS, Theorem 5.12] (which follows the simulation of [CMSS]), transferred from parity decision trees to parity certificates, and the proof of Proposition 4.7 is the construction of the certificates in the proof of [AFS, Theorem 5.5], transferred from OR to a disjunction of affine forms.

Recall from [AFS, Section 5.4] that a gadget is AND/OR if it affinely projects to both binary AND and binary OR.

**Proposition 4.6.** Let g : {0,1}^m → {0,1} be an AND/OR gadget. Then C(f) ≤ C⊕(f ∘ g) for every f : {0,1}^n → {0,1}.

Proof. Let x_0 be a point with C(f, x_0) = C(f). Put h_0 := AND and h_1 := OR, and for each block i choose an affine map Φ_i : F_2^2 → F_2^m with g ∘ Φ_i = h_{(x_0)_i}. For u = (u_1, …, u_n) with u_i ∈ F_2^2 let

F′(u) := f(h_{(x_0)_1}(u_1), …, h_{(x_0)_n}(u_n)) = (f ∘ g)(Φ_1(u_1), …, Φ_n(u_n)).

By the pull-back argument of Section 4.3 (with Φ_i in block i), C⊕(F′, u) ≤ C⊕(f ∘ g) for every u. Let u_0 be the point whose two variables in block i are both equal to (x_0)_i; the block values of F′ at u_0 are x_0. Take a parity certificate S for F′ at u_0, with s linear forms.

We process the equations of S one at a time. During the process we keep a set E of eliminated blocks and, for each i ∈ E, a stopper variable of block i, fixed to the value (x_0)_i, and a pivot variable of block i, expressed as an affine function of the remaining variables. The invariant is that u_0 satisfies all fixings and expressions (the value of a stopper is its value at u_0, and the expression of a pivot is obtained from an equation that u_0 satisfies). To process the t-th equation, substitute the current fixings and expressions into it. If no remaining variable occurs in it, it holds automatically, because u_0 satisfies it; we skip it. Otherwise choose a variable v that occurs in it; v belongs to a block i ∉ E (both variables of a block that has not been eliminated are still present). Fix the twin of v, as the stopper, to (x_0)_i (this substitution does not change the coefficient of v), express v from the equation as the pivot, and add i to E. After all s equations have been processed, |E| ≤ s.

Now give arbitrary values to the variables of the blocks outside E, set the stoppers to their values, and compute the pivots from their expressions in the reverse order of elimination. The result is a point of the affine subspace of S: each equation either was used to define a pivot, or became constant after the substitution and holds with the same value as at u_0. In a block i ∈ E the stopper forces the block value (x_0)_i (a variable equal to 0 forces AND to 0, and a variable equal to 1 forces OR to 1). In the blocks outside E the block values can be chosen freely, because AND and OR are surjective. Hence for every x′ that agrees with x_0 on E there is a point of the affine subspace of S at which F′ takes the value f(x′); since F′ is constant on this subspace, f(x′) = f(x_0). So E is a certificate for f at x_0, and C(f) = C(f, x_0) ≤ |E| ≤ s. As S was an arbitrary parity certificate for F′ at u_0, we get C(f) ≤ C⊕(F′, u_0) ≤ C⊕(f ∘ g). □

**Proposition 4.7.** Let g be a disjunction of d ≥ 2 affine forms that is not affine. Then C⊕(f_m ∘ g) ≤ max(2, d) · m for the functions f_m of [AFS, Theorem 5.5]; for a conjunction of d ≥ 2 affine forms that is not affine, the same holds for f_m†(x) := f_m(¬x). In both cases the function has certificate complexity m², which is at least C⊕² / max(2, d)², where C⊕ denotes the parity certificate complexity of its composition with g.

Proof. Let g = L_1 ∨ ⋯ ∨ L_d with affine forms L_s. An input of f_m ∘ g is an m × m matrix of blocks, and the entry of the matrix in a block is the value of g on that block. Consider a row of the input.

- If all entries of the row are 0 (all L_s vanish on every block of the row), the d equations "the sum of L_s over the m blocks of the row equals 0" (s = 1, …, d) certify that the row does not have Hamming weight 1: if it had weight 1, then on the block of the nonzero entry some L_s would be 1, on the other blocks all forms would be 0, and the sum for this s would be 1.
- If the row has weight at least 2, take two entries equal to 1 and, for each of them, one form L_s with value 1 on its block (2 equations).
- If the row has weight 1, take one form with value 1 on the block of the nonzero entry and all d forms, with value 0, on the other m − 1 blocks (d(m − 1) + 1 equations); this certifies that the row has weight exactly 1.

The value of f_m depends only on whether some row has weight 1. For a 1-input, the certificates of all rows together have at most max(2, d) · m equations; for a 0-input, one row of weight 1 is certified with at most d(m − 1) + 1 equations. Hence C⊕(f_m ∘ g) ≤ max(2, d) · m, and C(f_m) = m² by [AFS, Theorem 5.5]. If g is a conjunction of affine forms, then ¬g is the disjunction of the forms L_s ⊕ 1, and f_m† ∘ g = f_m ∘ (¬g) with C(f_m†) = m². □

By [AFS, Lemma 5.14], every gadget that the proof of [AFS, Theorem 5.15] places in case (ii) is a non-affine disjunction or conjunction of affine forms (so d ≥ 2). Together with Corollary 4, the exponent is therefore 2 from both sides for each of these gadgets, with constants depending on g. For g = OR (d = 2) the bound of Proposition 4.7 is the 2m of [AFS, Theorem 5.5]. The accompanying `verify.py` checks small cases of both propositions (Proposition 4.6 for the AND/OR gadget MAJ_3 and all f with n ≤ 2; the certificates of Proposition 4.7 for several gadgets with m = 2).

## 5. Questions

1. The constant. Determine the smallest constant c such that C(f) ≤ c · C⊕(f ∘ OR)² for every f. By Corollary 3, the supremum of C(f)/C⊕(f ∘ OR)² over non-constant f lies between 1/4 and 3/2.
2. Decision tree depth. Is DT(f) = O(DT⊕(f ∘ OR)) (the hypothesis of [AFS, Proposition 5.6])? Can Lemmas 2.2 and 2.3 be applied to the leaves of a parity decision tree?
3. Relations. Does a quadratic bound hold for search problems lifted with the OR gadget? The step that fails in the present proof is described in Remark 4.4.
4. A product form. Is C(f, x_0) = O(k_b · k_¬b) in the notation of Theorem 2 (a)?

## 6. Formalization status

There is no Lean formalization; the proofs are on paper only. The script `verify.py` checks small instances (see Remark 4.3), not the theorems.

## References

- [AFS] Yaroslav Alekseev, Yuval Filmus, Alexander V. Smal. Lifting dichotomies. computational complexity 34, article 18 (2025). https://doi.org/10.1007/s00037-025-00276-5. Conference version: 39th Computational Complexity Conference (CCC 2024), LIPIcs 300, 9:1–9:18, https://doi.org/10.4230/LIPIcs.CCC.2024.9. Full version: ECCC TR24-037 (three versions, 2024).
- [CMSS] Arkadev Chattopadhyay, Nikhil S. Mande, Swagato Sanyal, Suhail Sherif. Lifting to Parity Decision Trees via Stifling. 14th Innovations in Theoretical Computer Science Conference (ITCS 2023), LIPIcs 251, 33:1–33:20.
- [ZS] Zhiqiang Zhang, Yaoyun Shi. On the parity complexity measures of Boolean functions. Theoretical Computer Science 411(26), 2612–2618 (2010).
