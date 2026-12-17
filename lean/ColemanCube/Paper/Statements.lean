/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ColemanCube.Defs.RosatiOrder
public import ColemanCube.Defs.SuccessiveMinima
public import ColemanCube.Defs.ArithmeticGeom
import ColemanCube.Proofs.Section2Upper
import ColemanCube.Proofs.Section3ScalarW
import ColemanCube.Proofs.Section3ConstructHm
import ColemanCube.Proofs.Section4Index
import ColemanCube.Proofs.Section4Gap
import ColemanCube.Proofs.Section5Moduli
import ColemanCube.Proofs.Section6Removal

@[expose] public section

/-!
# Paper Statements — Weak Bombieri–Lang Implies Coleman's Endomorphism Conjecture

Single-writer statement file matching every numbered theorem, proposition, lemma, and corollary
of the paper, together with the non-vacuity witness for `RosatiEndOrder` and the pure-algebra
orthogonal trace splitting lemma of Section 6.
-/

open scoped Matrix

namespace ColemanCube

/-! ## Non-vacuity witness -/

/-- For every `g ≥ 1`, `RosatiEndOrder g` is inhabited (by the generic order `E = ℤ`). -/
theorem nonempty_rosatiEndOrder (g : ℕ) (hg : 0 < g) : Nonempty (RosatiEndOrder g) :=
  nonempty_rosatiEndOrder_proved g hg

/-! ## Section 2 — Upper bound via column Gram matrices -/

/-- Lemma 2.1: The lattice `(E^3, β_H)` has determinant `det(β_H) = δ^3`. -/
theorem lemma_2_1_det_beta {g : ℕ} (O : RosatiEndOrder g) (H : PrincipalPolarization O) :
    (betaHGram O H).det = (discriminant O : ℤ) ^ 3 :=
  lemma_2_1_det_beta_proved O H

/-- Lemma 2.2: For any positive self-adjoint unit `H ∈ Mat_3(E)`, there exists a `ℤ`-basis
`x_1, …, x_b` of `E^3` (`b = 3 r`) with `β_H(x_i, x_i)^{1/2} ≤ C_0 = 2^{b^2} δ^{3/2}`. -/
theorem lemma_2_2_short_basis {g : ℕ} (O : RosatiEndOrder g) (H : PrincipalPolarization O) :
    ∃ B : Module.Basis (Fin (3 * O.r)) ℤ (Fin 3 → O.E),
      ∀ i : Fin (3 * O.r), Real.sqrt (betaH O H (B i) (B i) : ℝ) ≤ C0 O :=
  lemma_2_2_short_basis_proved O H

/-- Lemma 2.3: If two `ℤ`-bases `x_1, …, x_b` and `x'_1, …, x'_b` of `E^3` have identical
upper-triangular `E`-valued Gram entries `x_i* H x_j = (x'_i)* H' x'_j` (`i ≤ j`), then
`H` and `H'` are `GL_3(E)`-equivalent. -/
theorem lemma_2_3_gram_determines {g : ℕ} (O : RosatiEndOrder g)
    (H H' : PrincipalPolarization O)
    (x x' : Module.Basis (Fin (3 * O.r)) ℤ (Fin 3 → O.E))
    (hgram : ∀ i j : Fin (3 * O.r), i ≤ j →
      colPairing O H.mat (x i) (x j) = colPairing O H'.mat (x' i) (x' j)) :
    PolEquiv O H H' :=
  lemma_2_3_gram_determines_proved O H H' x x' hgram

/-! ## Section 3 — Constructing polarizations in the product genus -/

/-- Lemma 3.1: For every odd integer `m > 1`, there exist `W ∈ SL_3(ℤ)` and integers `B, u`
coprime to `m` such that `Wᵀ W ≡ J(B, u) (mod m^3)`. -/
theorem lemma_3_1_scalar_W (m : ℕ) (hm1 : 1 < m) (hodd : Odd m) :
    ∃ (W : Matrix (Fin 3) (Fin 3) ℤ) (B u : ℤ),
      W.det = 1 ∧
      Nat.Coprime B.natAbs m ∧
      Nat.Coprime u.natAbs m ∧
      ∀ i j : Fin 3, ((m ^ 3 : ℕ) : ℤ) ∣ ((Wᵀ * W) i j - matJ B u i j) :=
  lemma_3_1_scalar_W_proved m hm1 hodd

/-- Proposition 3.2: For every odd `m ≥ 1` (with `W, B, u` as in Lemma 3.1 and `2 B k ≡ -u (mod m^3)`
for `m > 1`, and `W = I` for `m = 1`), the matrix `T_m = W V d_m` yields a principal polarization
`H_m = T_m* T_m` in the product genus satisfying `m T_m, m T_m⁻¹ ∈ Mat_3(E)` and
`H_m - Wᵀ W ∈ m Mat_3(E)`. -/
theorem prop_3_2_construct_Hm {g : ℕ} (O : RosatiEndOrder g) (z : O.E)
    (m : ℕ) (hm : 0 < m) (hodd : Odd m)
    (W : Matrix (Fin 3) (Fin 3) ℤ) (B u k : ℤ)
    (hW1 : m = 1 → W = 1)
    (hWdet : W.det = 1)
    (hB : 1 < m → Nat.Coprime B.natAbs m)
    (hu : 1 < m → Nat.Coprime u.natAbs m)
    (hWJ : 1 < m → ∀ i j : Fin 3, ((m ^ 3 : ℕ) : ℤ) ∣ ((Wᵀ * W) i j - matJ B u i j))
    (hk : 1 < m → ((m ^ 3 : ℕ) : ℤ) ∣ (2 * B * k + u)) :
    ∃ (Tm_unit : (Matrix (Fin 3) (Fin 3) (RatAlg O))ˣ)
      (H : PrincipalPolarization O),
      Tm_unit.val = matTm O W z k m ∧
      (∃ A : Matrix (Fin 3) (Fin 3) O.E,
        (m : ℚ) • Tm_unit.val = matToQ O A) ∧
      (∃ Ainv : Matrix (Fin 3) (Fin 3) O.E,
        (m : ℚ) • (Tm_unit⁻¹ : (Matrix (Fin 3) (Fin 3) (RatAlg O))ˣ).val = matToQ O Ainv) ∧
      matToQ O H.mat = matStarQ O Tm_unit.val * Tm_unit.val ∧
      (∃ Z : Matrix (Fin 3) (Fin 3) O.E,
        H.mat - matIntToE O (Wᵀ * W) = (m : ℤ) • Z) ∧
      InProductGenus O H :=
  prop_3_2_construct_Hm_proved O z m hm hodd W B u k hW1 hWdet hB hu hWJ hk

/-! ## Section 4 — Distinguishing polarization classes by relative covolumes -/

/-- Lemma 4.1 (Invariance of relative covolumes): Under a gap failure
`b_{i+1} > (4 U^2 - 1) b_i` (`1 ≤ i < r`), if `H_m` and `H_n` (for distinct odd
`m, n ∈ {1, 3, …, 2 U + 1}` with `m T_m, m T_m⁻¹, n T_n, n T_n⁻¹ ∈ Mat_3(E)`) are
`GL_3(E)`-equivalent, then `c_m = c_n`. -/
theorem lemma_4_1_gap_traps {g : ℕ} (hg : 0 < g) (O : RosatiEndOrder g)
    (i : ℕ) (hi1 : 1 ≤ i) (hir : i < O.r)
    (hgap : (4 * (productGenusCount O : ℝ) ^ 2 - 1) * bVal O i < bVal O (i + 1))
    (m n : ℕ) (hm_pos : 0 < m) (hn_pos : 0 < n)
    (hm_odd : Odd m) (hn_odd : Odd n)
    (hm_le : m ≤ 2 * productGenusCount O + 1)
    (hn_le : n ≤ 2 * productGenusCount O + 1)
    (hmn : m ≠ n)
    (Tm Tn : (Matrix (Fin 3) (Fin 3) (RatAlg O))ˣ)
    (Hm Hn : PrincipalPolarization O)
    (hHm_fac : matToQ O Hm.mat = matStarQ O Tm.val * Tm.val)
    (hHn_fac : matToQ O Hn.mat = matStarQ O Tn.val * Tn.val)
    (hTm_int : ∃ Am : Matrix (Fin 3) (Fin 3) O.E,
      (m : ℚ) • Tm.val = matToQ O Am)
    (hTm_inv_int : ∃ Aminv : Matrix (Fin 3) (Fin 3) O.E,
      (m : ℚ) • (Tm⁻¹ : (Matrix (Fin 3) (Fin 3) (RatAlg O))ˣ).val = matToQ O Aminv)
    (hTn_int : ∃ An : Matrix (Fin 3) (Fin 3) O.E,
      (n : ℚ) • Tn.val = matToQ O An)
    (hTn_inv_int : ∃ Aninv : Matrix (Fin 3) (Fin 3) O.E,
      (n : ℚ) • (Tn⁻¹ : (Matrix (Fin 3) (Fin 3) (RatAlg O))ˣ).val = matToQ O Aninv)
    (heq : PolEquiv O Hm Hn) :
    relCovolume O i Tm.val m = relCovolume O i Tn.val n :=
  lemma_4_1_gap_traps_proved hg O i hi1 hir hgap m n hm_pos hn_pos hm_odd hn_odd
    hm_le hn_le hmn Tm Tn Hm Hn hHm_fac hHn_fac hTm_int hTm_inv_int hTn_int hTn_inv_int heq

/-- Lemma 4.2 (Explicit index formula): For every odd `m ≥ 1` and `T_m = W V d_m` with `W ∈ SL_3(ℤ)`
and `k` coprime to `m`, `c_m = [O_i^2 : R_m] / m^i`. -/
theorem lemma_4_2_cm_formula {g : ℕ} (hg : 0 < g) (O : RosatiEndOrder g)
    (i : ℕ) (hi1 : 1 ≤ i) (hir : i < O.r)
    (hdim : Module.finrank ℚ (shortSubspace O i) = i)
    (z : O.E) (m : ℕ) (hm : 0 < m) (hodd : Odd m)
    (W : Matrix (Fin 3) (Fin 3) ℤ) (k : ℤ)
    (hW1 : m = 1 → W = 1)
    (hWdet : W.det = 1)
    (hk : 1 < m → Nat.Coprime k.natAbs m) :
    relCovolume O i (matTm O W z k m) m =
      ((congSubgroupRm O i z m).index : ℚ) / ((m : ℚ) ^ i) :=
  lemma_4_2_cm_formula_proved hg O i hi1 hir hdim z m hm hodd W k hW1 hWdet hk

/-- Lemma 4.3 (Strict `p`-adic growth and multiplicativity): Writing
`c(m) = [O_i^2 : R_m] / m^i` for a primitive element `z` mod `O_i` (`1 ∈ O_i`, rank `i`),
for every odd prime `p` the `p`-adic valuation `v_p(c(p^e))` is strictly increasing from `0`,
`c(m n) = c(m) c(n)` for coprime odd `m, n ≥ 1`, and `c(m) = c(n)` implies `m = n`. -/
theorem lemma_4_3_valuation_growth {g : ℕ} (O : RosatiEndOrder g)
    (i : ℕ) (hi1 : 1 ≤ i) (hir : i < O.r)
    (hdim : Module.finrank ℚ (shortSubspace O i) = i)
    (h1 : (1 : O.E) ∈ shortLattice O i)
    (z : O.E) (hz : IsPrimitiveMod O i z) :
    let c : ℕ → ℚ := fun m => ((congSubgroupRm O i z m).index : ℚ) / ((m : ℚ) ^ i)
    (∀ (p : ℕ), p.Prime → p ≠ 2 →
      padicValRat p (c 1) = 0 ∧
      ∀ e : ℕ, padicValRat p (c (p ^ e)) < padicValRat p (c (p ^ (e + 1)))) ∧
    (∀ m n : ℕ, 0 < m → 0 < n → Odd m → Odd n → Nat.Coprime m n →
      c (m * n) = c m * c n) ∧
    (∀ m n : ℕ, 0 < m → 0 < n → Odd m → Odd n → c m = c n → m = n) :=
  lemma_4_3_valuation_growth_proved O i hi1 hir hdim h1 z hz

/-! ## Theorem 1.3 — Unconditional two-sided cube comparison -/

/-- Theorem 1.3: For any principally polarized abelian variety `A` of dimension `g ≥ 1` over
`F ⊆ ℂ` with Rosati endomorphism order `O`, rank `r`, `b = 3 r`, discriminant `δ`, and
`C_0 = 2^{b^2} δ^{3/2}`:
`δ ≤ (2 g)^r (4 U^2 - 1)^{r (r - 1)}` and `U ≤ π_F(A^3) ≤ (1 + 2 C_0^2)^{r b (b + 1) / 2}`. -/
theorem theorem_1_3_cube_bounds {g : ℕ} (hg : 0 < g) (O : RosatiEndOrder g) :
    Finite (PolClass O) ∧
    discriminant O ≤
      (2 * g) ^ O.r * (4 * (productGenusCount O) ^ 2 - 1) ^ (O.r * (O.r - 1)) ∧
    productGenusCount O ≤ polCount O ∧
    (polCount O : ℝ) ≤
      (1 + 2 * (C0 O) ^ 2) ^ (O.r * (3 * O.r) * (3 * O.r + 1) / 2) := by
  have hup := theorem_1_3_upper_proved hg O
  have hlow := theorem_1_3_lower_proved hg O hup.1
    (fun i hi1 hir hdim z m hm hodd W k hW1 hWdet hk =>
      lemma_4_2_cm_formula_proved hg O i hi1 hir hdim z m hm hodd W k hW1 hWdet hk)
    (fun i hi1 hir hdim h1 z hz =>
      (lemma_4_3_valuation_growth_proved O i hi1 hir hdim h1 z hz).2.2)
  exact ⟨hup.1, hlow, hup.2.1, hup.2.2⟩

/-! ## Section 5 — Counting polarizations over a common field -/

/-- Lemma 5.1 (Uniformity over individual fields): Assuming Conjecture 1.1 and the cited
Abramovich–Voloch / Abramovich / Bresciani uniformity theorem, for every geometrically integral
quasi-projective variety `Y/k` whose positive-dimensional geometric subvarieties are all of
general type and every `e ≥ 1`, `# Y(L)` is uniformly bounded across all extensions `[L : k] = e`. -/
theorem lemma_5_1_uniform_fields (ctx : ArithmeticGeomContext)
    (hWBL : WeakBombieriLang ctx)
    (hAV : CitedUniformityInput ctx)
    (k : ctx.NumField) (Y : ctx.Variety k)
    (hY : ctx.IsGeomIntegralQuasiProj Y)
    (hMord : ctx.EveryPosDimGeomSubvarietyGeneralType Y)
    (e : ℕ) (he : 0 < e) :
    ∃ C : ℕ, ∀ (L : ctx.NumField) (h : ctx.Subfield k L),
      ctx.relDeg h = e → Finite (ctx.Points Y L h) ∧ Nat.card (ctx.Points Y L h) ≤ C :=
  lemma_5_1_uniform_fields_proved ctx hWBL hAV k Y hY hMord e he

/-- Corollary 5.2 (Uniform bound on Siegel moduli spaces): Assuming Conjecture 1.1,
`CitedUniformityInput`, and Brunebarbe's hyperbolicity theorem, for `h ≥ 1`, `N > 12 h` divisible
by `3`, and `d_0 ≥ 1`, `# A_h(N)(L)` is uniformly bounded across all `L ⊇ ℚ(ζ_N)` with
`[L : ℚ] ≤ d_0`. -/
theorem cor_5_2_uniform_siegel (ctx : ArithmeticGeomContext)
    (hWBL : WeakBombieriLang ctx)
    (hAV : CitedUniformityInput ctx)
    (hBru : CitedBrunebarbe ctx)
    (h N d₀ : ℕ) (hh : 0 < h) (hN : 12 * h < N) (h3 : 3 ∣ N) (hd₀ : 0 < d₀) :
    ∃ C : ℕ, ∀ (L : ctx.NumField) (hsub : ctx.Subfield (ctx.cyclotomic N) L),
      ctx.deg L ≤ d₀ →
      Finite (ctx.Points (ctx.siegelModuli h N) L hsub) ∧
      Nat.card (ctx.Points (ctx.siegelModuli h N) L hsub) ≤ C :=
  cor_5_2_uniform_siegel_proved ctx hWBL hAV hBru h N d₀ hh hN h3 hd₀

/-- Lemma 5.3 (Pure `GL_m(ℤ)` mod-3 rigidity core): Every finite-order integer matrix
`M ∈ GL_m(ℤ)` satisfying `M ≡ I (mod 3)` equals `I`. -/
theorem lemma_5_3_gl_int_mod3_rigidity {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)
    (hfin : ∃ k : ℕ, 0 < k ∧ M ^ k = 1)
    (hmod : ∀ i j : Fin m, (3 : ℤ) ∣ (M - 1) i j) :
    M = 1 :=
  lemma_5_3_gl_int_mod3_rigidity_proved M hfin hmod

/-- Lemma 5.3 (1)–(3): Consequences of mod-3 rigidity for a principally polarized `a`-fold `P/K`
and `L = K(P[N])` where `N = 3^t ≥ 3` (taking `t = 1` gives part (3) for trivial action on `P^3[3]`). -/
theorem lemma_5_3_mod3_rigidity_av (ctx : ArithmeticGeomContext)
    {a : ℕ} (ha : 0 < a) {K : ctx.NumField} (P : ctx.PPAV a K)
    {t : ℕ} (ht : 1 ≤ t) :
    let N := 3 ^ t
    ctx.allGeomEndDefinedOverTorsion P N ∧
    (ctx.Subfield (ctx.cyclotomic N) (ctx.torsionField P N) ∧
      ctx.deg (ctx.torsionField P N) ≤
        ctx.deg K * Nat.card (Matrix.GeneralLinearGroup (Fin (2 * a)) (ZMod N))) ∧
    (∀ (H : PrincipalPolarization (ctx.rosatiOrder P (ctx.algClosure K)))
      (g : (Matrix (Fin 3) (Fin 3) (ctx.rosatiOrder P (ctx.algClosure K)).E)ˣ),
      matStar (ctx.rosatiOrder P (ctx.algClosure K)) g.val * H.mat * g.val = H.mat →
      (∀ x : ctx.TorsionCube P N, ctx.actTorsion P N g.val x = x) →
      g.val = 1) :=
  lemma_5_3_mod3_rigidity_av_proved ctx (fun M hfin hmod => lemma_5_3_gl_int_mod3_rigidity M hfin hmod) ha P ht

/-- Proposition 5.4 (Uniform discriminant bound for principally polarized varieties):
Assuming Conjecture 1.1 and the cited moduli hypotheses, for every `a ≥ 1` and `d ≥ 1` there
exists `B(a, d)` such that `δ(P/F) ≤ B(a, d)` for every principally polarized `a`-fold `P/K`
with `[K : ℚ] ≤ d` and every intermediate field `K ⊆ F ⊆ K̄`. -/
theorem prop_5_4_ppav_uniform (ctx : ArithmeticGeomContext)
    (hWBL : WeakBombieriLang ctx)
    (hAV : CitedUniformityInput ctx)
    (hBru : CitedBrunebarbe ctx)
    (a d : ℕ) (ha : 0 < a) (hd : 0 < d) :
    ∃ B : ℕ, ∀ (K : ctx.NumField) (P : ctx.PPAV a K) (F : ctx.IntermField K),
      ctx.deg K ≤ d → discriminant (ctx.rosatiOrder P F) ≤ B :=
  prop_5_4_ppav_uniform_proved ctx hWBL hAV hBru
    (fun M hfin hmod => lemma_5_3_gl_int_mod3_rigidity M hfin hmod)
    (fun ha' O => (theorem_1_3_cube_bounds ha' O).2.1)
    a d ha hd

/-! ## Section 6 — Removal of the polarization and ring finiteness -/

/-- Pure-algebra orthogonal trace splitting (Section 6): if `e ∈ R` is an idempotent in a
finite-rank free `ℤ`-ring `R` with cyclic nondegenerate trace pairing `⟨x, y⟩ = tr(x y)`, and
`ι : A →ₙ+* R` is a non-unital ring embedding identifying `A` with the corner `e R e` and
preserving trace, then `δ(A) ∣ δ(R)` and `δ(A) ≤ δ(R)`. -/
theorem orthogonal_trace_splitting_dvd (A R : IntegralTraceOrder)
    (e : R.E) (he : e * e = e)
    (ι : A.E →ₙ+* R.E) (hι_inj : Function.Injective ι)
    (hι_range : ∀ x : R.E, (∃ u : A.E, ι u = x) ↔ e * x * e = x)
    (hι_tr : ∀ u v : A.E, R.trInt (ι u * ι v) = A.trInt (u * v)) :
    A.discriminant ∣ R.discriminant ∧ A.discriminant ≤ R.discriminant :=
  orthogonal_trace_splitting_dvd_proved A R e he ι hι_inj hι_range hι_tr

/-- Theorem 1.2 (Weak Bombieri–Lang implies Coleman's endomorphism conjecture in every dimension):
Assuming Conjecture 1.1 and the cited theorems `[AV96, Abr97, Bre22, Bru20, Zar23, OSZ21]`,
for every `g ≥ 1` and `d ≥ 1`, only finitely many ring isomorphism classes occur among
`End_{K̄}(A)` and likewise among `End_K(A)` for `g`-dimensional abelian varieties `A/K` with
`[K : ℚ] ≤ d`. -/
theorem theorem_1_2_coleman (ctx : ArithmeticGeomContext)
    (hWBL : WeakBombieriLang ctx)
    (hAV : CitedUniformityInput ctx)
    (hBru : CitedBrunebarbe ctx)
    (hZar : CitedZarhinTrick ctx)
    (hOSZ : CitedOSZRingFiniteness ctx)
    (g d : ℕ) (hg : 0 < g) (hd : 0 < d) :
    (∃ (n : ℕ) (reps : Fin n → IntegralTraceOrder),
      ∀ (K : ctx.NumField) (A : ctx.AbVar g K), ctx.deg K ≤ d →
        ∃ j : Fin n, RingIsoClassEquiv (ctx.endOrder A (ctx.algClosure K)) (reps j)) ∧
    (∃ (n : ℕ) (reps : Fin n → IntegralTraceOrder),
      ∀ (K : ctx.NumField) (A : ctx.AbVar g K), ctx.deg K ≤ d →
        ∃ j : Fin n, RingIsoClassEquiv (ctx.endOrder A (ctx.groundField K)) (reps j)) :=
  theorem_1_2_coleman_proved ctx
    (fun a d' ha hd' => prop_5_4_ppav_uniform ctx hWBL hAV hBru a d' ha hd')
    hZar hOSZ g d hg hd

end ColemanCube
