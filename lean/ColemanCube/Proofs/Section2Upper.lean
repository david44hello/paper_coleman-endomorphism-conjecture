/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ColemanCube.Defs.RosatiOrder
public import ColemanCube.Proofs.Section2HKZ
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

/-!
# Section 2 — Column Gram Matrices and Upper Bound of Theorem 1.3

Proves:
- `nonempty_rosatiEndOrder_proved`: non-vacuity witness `E = ℤ` for all `g ≥ 1`.
- `lemma_2_1_det_beta_proved`: `det(β_H) = δ^3`.
- `lemma_2_2_short_basis_proved`: HKZ short `ℤ`-basis of `(E^3, β_H)` with `l_i ≤ C_0`.
- `lemma_2_3_gram_determines_proved`: upper-triangular `E`-valued Gram matrix determines `PolEquiv`.
- `theorem_1_3_upper_proved`: `Finite (PolClass O)`, `U ≤ π_F(A^3) ≤ (1 + 2 C_0^2)^{r b (b+1)/2}`
  via Frobenius Cauchy–Schwarz and exact modular packing modulo `1 + 2 C_0^2`.
-/

open scoped Matrix

namespace ColemanCube

/-! ## Non-vacuity witness -/

/-- Generic principally polarized abelian `g`-fold order `E = ℤ` (`g ≥ 1`). -/
theorem nonempty_rosatiEndOrder_proved (g : ℕ) (hg : 0 < g) : Nonempty (RosatiEndOrder g) := by
  refine ⟨{
    E := ℤ
    r := 1
    hr_pos := one_pos
    basis := Module.Basis.singleton (Fin 1) ℤ
    star := id
    star_add := fun _ _ => rfl
    star_mul := fun x y => mul_comm x y
    star_star := fun _ => rfl
    ρ := (Matrix.scalar (Fin (2 * g))).comp (Int.castRingHom ℝ)
    ρ_injective := by
      intro x y hxy
      have h0 : 0 < 2 * g := by omega
      let idx : Fin (2 * g) := ⟨0, h0⟩
      have h := congr_fun (congr_fun hxy idx) idx
      simp only [RingHom.coe_comp, Function.comp_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply_eq, Int.coe_castRingHom] at h
      exact Int.cast_injective h
    ρ_star := fun x => by
      simp only [id_eq, RingHom.coe_comp, Function.comp_apply, Matrix.scalar_apply,
        Matrix.diagonal_transpose]
    trInt := fun x => (2 * g : ℤ) * x
    trInt_eq := fun x => by
      simp only [RingHom.coe_comp, Function.comp_apply, Matrix.scalar_apply, Matrix.trace_diagonal,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Int.coe_castRingHom]
      push_cast
      ring
  }⟩

/-! ## Basic Rosati trace and Frobenius norm properties -/

section BasicRosati

variable {g : ℕ} (O : RosatiEndOrder g)

lemma trInt_add (x y : O.E) : O.trInt (x + y) = O.trInt x + O.trInt y := by
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_add, O.trInt_eq, O.trInt_eq, O.trInt_eq, map_add, Matrix.trace_add]

lemma trInt_zero : O.trInt 0 = 0 := by
  apply Int.cast_injective (α := ℝ)
  rw [O.trInt_eq, map_zero, Matrix.trace_zero, Int.cast_zero]

lemma trInt_zsmul (n : ℤ) (x : O.E) : O.trInt (n • x) = n * O.trInt x := by
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_mul, O.trInt_eq, O.trInt_eq, map_zsmul, Matrix.trace_smul, zsmul_eq_mul]

lemma trInt_sum {ι : Type*} (s : Finset ι) (f : ι → O.E) :
    O.trInt (∑ i ∈ s, f i) = ∑ i ∈ s, O.trInt (f i) := by
  let hom : O.E →+ ℤ := ⟨⟨O.trInt, trInt_zero O⟩, trInt_add O⟩
  exact map_sum hom f s

lemma trInt_mul_comm (x y : O.E) : O.trInt (x * y) = O.trInt (y * x) := by
  apply Int.cast_injective (α := ℝ)
  rw [O.trInt_eq, O.trInt_eq, map_mul, map_mul, Matrix.trace_mul_comm]

lemma rosatiNormSq_eq_sum_sq (x : O.E) :
    (rosatiNormSq O x : ℝ) = ∑ a : Fin (2 * g), ∑ b : Fin (2 * g), (O.ρ x b a) ^ 2 := by
  rw [rosatiNormSq, O.trInt_eq, map_mul, O.ρ_star]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]

lemma rosatiNormSq_nonneg (x : O.E) : 0 ≤ rosatiNormSq O x := by
  have h : (0 : ℝ) ≤ (rosatiNormSq O x : ℝ) := by
    rw [rosatiNormSq_eq_sum_sq]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact_mod_cast h

lemma rosatiNormSq_eq_zero_iff (x : O.E) : rosatiNormSq O x = 0 ↔ x = 0 := by
  constructor
  · intro h0
    have hR : ∑ a : Fin (2 * g), ∑ b : Fin (2 * g), (O.ρ x b a) ^ 2 = 0 := by
      rw [← rosatiNormSq_eq_sum_sq, h0, Int.cast_zero]
    apply O.ρ_injective
    rw [map_zero]
    ext b a
    have ha : ∑ b' : Fin (2 * g), (O.ρ x b' a) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp
        hR a (Finset.mem_univ a)
    have hb : (O.ρ x b a) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp ha b (Finset.mem_univ b)
    exact sq_eq_zero_iff.mp hb
  · intro hx; subst hx; simp [rosatiNormSq, O.star_zero, trInt_zero]

lemma one_le_rosatiNormSq_of_ne_zero {x : O.E} (hx : x ≠ 0) : 1 ≤ rosatiNormSq O x := by
  have hnn := rosatiNormSq_nonneg O x
  have hne : rosatiNormSq O x ≠ 0 := fun h => hx ((rosatiNormSq_eq_zero_iff O x).mp h)
  omega

/-- Triangle inequality for the Euclidean Rosati norm `‖x + y‖ ≤ ‖x‖ + ‖y‖`. -/
lemma rosatiNorm_add_le (x y : O.E) :
    rosatiNorm O (x + y) ≤ rosatiNorm O x + rosatiNorm O y := by
  have hnn_x : 0 ≤ (rosatiNormSq O x : ℝ) := by exact_mod_cast rosatiNormSq_nonneg O x
  have hnn_y : 0 ≤ (rosatiNormSq O y : ℝ) := by exact_mod_cast rosatiNormSq_nonneg O y
  have hcs :
      (∑ p : Fin (2 * g) × Fin (2 * g), O.ρ x p.2 p.1 * O.ρ y p.2 p.1) ^ 2 ≤
        (rosatiNormSq O x : ℝ) * (rosatiNormSq O y : ℝ) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun p : Fin (2 * g) × Fin (2 * g) => O.ρ x p.2 p.1)
      (fun p : Fin (2 * g) × Fin (2 * g) => O.ρ y p.2 p.1)
    have hx_sum : ∑ p : Fin (2 * g) × Fin (2 * g), (O.ρ x p.2 p.1) ^ 2 = (rosatiNormSq O x : ℝ) := by
      rw [Fintype.sum_prod_type, rosatiNormSq_eq_sum_sq]
    have hy_sum : ∑ p : Fin (2 * g) × Fin (2 * g), (O.ρ y p.2 p.1) ^ 2 = (rosatiNormSq O y : ℝ) := by
      rw [Fintype.sum_prod_type, rosatiNormSq_eq_sum_sq]
    rw [hx_sum, hy_sum] at h1
    exact h1
  have hdot :
      ∑ p : Fin (2 * g) × Fin (2 * g), O.ρ x p.2 p.1 * O.ρ y p.2 p.1 ≤
        rosatiNorm O x * rosatiNorm O y := by
    have hsq : (∑ p : Fin (2 * g) × Fin (2 * g), O.ρ x p.2 p.1 * O.ρ y p.2 p.1) ^ 2 ≤
        (rosatiNorm O x * rosatiNorm O y) ^ 2 := by
      rw [mul_pow, rosatiNorm, rosatiNorm, Real.sq_sqrt hnn_x, Real.sq_sqrt hnn_y]
      exact hcs
    have hprod_nn : 0 ≤ rosatiNorm O x * rosatiNorm O y :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [sq_abs (∑ p : Fin (2 * g) × Fin (2 * g), O.ρ x p.2 p.1 * O.ρ y p.2 p.1),
      le_abs_self (∑ p : Fin (2 * g) × Fin (2 * g), O.ρ x p.2 p.1 * O.ρ y p.2 p.1)]
  have hexp : (rosatiNormSq O (x + y) : ℝ) ≤ (rosatiNorm O x + rosatiNorm O y) ^ 2 := by
    rw [rosatiNormSq_eq_sum_sq]
    have hsum : ∑ a : Fin (2 * g), ∑ b : Fin (2 * g), (O.ρ (x + y) b a) ^ 2 =
        (rosatiNormSq O x : ℝ) + (rosatiNormSq O y : ℝ) +
          2 * ∑ p : Fin (2 * g) × Fin (2 * g), O.ρ x p.2 p.1 * O.ρ y p.2 p.1 := by
      rw [rosatiNormSq_eq_sum_sq, rosatiNormSq_eq_sum_sq, Fintype.sum_prod_type, Finset.mul_sum]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [map_add, Matrix.add_apply]; ring
    rw [hsum, add_sq]
    have hrx : (rosatiNorm O x) ^ 2 = (rosatiNormSq O x : ℝ) := Real.sq_sqrt hnn_x
    have hry : (rosatiNorm O y) ^ 2 = (rosatiNormSq O y : ℝ) := Real.sq_sqrt hnn_y
    linarith
  rw [rosatiNorm]
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hexp⟩

lemma rosatiNorm_sub_le (x y : O.E) :
    rosatiNorm O (x - y) ≤ rosatiNorm O x + rosatiNorm O y := by
  have hneg : rosatiNorm O (-y) = rosatiNorm O y := by
    simp [rosatiNorm, rosatiNormSq, O.star_neg]
  rw [sub_eq_add_neg, ← hneg]
  exact rosatiNorm_add_le O x (-y)

lemma rosatiNorm_zsmul (n : ℤ) (x : O.E) :
    rosatiNorm O (n • x) = |(n : ℝ)| * rosatiNorm O x := by
  have hsq : rosatiNormSq O (n • x) = n ^ 2 * rosatiNormSq O x := by
    unfold rosatiNormSq
    have hs : O.star (n • x) = n • O.star x := map_zsmul O.starLinearMap n x
    rw [hs, smul_mul_assoc, mul_smul_comm, smul_smul, trInt_zsmul, sq]
  rw [rosatiNorm, hsq, Int.cast_mul, Int.cast_pow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rfl

/-- Lift a column vector `x ∈ E^3` to a real matrix `Mat_{(3 × 2g) × 2g}(ℝ)`. -/
def colMat (x : Fin 3 → O.E) : Matrix (Fin 3 × Fin (2 * g)) (Fin (2 * g)) ℝ :=
  Matrix.of fun p b => O.ρ (x p.1) p.2 b

lemma colMat_injective : Function.Injective (colMat O) := by
  intro x y hxy
  ext k
  apply O.ρ_injective
  ext a b
  exact congr_fun (congr_fun hxy (k, a)) b

lemma ρ_colPairing (H : Matrix (Fin 3) (Fin 3) O.E) (x y : Fin 3 → O.E) :
    O.ρ (colPairing O H x y) = (colMat O x)ᵀ * rho3 O H * colMat O y := by
  ext a b
  simp only [colPairing, map_sum, map_mul, O.ρ_star, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.transpose_apply, colMat, rho3, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

lemma betaH_eq_sum_quadForm (H : PrincipalPolarization O) (x : Fin 3 → O.E) :
    (betaH O H x x : ℝ) =
      ∑ a : Fin (2 * g), dotProduct (fun p => colMat O x p a)
        ((rho3 O H.mat).mulVec (fun p => colMat O x p a)) := by
  rw [betaH, O.trInt_eq, ρ_colPairing]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

lemma betaH_pos_of_ne_zero (H : PrincipalPolarization O) {x : Fin 3 → O.E} (hx : x ≠ 0) :
    0 < betaH O H x x := by
  have hposR : (0 : ℝ) < (betaH O H x x : ℝ) := by
    rw [betaH_eq_sum_quadForm]
    have hex : ∃ a : Fin (2 * g), (fun p => colMat O x p a) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx
      apply colMat_injective O
      ext p a
      have ha := congr_fun (hall a) p
      simpa [colMat] using ha
    rcases hex with ⟨a₀, ha₀⟩
    have hnonneg : ∀ a : Fin (2 * g),
        0 ≤ dotProduct (fun p => colMat O x p a)
          ((rho3 O H.mat).mulVec (fun p => colMat O x p a)) := by
      intro a
      simpa [star_trivial] using H.posDef.posSemidef.dotProduct_mulVec_nonneg (fun p => colMat O x p a)
    have hpos0 : 0 < dotProduct (fun p => colMat O x p a₀)
        ((rho3 O H.mat).mulVec (fun p => colMat O x p a₀)) := by
      simpa [star_trivial] using H.posDef.dotProduct_mulVec_pos ha₀
    exact lt_of_lt_of_le hpos0 (Finset.single_le_sum (fun a _ => hnonneg a) (Finset.mem_univ a₀))
  exact_mod_cast hposR

lemma one_le_betaH_of_ne_zero (H : PrincipalPolarization O) {x : Fin 3 → O.E} (hx : x ≠ 0) :
    1 ≤ betaH O H x x := by
  have := betaH_pos_of_ne_zero O H hx
  omega

/-- Frobenius submultiplicativity via the real spectral square root of `rho3 O H.mat`:
`‖x* H y‖_F^2 ≤ β_H(x, x) * β_H(y, y)`. -/
lemma rosatiNormSq_colPairing_le (H : PrincipalPolarization O) (x y : Fin 3 → O.E) :
    (rosatiNormSq O (colPairing O H.mat x y) : ℝ) ≤
      (betaH O H x x : ℝ) * (betaH O H y y : ℝ) := by
  let A := rho3 O H.mat
  have hA : A.PosDef := H.posDef
  have hHerm : A.IsHermitian := hA.1
  let U : Matrix (Fin 3 × Fin (2 * g)) (Fin 3 × Fin (2 * g)) ℝ :=
    (hHerm.eigenvectorUnitary : Matrix _ _ ℝ)
  let ev : Fin 3 × Fin (2 * g) → ℝ := hHerm.eigenvalues
  have hev_pos : ∀ k, 0 < ev k := fun k => hA.eigenvalues_pos k
  let Dsqrt : Matrix (Fin 3 × Fin (2 * g)) (Fin 3 × Fin (2 * g)) ℝ :=
    Matrix.diagonal (fun k => Real.sqrt (ev k))
  let R : Matrix (Fin 3 × Fin (2 * g)) (Fin 3 × Fin (2 * g)) ℝ := Dsqrt * Uᵀ
  have hRtR : Rᵀ * R = rho3 O H.mat := by
    have hspec := hHerm.spectral_theorem
    have hD2 : Dsqrtᵀ * Dsqrt = Matrix.diagonal ev := by
      rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      congr 1; ext k
      exact Real.mul_self_sqrt (le_of_lt (hev_pos k))
    calc
      Rᵀ * R = (U * Dsqrtᵀ) * (Dsqrt * Uᵀ) := by
        simp only [R, Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = U * (Dsqrtᵀ * Dsqrt) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal ev * Uᵀ := by rw [hD2]
      _ = rho3 O H.mat := by
        have h1 : A = U * Matrix.diagonal ev * Uᵀ := by
          simpa only [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
            Function.id_comp] using hspec
        exact h1.symm
  let P := R * colMat O x
  let Q := R * colMat O y
  have hPQ : O.ρ (colPairing O H.mat x y) = Pᵀ * Q := by
    rw [ρ_colPairing, ← hRtR]
    simp only [P, Q, Matrix.transpose_mul, Matrix.mul_assoc]
  have hbeta_P : (betaH O H x x : ℝ) = ∑ a : Fin (2 * g), ∑ k : Fin 3 × Fin (2 * g), (P k a) ^ 2 := by
    rw [betaH, O.trInt_eq, ρ_colPairing, ← hRtR]
    have h1 : (colMat O x)ᵀ * (Rᵀ * R) * colMat O x = Pᵀ * P := by
      simp only [P, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  have hbeta_Q : (betaH O H y y : ℝ) = ∑ b : Fin (2 * g), ∑ k : Fin 3 × Fin (2 * g), (Q k b) ^ 2 := by
    rw [betaH, O.trInt_eq, ρ_colPairing, ← hRtR]
    have h1 : (colMat O y)ᵀ * (Rᵀ * R) * colMat O y = Qᵀ * Q := by
      simp only [Q, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [rosatiNormSq_eq_sum_sq, hPQ, hbeta_P, hbeta_Q]
  have hswap : (∑ b : Fin (2 * g), ∑ k : Fin 3 × Fin (2 * g), (P k b) ^ 2) *
      (∑ a : Fin (2 * g), ∑ k : Fin 3 × Fin (2 * g), (Q k a) ^ 2) =
      ∑ a : Fin (2 * g), ∑ b : Fin (2 * g),
        (∑ k : Fin 3 × Fin (2 * g), (P k b) ^ 2) * (∑ k : Fin 3 × Fin (2 * g), (Q k a) ^ 2) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hswap]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  simpa only [Matrix.mul_apply, Matrix.transpose_apply] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => P k b) (fun k => Q k a)

/-- `rosatiGram O` has nonzero determinant (positive definite on `ℤ^r`, hence nondegenerate over `ℚ`
and `ℝ`). -/
lemma rosatiGram_det_ne_zero : (rosatiGram O).det ≠ 0 := by
  intro hdet0
  let AQ : Matrix (Fin O.r) (Fin O.r) ℚ := (rosatiGram O).map (Int.cast : ℤ → ℚ)
  have hdetQ : AQ.det = 0 := by
    have h := (Int.castRingHom ℚ).map_det (rosatiGram O)
    simpa [AQ, hdet0] using h.symm
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdetQ with ⟨q, hq_ne, hAq⟩
  let D : ℕ := ∏ i : Fin O.r, (q i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (q i).pos
  let w : Fin O.r → ℤ := fun i => (q i).num * ((D / (q i).den : ℕ) : ℤ)
  have hw_cast : ∀ i : Fin O.r, (w i : ℚ) = (D : ℚ) * q i := by
    intro i
    have hdvd : (q i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hden_ne : ((q i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (q i).pos)
    have hmul : ((D / (q i).den : ℕ) : ℚ) * ((q i).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hq_eq : ((q i).num : ℚ) / ((q i).den : ℚ) = q i := Rat.num_div_den (q i)
    calc
      (w i : ℚ) = ((q i).num : ℚ) * ((D / (q i).den : ℕ) : ℚ) := by
            simp only [w, Int.cast_mul, Int.cast_natCast]
      _ = ((q i).num : ℚ) * ((D / (q i).den : ℕ) : ℚ) * ((q i).den : ℚ) / ((q i).den : ℚ) := by
            rw [mul_div_cancel_right₀ _ hden_ne]
      _ = (D : ℚ) * (((q i).num : ℚ) / ((q i).den : ℚ)) := by
            rw [← hmul]; ring
      _ = (D : ℚ) * q i := by rw [hq_eq]
  have hw_ne : w ≠ 0 := by
    intro h0
    apply hq_ne
    ext i
    have h1 : (D : ℚ) * q i = 0 := by
      rw [← hw_cast i, congr_fun h0 i]; simp
    exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr (ne_of_gt hD_pos))
  have hAw : (rosatiGram O).mulVec w = 0 := by
    ext i
    apply Int.cast_injective (α := ℚ)
    have h1 : (((rosatiGram O).mulVec w i : ℤ) : ℚ) = (D : ℚ) * (AQ.mulVec q i) := by
      simp only [Matrix.mulVec, dotProduct, AQ, Matrix.map_apply, Int.cast_sum, Int.cast_mul,
        hw_cast, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h1, congr_fun hAq i]
    simp
  -- Compute rosatiNormSq O (∑ w_i basis_i) = wᵀ (rosatiGram O) w = 0
  let x : O.E := ∑ i : Fin O.r, w i • O.basis i
  have hx_ne : x ≠ 0 := by
    intro hx0
    apply hw_ne
    ext i
    have h1 := congr_arg (fun e => O.basis.repr e i) hx0
    simp only [x, map_sum, map_zsmul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
      Pi.smul_apply, Module.Basis.repr_self, smul_eq_mul, map_zero, Finsupp.zero_apply] at h1
    rw [Finset.sum_eq_single i] at h1
    · simpa using h1
    · intro j _ hj; simp [Finsupp.single_eq_of_ne hj.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hnorm0 : rosatiNormSq O x = 0 := by
    have hstar : O.star x = ∑ i : Fin O.r, w i • O.star (O.basis i) := by
      change O.starLinearMap (∑ i : Fin O.r, w i • O.basis i) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => map_zsmul O.starLinearMap (w i) (O.basis i)
    unfold rosatiNormSq
    rw [hstar]
    change O.trInt ((∑ i : Fin O.r, w i • O.star (O.basis i)) * ∑ j : Fin O.r, w j • O.basis j) = 0
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, trInt_sum,
      trInt_zsmul]
    have hdot : ∑ j : Fin O.r, ∑ i : Fin O.r, w j * (w i * O.trInt (O.star (O.basis i) * O.basis j)) =
        dotProduct w ((rosatiGram O).mulVec w) := by
      rw [Finset.sum_comm]
      simp only [dotProduct, Matrix.mulVec, rosatiGram, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hdot, hAw, dotProduct_zero]
  exact hx_ne ((rosatiNormSq_eq_zero_iff O x).mp hnorm0)

/-- The `ℤ`-basis `O.basis` maps under `O.ρ` to an `ℝ`-linearly independent family in `Mat_{2g}(ℝ)`. -/
lemma basis_rho_real_linindep (c : Fin O.r → ℝ)
    (hc : ∑ i : Fin O.r, c i • O.ρ (O.basis i) = 0) : c = 0 := by
  let AR : Matrix (Fin O.r) (Fin O.r) ℝ := (rosatiGram O).map (Int.cast : ℤ → ℝ)
  have hdetR : AR.det ≠ 0 := by
    have h := (Int.castRingHom ℝ).map_det (rosatiGram O)
    have hne : ((rosatiGram O).det : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (rosatiGram_det_ne_zero O)
    simpa [AR] using h.symm ▸ hne
  have hAc : AR.mulVec c = 0 := by
    ext j
    have h1 := congr_arg (fun M => Matrix.trace (O.ρ (O.star (O.basis j)) * M)) hc
    simp only [Matrix.mul_zero, Matrix.trace_zero, Matrix.mul_sum, Matrix.mul_smul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul] at h1
    simp only [AR, Matrix.mulVec, dotProduct, Matrix.map_apply, rosatiGram, Matrix.of_apply,
      O.trInt_eq, map_mul, Pi.zero_apply]
    simpa only [mul_comm] using h1
  by_contra hc_ne
  exact hdetR (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hc_ne, hAc⟩)

/-- The real Gram matrix of `rosatiGram O` is positive definite. -/
lemma rosatiGram_real_posDef : ((rosatiGram O).map (Int.cast : ℤ → ℝ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ (fun c hc => ?_)
  · ext i j
    simp only [rosatiGram, Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.of_apply,
      star_trivial, O.trInt_eq, map_mul, O.ρ_star]
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  · let M : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ := ∑ i : Fin O.r, c i • O.ρ (O.basis i)
    have hM_ne : M ≠ 0 := fun h0 => hc (basis_rho_real_linindep O c h0)
    have hquad : dotProduct (star c) (((rosatiGram O).map (Int.cast : ℤ → ℝ)).mulVec c) =
        ∑ a : Fin (2 * g), ∑ b : Fin (2 * g), (M b a) ^ 2 := by
      have htr : Matrix.trace (Mᵀ * M) = ∑ a : Fin (2 * g), ∑ b : Fin (2 * g), (M b a) ^ 2 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
      rw [← htr]
      have hMmul : Mᵀ * M =
          ∑ i : Fin O.r, ∑ j : Fin O.r, (c i * c j) • ((O.ρ (O.basis i))ᵀ * O.ρ (O.basis j)) := by
        simp only [M, Matrix.transpose_sum, Matrix.transpose_smul, Finset.sum_mul, Finset.mul_sum,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [mul_comm (c j) (c i)]
      rw [hMmul]
      simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, star_trivial, dotProduct,
        Matrix.mulVec, rosatiGram, Matrix.map_apply, Matrix.of_apply, O.trInt_eq, map_mul, O.ρ_star]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hquad]
    have hex : ∃ a b : Fin (2 * g), M b a ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hM_ne
      ext b a
      exact hall a b
    rcases hex with ⟨a₀, b₀, hab⟩
    have h1 : (M b₀ a₀) ^ 2 ≤ ∑ b : Fin (2 * g), (M b a₀) ^ 2 :=
      Finset.single_le_sum (fun b _ => sq_nonneg (M b a₀)) (Finset.mem_univ b₀)
    have h2 : ∑ b : Fin (2 * g), (M b a₀) ^ 2 ≤ ∑ a : Fin (2 * g), ∑ b : Fin (2 * g), (M b a) ^ 2 :=
      Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg (M b a))
        (Finset.mem_univ a₀)
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hab) (le_trans h1 h2)

/-- The real Gram matrix of `β_H` in `cubeBasis O` is positive definite. -/
lemma betaHGram_real_posDef (H : PrincipalPolarization O) :
    ((betaHGram O H).map (Int.cast : ℤ → ℝ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ (fun v hv => ?_)
  · ext p q
    simp only [betaHGram, Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.of_apply,
      star_trivial]
    congr 1
    apply Int.cast_injective (α := ℝ)
    rw [betaH, betaH, O.trInt_eq, O.trInt_eq, ρ_colPairing, ρ_colPairing]
    have hsym : (rho3 O H.mat)ᵀ = rho3 O H.mat := by
      rw [← rho3_matStar, H.selfAdj]
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hsym, Matrix.mul_assoc]
  · let M : Matrix (Fin 3 × Fin (2 * g)) (Fin (2 * g)) ℝ :=
      ∑ p : Fin 3 × Fin O.r, v p • colMat O (cubeBasis O p)
    have hquad : dotProduct (star v) (((betaHGram O H).map (Int.cast : ℤ → ℝ)).mulVec v) =
        ∑ a : Fin (2 * g), dotProduct (fun q => M q a) ((rho3 O H.mat).mulVec (fun q => M q a)) := by
      have hentry : ∀ p q : Fin 3 × Fin O.r,
          (betaH O H (cubeBasis O p) (cubeBasis O q) : ℝ) =
            Matrix.trace ((colMat O (cubeBasis O p))ᵀ * rho3 O H.mat * colMat O (cubeBasis O q)) := by
        intro p q
        rw [betaH, O.trInt_eq, ρ_colPairing]
      have hM : Matrix.trace (Mᵀ * rho3 O H.mat * M) =
          dotProduct (star v) (((betaHGram O H).map (Int.cast : ℤ → ℝ)).mulVec v) := by
        have hMmul : Mᵀ * rho3 O H.mat * M =
            ∑ p : Fin 3 × Fin O.r, ∑ q : Fin 3 × Fin O.r,
              (v p * v q) • ((colMat O (cubeBasis O p))ᵀ * rho3 O H.mat * colMat O (cubeBasis O q)) := by
          simp only [M, Matrix.transpose_sum, Matrix.transpose_smul, Matrix.sum_mul, Matrix.mul_sum,
            Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          rw [mul_comm (v q) (v p)]
        rw [hMmul]
        simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, star_trivial, dotProduct,
          Matrix.mulVec, betaHGram, Matrix.map_apply, Matrix.of_apply, hentry]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        ring
      rw [← hM]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      ring
    rw [hquad]
    have hcube_coord : ∀ (k k' : Fin 3) (i : Fin O.r),
        cubeBasis O (k', i) k = if k = k' then O.basis i else 0 := by
      intro k k' i
      apply O.basis.repr.injective
      ext j
      have hrepr : O.basis.repr (cubeBasis O (k', i) k) j =
          (cubeBasis O).repr (cubeBasis O (k', i)) (k, j) := rfl
      rw [hrepr, Module.Basis.repr_self]
      split_ifs with hk
      · subst hk
        rw [Module.Basis.repr_self]
        by_cases hj : i = j <;> simp [hj]
      · simp [hk, map_zero]
    have hM_ne : M ≠ 0 := by
      intro hM0
      apply hv
      ext ⟨k, i⟩
      have hk0 : ∑ j : Fin O.r, v (k, j) • O.ρ (O.basis j) = 0 := by
        ext a b
        have h1 := congr_fun (congr_fun hM0 (k, a)) b
        simp only [M, Matrix.sum_apply, Matrix.smul_apply, colMat, Matrix.of_apply,
          Matrix.zero_apply, smul_eq_mul, Fintype.sum_prod_type] at h1
        rw [Finset.sum_eq_single k] at h1
        · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
          simpa only [hcube_coord, ↓reduceIte] using h1
        · intro k' _ hk'
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [hcube_coord k k' j, ite_eq_right_iff.mpr (fun h => (hk'.symm h).elim), map_zero, Matrix.zero_apply, mul_zero]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      exact congr_fun (basis_rho_real_linindep O (fun j => v (k, j)) hk0) i
    have hex : ∃ a : Fin (2 * g), (fun q => M q a) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hM_ne
      ext q a
      exact congr_fun (hall a) q
    rcases hex with ⟨a₀, ha₀⟩
    have hnn : ∀ a : Fin (2 * g),
        0 ≤ dotProduct (fun q => M q a) ((rho3 O H.mat).mulVec (fun q => M q a)) := fun a => by
      simpa [star_trivial] using H.posDef.posSemidef.dotProduct_mulVec_nonneg (fun q => M q a)
    have hpos0 : 0 < dotProduct (fun q => M q a₀) ((rho3 O H.mat).mulVec (fun q => M q a₀)) := by
      simpa [star_trivial] using H.posDef.dotProduct_mulVec_pos ha₀
    exact lt_of_lt_of_le hpos0 (Finset.single_le_sum (fun a _ => hnn a) (Finset.mem_univ a₀))

end BasicRosati

/-! ## Lemma 2.1 — Determinant of `(E^3, β_H)` -/

theorem lemma_2_1_det_beta_proved {g : ℕ} (O : RosatiEndOrder g) (H : PrincipalPolarization O) :
    (betaHGram O H).det = (discriminant O : ℤ) ^ 3 := by
  -- Step 1: det(rosatiGram O) = discriminant O (since rosatiGram is positive definite and differs
  -- from traceGram by the involution matrix S of O.star)
  have hrosati_det : (rosatiGram O).det = (discriminant O : ℤ) := by
    let S : Matrix (Fin O.r) (Fin O.r) ℤ :=
      O.basis.toMatrix (fun i => O.star (O.basis i))
    have hS2 : S * S = 1 := by
      ext i j
      simp only [S, Matrix.mul_apply, Module.Basis.toMatrix_apply, Matrix.one_apply]
      have hstar_apply : ∀ x : O.E,
          O.basis.repr (O.star x) i = ∑ k : Fin O.r, O.basis.repr (O.star (O.basis k)) i * O.basis.repr x k := by
        intro x
        have hx := (O.basis.sum_repr x).symm
        conv_lhs => rw [hx]
        change O.basis.repr (O.starLinearMap (∑ k, O.basis.repr x k • O.basis k)) i = _
        rw [map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_zsmul, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
        rfl
      have h := hstar_apply (O.star (O.basis j))
      rw [O.star_star, Module.Basis.repr_self] at h
      simpa [Finsupp.single_apply, eq_comm] using h.symm
    have hSdet_abs : S.det.natAbs = 1 := by
      have h1 : (S.det * S.det).natAbs = 1 := by
        rw [← Matrix.det_mul, hS2, Matrix.det_one]; rfl
      rw [Int.natAbs_mul] at h1
      exact Nat.eq_one_of_mul_eq_one_right h1
    have hros_eq : rosatiGram O = Sᵀ * traceGram O := by
      ext i j
      simp only [rosatiGram, traceGram, S, Matrix.of_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Module.Basis.toMatrix_apply]
      have hst := (O.basis.sum_repr (O.star (O.basis i))).symm
      conv_lhs => rw [hst]
      rw [Finset.sum_mul, trInt_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_mul_assoc, trInt_zsmul]
    have hdet_abs : (rosatiGram O).det.natAbs = discriminant O := by
      rw [hros_eq, Matrix.det_mul, Matrix.det_transpose, Int.natAbs_mul, hSdet_abs, one_mul]
      rfl
    have hdet_pos : 0 < (rosatiGram O).det := by
      have hR : (0 : ℝ) < ((rosatiGram O).map (Int.cast : ℤ → ℝ)).det :=
        (rosatiGram_real_posDef O).det_pos
      have hcast : ((rosatiGram O).map (Int.cast : ℤ → ℝ)).det = ((rosatiGram O).det : ℝ) :=
        ((Int.castRingHom ℝ).map_det (rosatiGram O)).symm
      rw [hcast] at hR
      exact_mod_cast hR
    rw [← hdet_abs, Int.natAbs_of_nonneg (le_of_lt hdet_pos)]
  -- Step 2: det(betaHGram O I) = det(rosatiGram O)^3
  have hI_eq : betaHGram O (productPolarization O) =
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 3) (Fin 3) ℤ) (rosatiGram O) := by
    have hcube_coord : ∀ (k k' : Fin 3) (i : Fin O.r),
        cubeBasis O (k', i) k = if k = k' then O.basis i else 0 := by
      intro k k' i
      apply O.basis.repr.injective
      ext j
      have hrepr : O.basis.repr (cubeBasis O (k', i) k) j =
          (cubeBasis O).repr (cubeBasis O (k', i)) (k, j) := rfl
      rw [hrepr, Module.Basis.repr_self]
      split_ifs with hk
      · subst hk; rw [Module.Basis.repr_self]; by_cases hj : i = j <;> simp [hj]
      · simp [hk, map_zero]
    ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
    simp only [betaHGram, betaH, colPairing, productPolarization, Matrix.of_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, rosatiGram]
    rw [Finset.sum_eq_single k₁]
    · rw [Finset.sum_eq_single k₁]
      · simp only [↓reduceIte, mul_one, hcube_coord k₁ k₁ i₁, hcube_coord k₁ k₂ i₂]
        by_cases h12 : k₁ = k₂
        · simp [h12]
        · simp [h12, trInt_zero]
      · intro j _ hj; simp [hj.symm]
      · intro h; exact (h (Finset.mem_univ k₁)).elim
    · intro j _ hj
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [hcube_coord j k₁ i₁, ite_eq_right_iff.mpr (fun h => (hj h).elim), O.star_zero, zero_mul, zero_mul]
    · intro h; exact (h (Finset.mem_univ k₁)).elim
  have hdetI : (betaHGram O (productPolarization O)).det = (discriminant O : ℤ) ^ 3 := by
    rw [hI_eq, Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul, Fintype.card_fin, hrosati_det]
  -- Step 3: Left multiplication by H is a unimodular ℤ-linear automorphism of E^3
  let leftMulH : (Fin 3 → O.E) →ₗ[ℤ] (Fin 3 → O.E) :=
    { toFun := fun y => H.mat.mulVec y
      map_add' := fun y₁ y₂ => Matrix.mulVec_add H.mat y₁ y₂
      map_smul' := fun c y => by
        ext k
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, mul_smul_comm, Finset.smul_sum,
          RingHom.id_apply] }
  let leftMulHinv : (Fin 3 → O.E) →ₗ[ℤ] (Fin 3 → O.E) :=
    { toFun := fun y => (H.isUnit.unit⁻¹).val.mulVec y
      map_add' := fun y₁ y₂ => Matrix.mulVec_add _ y₁ y₂
      map_smul' := fun c y => by
        ext k
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, mul_smul_comm, Finset.smul_sum,
          RingHom.id_apply] }
  let MH : Matrix (Fin 3 × Fin O.r) (Fin 3 × Fin O.r) ℤ :=
    LinearMap.toMatrix (cubeBasis O) (cubeBasis O) leftMulH
  let MHinv : Matrix (Fin 3 × Fin O.r) (Fin 3 × Fin O.r) ℤ :=
    LinearMap.toMatrix (cubeBasis O) (cubeBasis O) leftMulHinv
  have hMH_mul : MH * MHinv = 1 := by
    rw [← LinearMap.toMatrix_mul]
    have hcomp : leftMulH * leftMulHinv = LinearMap.id := by
      apply LinearMap.ext
      intro y
      ext k
      change (H.mat.mulVec ((H.isUnit.unit⁻¹).val.mulVec y)) k = y k
      rw [Matrix.mulVec_mulVec]
      have h1 : H.mat * (H.isUnit.unit⁻¹).val = 1 := H.isUnit.unit.mul_inv
      rw [h1, Matrix.one_mulVec]
    rw [hcomp, LinearMap.toMatrix_id]
  have hMH_det_abs : MH.det.natAbs = 1 := by
    have h1 : (MH.det * MHinv.det).natAbs = 1 := by
      rw [← Matrix.det_mul, hMH_mul, Matrix.det_one]; rfl
    rw [Int.natAbs_mul] at h1
    exact Nat.eq_one_of_mul_eq_one_right h1
  have hGram_factor : betaHGram O H = betaHGram O (productPolarization O) * MH := by
    ext p q
    simp only [betaHGram, Matrix.of_apply, Matrix.mul_apply]
    have hHy : H.mat.mulVec (cubeBasis O q) = ∑ r : Fin 3 × Fin O.r, MH r q • cubeBasis O r := by
      have h1 := ((cubeBasis O).sum_repr (leftMulH (cubeBasis O q))).symm
      simpa only [MH, LinearMap.toMatrix_apply, leftMulH, LinearMap.coe_mk, AddHom.coe_mk] using h1
    have hcol : colPairing O H.mat (cubeBasis O p) (cubeBasis O q) =
        colPairing O 1 (cubeBasis O p) (H.mat.mulVec (cubeBasis O q)) := by
      unfold colPairing
      refine Finset.sum_congr rfl fun i _ => ?_
      symm
      rw [Finset.sum_eq_single i]
      · simp only [Matrix.one_apply_eq, mul_one, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [mul_assoc]
      · intro j _ hj; simp [Matrix.one_apply_ne (Ne.symm hj)]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [betaH, hcol, hHy]
    have hcol_sum : colPairing O 1 (cubeBasis O p) (∑ r : Fin 3 × Fin O.r, MH r q • cubeBasis O r) =
        ∑ r : Fin 3 × Fin O.r, MH r q • colPairing O 1 (cubeBasis O p) (cubeBasis O r) := by
      unfold colPairing
      have hinner : ∀ i j : Fin 3,
          O.star (cubeBasis O p i) * (1 : Matrix (Fin 3) (Fin 3) O.E) i j *
            (∑ r : Fin 3 × Fin O.r, MH r q • cubeBasis O r) j =
          ∑ r : Fin 3 × Fin O.r,
            MH r q • (O.star (cubeBasis O p i) * (1 : Matrix (Fin 3) (Fin 3) O.E) i j * cubeBasis O r j) := by
        intro i j
        simp only [Finset.sum_apply, Pi.smul_apply, Finset.mul_sum, mul_smul_comm]
      simp_rw [hinner]
      have hswap1 : ∀ i : Fin 3,
          ∑ j : Fin 3, ∑ r : Fin 3 × Fin O.r,
            MH r q • (O.star (cubeBasis O p i) * (1 : Matrix (Fin 3) (Fin 3) O.E) i j * cubeBasis O r j) =
          ∑ r : Fin 3 × Fin O.r, ∑ j : Fin 3,
            MH r q • (O.star (cubeBasis O p i) * (1 : Matrix (Fin 3) (Fin 3) O.E) i j * cubeBasis O r j) :=
        fun _ => Finset.sum_comm
      simp_rw [hswap1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.smul_sum]
    rw [hcol_sum, trInt_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [trInt_zsmul, mul_comm]
    rfl
  have hdetH_pos : 0 < (betaHGram O H).det := by
    have hR : (0 : ℝ) < ((betaHGram O H).map (Int.cast : ℤ → ℝ)).det :=
      (betaHGram_real_posDef O H).det_pos
    have hcast : ((betaHGram O H).map (Int.cast : ℤ → ℝ)).det = ((betaHGram O H).det : ℝ) :=
      ((Int.castRingHom ℝ).map_det (betaHGram O H)).symm
    rw [hcast] at hR
    exact_mod_cast hR
  have hdet_abs : (betaHGram O H).det.natAbs = (discriminant O) ^ 3 := by
    rw [hGram_factor, Matrix.det_mul, Int.natAbs_mul, hMH_det_abs, mul_one, hdetI,
      Int.natAbs_pow, Int.natAbs_natCast]
  have h1 : (betaHGram O H).det = ((betaHGram O H).det.natAbs : ℤ) :=
    (Int.natAbs_of_nonneg (le_of_lt hdetH_pos)).symm
  rw [h1, hdet_abs]
  push_cast
  rfl

/-! ## Lemma 2.2 — HKZ short `ℤ`-basis of `(E^3, β_H)` -/

theorem lemma_2_2_short_basis_proved {g : ℕ} (O : RosatiEndOrder g) (H : PrincipalPolarization O) :
    ∃ B : Module.Basis (Fin (3 * O.r)) ℤ (Fin 3 → O.E),
      ∀ i : Fin (3 * O.r), Real.sqrt (betaH O H (B i) (B i) : ℝ) ≤ C0 O := by
  let eIdx : Fin 3 × Fin O.r ≃ Fin (3 * O.r) := finProdFinEquiv
  let baseB : Module.Basis (Fin (3 * O.r)) ℤ (Fin 3 → O.E) := (cubeBasis O).reindex eIdx
  let Gint : Matrix (Fin (3 * O.r)) (Fin (3 * O.r)) ℤ :=
    Matrix.reindex eIdx eIdx (betaHGram O H)
  let G : Matrix (Fin (3 * O.r)) (Fin (3 * O.r)) ℝ := Gint.map (Int.cast : ℤ → ℝ)
  have hG_pos : G.PosDef := by
    have hsub : G = Matrix.reindex eIdx eIdx ((betaHGram O H).map (Int.cast : ℤ → ℝ)) := by
      ext i j; simp [G, Gint]
    rw [hsub]
    exact (betaHGram_real_posDef O H).submatrix eIdx.symm.injective
  -- Relate intQuadForm G v to betaH O H (∑ v_i baseB_i)
  have hquad_eq : ∀ v : Fin (3 * O.r) → ℤ,
      intQuadForm G v = (betaH O H (∑ i : Fin (3 * O.r), v i • baseB i)
        (∑ i : Fin (3 * O.r), v i • baseB i) : ℝ) := by
    intro v
    have hbilin : ∀ x y : Fin 3 → O.E,
        (betaH O H x y : ℝ) = Matrix.trace ((colMat O x)ᵀ * rho3 O H.mat * colMat O y) := by
      intro x y; rw [betaH, O.trInt_eq, ρ_colPairing]
    have hcol_lin : colMat O (∑ i : Fin (3 * O.r), v i • baseB i) =
        ∑ i : Fin (3 * O.r), (v i : ℝ) • colMat O (baseB i) := by
      ext ⟨k, a⟩ b
      simp only [colMat, Matrix.of_apply, Finset.sum_apply, map_sum, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, map_zsmul, Matrix.smul_apply, zsmul_eq_mul]
    rw [hbilin, hcol_lin]
    have hMmul : (∑ i : Fin (3 * O.r), (v i : ℝ) • colMat O (baseB i))ᵀ * rho3 O H.mat *
        (∑ j : Fin (3 * O.r), (v j : ℝ) • colMat O (baseB j)) =
        ∑ i : Fin (3 * O.r), ∑ j : Fin (3 * O.r),
          ((v i : ℝ) * (v j : ℝ)) • ((colMat O (baseB i))ᵀ * rho3 O H.mat * colMat O (baseB j)) := by
      simp only [Matrix.transpose_sum, Matrix.transpose_smul, Matrix.sum_mul, Matrix.mul_sum,
        Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm (v j : ℝ) (v i : ℝ)]
    rw [hMmul]
    simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, intQuadForm, dotProduct,
      Matrix.mulVec, G, Gint, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      betaHGram, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hbi : baseB i = cubeBasis O (eIdx.symm i) := Module.Basis.reindex_apply _ _ _
    have hbj : baseB j = cubeBasis O (eIdx.symm j) := Module.Basis.reindex_apply _ _ _
    rw [hbi, hbj, ← hbilin]
    ring
  have hint : ∀ v : Fin (3 * O.r) → ℤ, v ≠ 0 → (1 : ℝ) ≤ intQuadForm G v := by
    intro v hv
    rw [hquad_eq v]
    have hx_ne : ∑ i : Fin (3 * O.r), v i • baseB i ≠ 0 := by
      intro hx0
      apply hv
      ext i
      have h1 := congr_arg (fun y => baseB.repr y i) hx0
      simp only [map_sum, map_zsmul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
        Pi.smul_apply, Module.Basis.repr_self, smul_eq_mul, map_zero, Finsupp.zero_apply] at h1
      rw [Finset.sum_eq_single i] at h1
      · simpa using h1
      · intro j _ hj; simp [Finsupp.single_eq_of_ne hj.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    exact_mod_cast one_le_betaH_of_ne_zero O H hx_ne
  rcases hkz_short_basis_bound G hG_pos hint with ⟨U, hU⟩
  -- Build the transformed basis B i = ∑ k, U k i • baseB k
  let eLin : (Fin (3 * O.r) → ℤ) ≃ₗ[ℤ] (Fin (3 * O.r) → ℤ) :=
    { toFun := fun x => U.val.mulVec x
      map_add' := fun x y => Matrix.mulVec_add _ x y
      map_smul' := fun c x => Matrix.mulVec_smul _ c x
      invFun := fun x => (U⁻¹).val.mulVec x
      left_inv := fun x => by dsimp only; rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
      right_inv := fun x => by dsimp only; rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] }
  let B : Module.Basis (Fin (3 * O.r)) ℤ (Fin 3 → O.E) :=
    Module.Basis.ofEquivFun (baseB.equivFun.trans eLin.symm)
  have hBi : ∀ i : Fin (3 * O.r), B i = ∑ k : Fin (3 * O.r), U.val k i • baseB k := by
    intro i
    apply baseB.repr.injective
    ext k
    have h1 : baseB.repr (B i) k = (eLin (Pi.single i 1)) k := by
      have hrepr : (baseB.equivFun.trans eLin.symm) (B i) = Pi.single (M := fun _ => ℤ) i 1 := by
        ext j
        change B.repr (B i) j = Pi.single (M := fun _ => ℤ) i 1 j
        rw [Module.Basis.repr_self]
        by_cases hj : i = j <;> simp [hj, eq_comm]
      have h2 := congr_arg eLin hrepr
      have h3 := congr_fun h2 k
      simpa only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, Module.Basis.equivFun_apply] using h3
    rw [h1]
    simp only [eLin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_single,
      MulOpposite.op_one, one_smul, Matrix.col_apply, map_sum, map_zsmul, Finsupp.coe_finsetSum,
      Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, Module.Basis.repr_self, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hl; simp [Finsupp.single_eq_of_ne hl.symm]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hdetG : G.det = (discriminant O : ℝ) ^ 3 := by
    have h1 : G.det = (Gint.det : ℝ) := ((Int.castRingHom ℝ).map_det Gint).symm
    rw [h1, Matrix.det_reindex_self, lemma_2_1_det_beta_proved O H]
    push_cast; rfl
  refine ⟨B, fun i => ?_⟩
  have hdiag : (betaH O H (B i) (B i) : ℝ) =
      ((intMatToReal U.val)ᵀ * G * intMatToReal U.val) i i := by
    rw [hBi i, ← hquad_eq (fun k => U.val k i)]
    have hvec : (fun k => (U.val k i : ℝ)) = (intMatToReal U.val).mulVec (Pi.single i (1 : ℝ)) := by
      ext k; simp [intMatToReal, Matrix.mulVec_single]
    unfold intQuadForm
    rw [hvec]
    have hq : dotProduct ((intMatToReal U.val).mulVec (Pi.single i (1 : ℝ)))
        (G.mulVec ((intMatToReal U.val).mulVec (Pi.single i (1 : ℝ)))) =
        ((intMatToReal U.val)ᵀ * G * intMatToReal U.val) i i := by
      calc
        dotProduct ((intMatToReal U.val).mulVec (Pi.single i (1 : ℝ)))
            (G.mulVec ((intMatToReal U.val).mulVec (Pi.single i (1 : ℝ))))
          = dotProduct ((Pi.single i (1 : ℝ)) ᵥ* (intMatToReal U.val)ᵀ)
              (G.mulVec ((intMatToReal U.val).mulVec (Pi.single i (1 : ℝ)))) := by
              rw [Matrix.vecMul_transpose]
        _ = dotProduct (Pi.single i (1 : ℝ))
              (((intMatToReal U.val)ᵀ * G * intMatToReal U.val).mulVec (Pi.single i (1 : ℝ))) := by
              rw [← Matrix.dotProduct_mulVec]
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = ((intMatToReal U.val)ᵀ * G * intMatToReal U.val) i i := by
              rw [Matrix.mulVec_single, single_dotProduct]
              simp [Matrix.col_apply]
    exact hq
  rw [hdiag]
  have hle := hU i
  rw [hdetG] at hle
  have hC0_nn : 0 ≤ C0 O := by
    unfold C0; positivity
  have hC0_sq : (C0 O) ^ 2 = (2 : ℝ) ^ (2 * (3 * O.r) ^ 2) * (discriminant O : ℝ) ^ 3 := by
    unfold C0
    rw [mul_pow, ← pow_mul, mul_comm ((3 * O.r) ^ 2) 2, Real.sq_sqrt (by positivity)]
  exact Real.sqrt_le_iff.mpr ⟨hC0_nn, hC0_sq ▸ hle⟩

/-! ## Lemma 2.3 — Column Gram matrix determines `PolEquiv` -/

theorem lemma_2_3_gram_determines_proved {g : ℕ} (O : RosatiEndOrder g)
    (H H' : PrincipalPolarization O)
    (x x' : Module.Basis (Fin (3 * O.r)) ℤ (Fin 3 → O.E))
    (hgram : ∀ i j : Fin (3 * O.r), i ≤ j →
      colPairing O H.mat (x i) (x j) = colPairing O H'.mat (x' i) (x' j)) :
    PolEquiv O H H' := by
  -- Step 1: Extend equality to all pairs (i, j) by applying Rosati involution
  have hcol_star : ∀ (M : Matrix (Fin 3) (Fin 3) O.E), matStar O M = M →
      ∀ u v : Fin 3 → O.E, O.star (colPairing O M u v) = colPairing O M v u := by
    intro M hM u v
    unfold colPairing
    change O.starLinearMap (∑ i : Fin 3, ∑ j : Fin 3, O.star (u i) * M i j * v j) = _
    rw [map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change O.star (O.star (u j) * M j i * v i) = O.star (v i) * M i j * u j
    rw [O.star_mul, O.star_mul, O.star_star, mul_assoc]
    have hMij : O.star (M j i) = M i j := by
      have := congr_fun (congr_fun hM i) j
      simpa [matStar] using this
    rw [hMij]
  have hgram_all : ∀ i j : Fin (3 * O.r),
      colPairing O H.mat (x i) (x j) = colPairing O H'.mat (x' i) (x' j) := by
    intro i j
    rcases le_total i j with hij | hji
    · exact hgram i j hij
    · have h1 := congr_arg O.star (hgram j i hji)
      rw [hcol_star H.mat H.selfAdj, hcol_star H'.mat H'.selfAdj] at h1
      exact h1
  -- Step 2: Unique ℤ-linear bijection f : E^3 ≃ₗ[ℤ] E^3 sending x i ↦ x' i
  let f : (Fin 3 → O.E) ≃ₗ[ℤ] (Fin 3 → O.E) := x.equiv x' (Equiv.refl _)
  have hf_basis : ∀ i, f (x i) = x' i := fun i => by
    change x.equiv x' (Equiv.refl _) (x i) = x' i
    rw [Module.Basis.equiv_apply]
    rfl
  -- Step 3: f preserves colPairing on all u, v ∈ E^3 by ℤ-bilinearity
  have hcol_add_left : ∀ (M : Matrix (Fin 3) (Fin 3) O.E) (u₁ u₂ v : Fin 3 → O.E),
      colPairing O M (u₁ + u₂) v = colPairing O M u₁ v + colPairing O M u₂ v := by
    intro M u₁ u₂ v
    unfold colPairing
    simp only [Pi.add_apply, O.star_add, add_mul, Finset.sum_add_distrib]
  have hcol_zsmul_left : ∀ (M : Matrix (Fin 3) (Fin 3) O.E) (c : ℤ) (u v : Fin 3 → O.E),
      colPairing O M (c • u) v = c • colPairing O M u v := by
    intro M c u v
    unfold colPairing
    simp only [Pi.smul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hs : O.star (c • u i) = c • O.star (u i) := map_zsmul O.starLinearMap c (u i)
    rw [hs, smul_mul_assoc, smul_mul_assoc]
  have hcol_add_right : ∀ (M : Matrix (Fin 3) (Fin 3) O.E) (u v₁ v₂ : Fin 3 → O.E),
      colPairing O M u (v₁ + v₂) = colPairing O M u v₁ + colPairing O M u v₂ := by
    intro M u v₁ v₂
    unfold colPairing
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hcol_zsmul_right : ∀ (M : Matrix (Fin 3) (Fin 3) O.E) (c : ℤ) (u v : Fin 3 → O.E),
      colPairing O M u (c • v) = c • colPairing O M u v := by
    intro M c u v
    unfold colPairing
    simp only [Pi.smul_apply, mul_smul_comm, Finset.smul_sum]
  have hcol_sum_left : ∀ (M : Matrix (Fin 3) (Fin 3) O.E) (s : Finset (Fin (3 * O.r)))
      (u : Fin (3 * O.r) → Fin 3 → O.E) (v : Fin 3 → O.E),
      colPairing O M (∑ i ∈ s, u i) v = ∑ i ∈ s, colPairing O M (u i) v := by
    intro M s u v
    induction s using Finset.induction_on with
    | empty => simp [colPairing, O.star_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hcol_add_left, ih]
  have hcol_sum_right : ∀ (M : Matrix (Fin 3) (Fin 3) O.E) (s : Finset (Fin (3 * O.r)))
      (u : Fin 3 → O.E) (v : Fin (3 * O.r) → Fin 3 → O.E),
      colPairing O M u (∑ i ∈ s, v i) = ∑ i ∈ s, colPairing O M u (v i) := by
    intro M s u v
    induction s using Finset.induction_on with
    | empty => simp [colPairing]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hcol_add_right, ih]
  have hf_pres : ∀ u v : Fin 3 → O.E,
      colPairing O H'.mat (f u) (f v) = colPairing O H.mat u v := by
    intro u v
    have hu := (x.sum_repr u).symm
    have hv := (x.sum_repr v).symm
    conv_lhs => rw [hu, hv]
    conv_rhs => rw [hu, hv]
    simp only [map_sum, map_zsmul, hf_basis]
    rw [hcol_sum_left, hcol_sum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcol_sum_right, hcol_sum_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcol_zsmul_left, hcol_zsmul_left, hcol_zsmul_right, hcol_zsmul_right, hgram_all i j]
  -- Step 4: Verify f is right E-linear: f(u · a) = f(u) · a
  let rmul (v : Fin 3 → O.E) (a : O.E) : Fin 3 → O.E := fun k => v k * a
  have hcol_rmul : ∀ (M : Matrix (Fin 3) (Fin 3) O.E) (u v : Fin 3 → O.E) (a : O.E),
      colPairing O M u (rmul v a) = colPairing O M u v * a := by
    intro M u v a
    unfold colPairing rmul
    simp only [Finset.sum_mul, mul_assoc]
  have hf_rmul : ∀ (u : Fin 3 → O.E) (a : O.E), f (rmul u a) = rmul (f u) a := by
    intro u a
    let w : Fin 3 → O.E := f (rmul u a) - rmul (f u) a
    have hzero : ∀ y : Fin 3 → O.E, colPairing O H'.mat (f y) w = 0 := by
      intro y
      have hsub : colPairing O H'.mat (f y) w =
          colPairing O H'.mat (f y) (f (rmul u a)) - colPairing O H'.mat (f y) (rmul (f u) a) := by
        have h := hcol_add_right H'.mat (f y) w (rmul (f u) a)
        have hw : w + rmul (f u) a = f (rmul u a) := sub_add_cancel _ _
        rw [hw] at h
        exact eq_sub_of_add_eq h.symm
      rw [hsub, hf_pres, hcol_rmul, hcol_rmul, hf_pres, sub_self]
    have hww : colPairing O H'.mat w w = 0 := by
      have h := hzero (f.symm w)
      simpa using h
    have hw0 : w = 0 := by
      by_contra hw_ne
      have hpos := betaH_pos_of_ne_zero O H' hw_ne
      have hb0 : betaH O H' w w = 0 := by rw [betaH, hww, trInt_zero]
      omega
    exact sub_eq_zero.mp hw0
  -- Step 5: Realize f and f.symm as matrices F, Finv ∈ Mat_3(E)
  let eStd (j : Fin 3) : Fin 3 → O.E := Pi.single j 1
  have hv_expand : ∀ v : Fin 3 → O.E, v = ∑ j : Fin 3, rmul (eStd j) (v j) := by
    intro v; ext k
    simp only [Finset.sum_apply, rmul, eStd]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj.symm]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  let F : Matrix (Fin 3) (Fin 3) O.E := Matrix.of fun i j => f (eStd j) i
  let Finv : Matrix (Fin 3) (Fin 3) O.E := Matrix.of fun i j => f.symm (eStd j) i
  have hf_eq_F : ∀ v : Fin 3 → O.E, f v = F.mulVec v := by
    intro v
    conv_lhs => rw [hv_expand v]
    rw [map_sum]
    ext i
    simp only [Finset.sum_apply, hf_rmul, rmul, F, Matrix.mulVec, dotProduct, Matrix.of_apply]
  have hfinv_rmul : ∀ (u : Fin 3 → O.E) (a : O.E), f.symm (rmul u a) = rmul (f.symm u) a := by
    intro u a
    apply f.injective
    rw [hf_rmul, f.apply_symm_apply, f.apply_symm_apply]
  have hfinv_eq_Finv : ∀ v : Fin 3 → O.E, f.symm v = Finv.mulVec v := by
    intro v
    conv_lhs => rw [hv_expand v]
    rw [map_sum]
    ext i
    simp only [Finset.sum_apply, hfinv_rmul, rmul, Finv, Matrix.mulVec, dotProduct, Matrix.of_apply]
  have hFFinv : F * Finv = 1 := by
    ext i j
    have h := congr_fun (hf_eq_F (f.symm (eStd j))) i
    rw [f.apply_symm_apply, hfinv_eq_Finv, Matrix.mulVec_mulVec] at h
    simpa [eStd, Matrix.mulVec_single, Matrix.col_apply, Matrix.one_apply, Pi.single_apply] using h.symm
  have hFinvF : Finv * F = 1 := by
    ext i j
    have h := congr_fun (hfinv_eq_Finv (f (eStd j))) i
    rw [f.symm_apply_apply, hf_eq_F, Matrix.mulVec_mulVec] at h
    simpa [eStd, Matrix.mulVec_single, Matrix.col_apply, Matrix.one_apply, Pi.single_apply] using h.symm
  refine ⟨⟨F, Finv, hFFinv, hFinvF⟩, ?_⟩
  ext i j
  have hpres_ij := hf_pres (eStd i) (eStd j)
  have hLHS : colPairing O H'.mat (f (eStd i)) (f (eStd j)) = (matStar O F * H'.mat * F) i j := by
    simp only [colPairing, matStar, Matrix.mul_apply, Matrix.of_apply, F]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
  have hRHS : colPairing O H.mat (eStd i) (eStd j) = H.mat i j := by
    unfold colPairing eStd
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [O.star_one]
      · intro l _ hl; simp [Pi.single_eq_of_ne hl]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · intro k _ hk
      refine Finset.sum_eq_zero fun l _ => ?_
      simp [Pi.single_eq_of_ne hk, O.star_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [← hLHS, ← hRHS, hpres_ij]

/-! ## Upper bound of Theorem 1.3 via exact modular packing mod `1 + 2 C_0^2` -/

theorem theorem_1_3_upper_proved {g : ℕ} (_hg : 0 < g) (O : RosatiEndOrder g) :
    Finite (PolClass O) ∧
    productGenusCount O ≤ polCount O ∧
    (polCount O : ℝ) ≤
      (1 + 2 * (C0 O) ^ 2) ^ (O.r * (3 * O.r) * (3 * O.r + 1) / 2) := by
  let b : ℕ := 3 * O.r
  let M : ℕ := 1 + 2 * (2 ^ (2 * b ^ 2) * (discriminant O) ^ 3)
  have hM_pos : 0 < M := by omega
  have : NeZero M := ⟨Nat.ne_of_gt hM_pos⟩
  have hM_real : (M : ℝ) = 1 + 2 * (C0 O) ^ 2 := by
    have hC0_sq : (C0 O) ^ 2 = (2 : ℝ) ^ (2 * b ^ 2) * (discriminant O : ℝ) ^ 3 := by
      unfold C0
      rw [mul_pow, ← pow_mul, mul_comm ((3 * O.r) ^ 2) 2, Real.sq_sqrt (by positivity)]
    rw [hC0_sq]
    simp only [M]
    push_cast
    ring
  -- Ball of bounded Rosati norm: `S := { u : O.E // rosatiNorm O u ≤ (C0 O) ^ 2 }`
  let Ball := { u : O.E // rosatiNorm O u ≤ (C0 O) ^ 2 }
  -- Reduction mod M: `Ball → (Fin O.r → ZMod M)` is INJECTIVE!
  let redModM : Ball → (Fin O.r → ZMod M) := fun u k => (O.basis.repr u.val k : ZMod M)
  have hred_inj : Function.Injective redModM := by
    intro u v huv
    apply Subtype.ext
    by_contra hne
    have hsub_ne : u.val - v.val ≠ 0 := sub_ne_zero.mpr hne
    have hdvd : ∀ k : Fin O.r, (M : ℤ) ∣ O.basis.repr (u.val - v.val) k := by
      intro k
      have hk : ((O.basis.repr u.val k : ZMod M)) = (O.basis.repr v.val k : ZMod M) :=
        congr_fun huv k
      have h0 : ((O.basis.repr (u.val - v.val) k : ℤ) : ZMod M) = 0 := by
        rw [map_sub, Finsupp.sub_apply, Int.cast_sub, hk, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp h0
    let w : O.E := O.basis.equivFun.symm (fun k => Classical.choose (hdvd k))
    have huv_eq : u.val - v.val = (M : ℤ) • w := by
      apply O.basis.repr.injective
      ext k
      rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul]
      have hwk : O.basis.repr w k = Classical.choose (hdvd k) :=
        congr_fun (O.basis.equivFun.apply_symm_apply (fun j => Classical.choose (hdvd j))) k
      rw [hwk]
      exact Classical.choose_spec (hdvd k)
    have hw_ne : w ≠ 0 := by
      intro hw0; apply hsub_ne; rw [huv_eq, hw0, smul_zero]
    have hw_norm_ge : (1 : ℝ) ≤ rosatiNorm O w := by
      have h1 : (1 : ℝ) ≤ (rosatiNormSq O w : ℝ) := by
        exact_mod_cast one_le_rosatiNormSq_of_ne_zero O hw_ne
      rw [rosatiNorm]
      exact Real.le_sqrt_of_sq_le (by linarith)
    have hlower : (M : ℝ) ≤ rosatiNorm O (u.val - v.val) := by
      rw [huv_eq, rosatiNorm_zsmul, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg M)]
      calc
        (M : ℝ) = (M : ℝ) * 1 := (mul_one _).symm
        _ ≤ (M : ℝ) * rosatiNorm O w := mul_le_mul_of_nonneg_left hw_norm_ge (Nat.cast_nonneg M)
    have hupper : rosatiNorm O (u.val - v.val) ≤ 2 * (C0 O) ^ 2 := by
      calc
        rosatiNorm O (u.val - v.val) ≤ rosatiNorm O u.val + rosatiNorm O v.val :=
          rosatiNorm_sub_le O u.val v.val
        _ ≤ (C0 O) ^ 2 + (C0 O) ^ 2 := add_le_add u.2 v.2
        _ = 2 * (C0 O) ^ 2 := by ring
    linarith
  have hFinBall : Finite Ball := Finite.of_injective redModM hred_inj
  have hCardBall : Nat.card Ball ≤ M ^ O.r := by
    have h1 := Nat.card_le_card_of_injective redModM hred_inj
    have h2 : Nat.card (Fin O.r → ZMod M) = M ^ O.r := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact h2 ▸ h1
  -- Upper-triangular pairs `Tri := { p : Fin b × Fin b // p.1 ≤ p.2 }`
  let Tri := { p : Fin b × Fin b // p.1 ≤ p.2 }
  have hCardTri : Fintype.card Tri = b * (b + 1) / 2 := by
    have htri : ∀ n : ℕ, Fintype.card { p : Fin n × Fin n // p.1 ≤ p.2 } = n * (n + 1) / 2 := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        let eSplit : { p : Fin (k + 1) × Fin (k + 1) // p.1 ≤ p.2 } ≃
            { p : Fin k × Fin k // p.1 ≤ p.2 } ⊕ Fin (k + 1) :=
          { toFun := fun ⟨⟨i, j⟩, hij⟩ =>
              if hj : j.val < k then
                Sum.inl ⟨(⟨i.val, lt_of_le_of_lt hij hj⟩, ⟨j.val, hj⟩), hij⟩
              else
                Sum.inr i
            invFun := fun s =>
              match s with
              | Sum.inl ⟨⟨i, j⟩, hij⟩ => ⟨(i.castSucc, j.castSucc), hij⟩
              | Sum.inr i => ⟨(i, Fin.last k), Fin.le_last i⟩
            left_inv := fun ⟨⟨i, j⟩, hij⟩ => by
              by_cases hj : j.val < k
              · simp [hj]
              · have hjk : j = Fin.last k := by
                  apply Fin.ext
                  have hlt := j.isLt
                  simp only [Fin.val_last]
                  omega
                subst hjk
                simp
            right_inv := fun s => by
              cases s with
              | inl p =>
                rcases p with ⟨⟨i, j⟩, hij⟩
                simp [j.isLt]
              | inr i =>
                simp }
        rw [Fintype.card_congr eSplit, Fintype.card_sum, ih, Fintype.card_fin]
        have heven : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
        have hmul : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel heven
        have hsum : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
        rw [hsum, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    exact htri b
  -- Map PolClass O → (Tri → Ball) using Lemma 2.2 + Frobenius Cauchy-Schwarz, injective by Lemma 2.3
  let polToGram : PolClass O → (Tri → Ball) := fun c =>
    let H := Quotient.out c
    let B := Classical.choose (lemma_2_2_short_basis_proved O H)
    have hB := Classical.choose_spec (lemma_2_2_short_basis_proved O H)
    fun p =>
      ⟨colPairing O H.mat (B p.1.1) (B p.1.2), by
        have hcs := rosatiNormSq_colPairing_le O H (B p.1.1) (B p.1.2)
        have hli : (betaH O H (B p.1.1) (B p.1.1) : ℝ) ≤ (C0 O) ^ 2 := by
          have h1 := hB p.1.1
          have hnn : 0 ≤ (betaH O H (B p.1.1) (B p.1.1) : ℝ) := by
            have hne : B p.1.1 ≠ 0 := B.ne_zero p.1.1
            exact_mod_cast le_of_lt (betaH_pos_of_ne_zero O H hne)
          rw [← Real.sq_sqrt hnn]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        have hlj : (betaH O H (B p.1.2) (B p.1.2) : ℝ) ≤ (C0 O) ^ 2 := by
          have h1 := hB p.1.2
          have hnn : 0 ≤ (betaH O H (B p.1.2) (B p.1.2) : ℝ) := by
            have hne : B p.1.2 ≠ 0 := B.ne_zero p.1.2
            exact_mod_cast le_of_lt (betaH_pos_of_ne_zero O H hne)
          rw [← Real.sq_sqrt hnn]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        have hnn_i : 0 ≤ (betaH O H (B p.1.1) (B p.1.1) : ℝ) := by
          exact_mod_cast le_of_lt (betaH_pos_of_ne_zero O H (B.ne_zero p.1.1))
        have hprod : (betaH O H (B p.1.1) (B p.1.1) : ℝ) * (betaH O H (B p.1.2) (B p.1.2) : ℝ) ≤
            ((C0 O) ^ 2) ^ 2 := by
          rw [sq]
          exact mul_le_mul hli hlj (by
            exact_mod_cast le_of_lt (betaH_pos_of_ne_zero O H (B.ne_zero p.1.2))) (sq_nonneg _)
        rw [rosatiNorm]
        exact Real.sqrt_le_iff.mpr ⟨sq_nonneg _, le_trans hcs hprod⟩⟩
  have hpol_inj : Function.Injective polToGram := by
    intro c₁ c₂ hEq
    have hgram : ∀ i j : Fin b, i ≤ j →
        colPairing O (Quotient.out c₁).mat
          (Classical.choose (lemma_2_2_short_basis_proved O (Quotient.out c₁)) i)
          (Classical.choose (lemma_2_2_short_basis_proved O (Quotient.out c₁)) j) =
        colPairing O (Quotient.out c₂).mat
          (Classical.choose (lemma_2_2_short_basis_proved O (Quotient.out c₂)) i)
          (Classical.choose (lemma_2_2_short_basis_proved O (Quotient.out c₂)) j) := by
      intro i j hij
      have h := congr_arg Subtype.val (congr_fun hEq ⟨(i, j), hij⟩)
      exact h
    have heqH := lemma_2_3_gram_determines_proved O (Quotient.out c₁) (Quotient.out c₂)
      (Classical.choose (lemma_2_2_short_basis_proved O (Quotient.out c₁)))
      (Classical.choose (lemma_2_2_short_basis_proved O (Quotient.out c₂))) hgram
    rw [← Quotient.out_eq c₁, ← Quotient.out_eq c₂]
    exact Quotient.sound heqH
  have hFinPol : Finite (PolClass O) := Finite.of_injective polToGram hpol_inj
  have hU_le_pi : productGenusCount O ≤ polCount O :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hpi_le_nat : polCount O ≤ M ^ (O.r * b * (b + 1) / 2) := by
    let _ : Fintype Ball := Fintype.ofFinite Ball
    have h1 := Nat.card_le_card_of_injective polToGram hpol_inj
    have h2 : Nat.card (Tri → Ball) = (Nat.card Ball) ^ (Fintype.card Tri) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fun]
    rw [h2, hCardTri] at h1
    have h3 : (Nat.card Ball) ^ (b * (b + 1) / 2) ≤ (M ^ O.r) ^ (b * (b + 1) / 2) :=
      Nat.pow_le_pow_left hCardBall _
    have hexp : O.r * (b * (b + 1) / 2) = O.r * b * (b + 1) / 2 := by
      have heven : 2 ∣ b * (b + 1) := (Nat.even_mul_succ_self b).two_dvd
      rw [← Nat.mul_div_assoc _ heven]
      congr 1
      ring
    rw [← pow_mul, hexp] at h3
    exact le_trans h1 h3
  refine ⟨hFinPol, hU_le_pi, ?_⟩
  rw [← hM_real]
  exact_mod_cast hpi_le_nat

end ColemanCube
