/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ColemanCube.Defs.RosatiOrder
public import ColemanCube.Defs.SuccessiveMinima
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section

/-!
# Section 3 — Constructing Principal Polarizations `H_m` in the Product Genus

Proves Proposition 3.2 (`prop_3_2_construct_Hm_proved`):
- Unipotent shear `V`, diagonal rescaling `d_m`, `T_m = W V d_m`, and `H_m = T_m* T_m ∈ GL_3(E)`.
- Explicit integral inverse `H_m⁻¹ = T_m⁻¹ (T_m⁻¹)* ∈ Mat_3(E)` via `J⁻¹` mod `m^3`.
- Real positive definiteness of `H_m` via the homology representation `rho3Q`.
- Local `ℓ`-adic isometry `S_ℓ ∈ GL_3(ℤ_ℓ ⊗_ℤ E)` via an explicit `ℓ`-adic power series square
  root of `1 + ℓ M` for odd primes `ℓ ∣ m` (and direct `W V d_m` for `ℓ ∤ m`).
-/

open scoped TensorProduct Matrix

namespace ColemanCube

/-! ## Part 1: Rational & Real Homology Helpers and Injectivity of `toQ` -/

/-- `toQ O : O.E →+* ℚ ⊗[ℤ] O.E` is injective because `O.E` is a free `ℤ`-module. -/
theorem toQ_injective {g : ℕ} (O : RosatiEndOrder g) : Function.Injective (toQ O) := by
  let bil : ℚ →ₗ[ℤ] O.E →ₗ[ℤ] (Fin O.r → ℚ) :=
    { toFun := fun q =>
        { toFun := fun x i => q * (O.basis.repr x i : ℚ)
          map_add' := fun x y => by ext i; simp [mul_add]
          map_smul' := fun c x => by
            ext i
            have h1 : O.basis.repr (c • x) i = c * O.basis.repr x i := by
              rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul]
            change q * (O.basis.repr (c • x) i : ℚ) = c • (q * (O.basis.repr x i : ℚ))
            rw [h1, Int.cast_mul, zsmul_eq_mul]
            ring }
      map_add' := fun q₁ q₂ => by ext x i; simp [add_mul]
      map_smul' := fun c q => by
        ext x i
        change (c • q) * (O.basis.repr x i : ℚ) = c • (q * (O.basis.repr x i : ℚ))
        rw [zsmul_eq_mul, zsmul_eq_mul]
        ring }
  let f : RatAlg O →ₗ[ℤ] (Fin O.r → ℚ) := TensorProduct.lift bil
  intro x y hxy
  have hf := congr_arg f hxy
  apply O.basis.repr.injective
  ext i
  have hi := congr_fun hf i
  have heval : ∀ z : O.E, f (toQ O z) i = (O.basis.repr z i : ℚ) := by
    intro z
    have htmul : f ((1 : ℚ) ⊗ₜ[ℤ] z) = bil 1 z := TensorProduct.lift.tmul 1 z
    have h1 : f ((1 : ℚ) ⊗ₜ[ℤ] z) i = (O.basis.repr z i : ℚ) := by
      simpa [bil] using congr_fun htmul i
    exact h1
  rw [heval x, heval y] at hi
  exact Int.cast_injective hi

/-- Entrywise injectivity of `matToQ O`. -/
theorem matToQ_injective {g n : ℕ} (O : RosatiEndOrder g) :
    Function.Injective (matToQ O (n := n)) := by
  intro A B hAB
  ext i j
  exact toQ_injective O (congr_fun (congr_fun hAB i) j)

/-- Homology representation extended `ℚ`-linearly to `RatAlg O = ℚ ⊗[ℤ] O.E`. -/
noncomputable def rhoQ {g : ℕ} (O : RosatiEndOrder g) :
    RatAlg O →+* Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ :=
  let fL : ℚ →ₐ[ℤ] Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ :=
    { toRingHom := (algebraMap ℝ (Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ)).comp (Rat.castHom ℝ)
      commutes' := fun n => by simp }
  let fR : O.E →ₐ[ℤ] Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ :=
    { toRingHom := O.ρ
      commutes' := fun n => by simp }
  (Algebra.TensorProduct.lift fL fR fun q x => by
    unfold Commute SemiconjBy
    simp only [fL, fR, AlgHom.coe_mk, RingHom.coe_comp, Function.comp_apply,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]).toRingHom

lemma rhoQ_tmul {g : ℕ} (O : RosatiEndOrder g) (q : ℚ) (x : O.E) :
    rhoQ O (q ⊗ₜ[ℤ] x) = (q : ℝ) • O.ρ x := by
  simp [rhoQ, Algebra.algebraMap_eq_smul_one]

lemma rhoQ_toQ {g : ℕ} (O : RosatiEndOrder g) (x : O.E) :
    rhoQ O (toQ O x) = O.ρ x := by
  change rhoQ O ((1 : ℚ) ⊗ₜ[ℤ] x) = O.ρ x
  simp [rhoQ_tmul]

lemma rhoQ_starQ {g : ℕ} (O : RosatiEndOrder g) (x : RatAlg O) :
    rhoQ O (starQ O x) = (rhoQ O x).transpose := by
  induction x using TensorProduct.inductionOn with
  | tmul q a =>
    rw [starQ_tmul, rhoQ_tmul, rhoQ_tmul, O.ρ_star, Matrix.transpose_smul]
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, Matrix.transpose_add, hx₁, hx₂]

/-- Real homology representation on `Mat_3(D)`. -/
noncomputable def rho3Q {g : ℕ} (O : RosatiEndOrder g) :
    Matrix (Fin 3) (Fin 3) (RatAlg O) →+*
      Matrix (Fin 3 × Fin (2 * g)) (Fin 3 × Fin (2 * g)) ℝ where
  toFun M := Matrix.of fun p q => rhoQ O (M p.1 q.1) p.2 q.2
  map_one' := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, true_and, map_one, Matrix.one_apply]
    · simp only [hij, ↓reduceIte, false_and, map_zero, Matrix.zero_apply]
  map_mul' A B := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply]
    rw [Fintype.sum_prod_type]
  map_zero' := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [Matrix.of_apply]
  map_add' A B := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [Matrix.of_apply]

lemma rho3Q_matToQ {g : ℕ} (O : RosatiEndOrder g) (M : Matrix (Fin 3) (Fin 3) O.E) :
    rho3Q O (matToQ O M) = rho3 O M := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [rho3Q, rho3, matToQ, rhoQ_toQ]

lemma rho3Q_matStarQ {g : ℕ} (O : RosatiEndOrder g) (M : Matrix (Fin 3) (Fin 3) (RatAlg O)) :
    rho3Q O (matStarQ O M) = (rho3Q O M).transpose := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [rho3Q, matStarQ, rhoQ_starQ]

/-- If `M` is an invertible real square matrix, then `Mᵀ * M` is positive definite. -/
private lemma posDef_transpose_mul_self_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : IsUnit M) : (Mᵀ * M).PosDef := by
  rcases hM with ⟨u, rfl⟩
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]
  · intro x hx
    have hux : u.val *ᵥ x ≠ 0 := by
      intro hzero
      apply hx
      have h1 : (u⁻¹ : (Matrix ι ι ℝ)ˣ).val *ᵥ (u.val *ᵥ x) = 0 := by rw [hzero, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at h1
      exact h1
    have hdot : star x ⬝ᵥ ((u.val)ᵀ * u.val) *ᵥ x = (u.val *ᵥ x) ⬝ᵥ (u.val *ᵥ x) := by
      simp only [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
    rw [hdot]
    have hnn : ∀ i, 0 ≤ (u.val *ᵥ x) i * (u.val *ᵥ x) i := fun i => mul_self_nonneg _
    have hex : ∃ i, (u.val *ᵥ x) i ≠ 0 := by
      by_contra h
      push Not at h
      exact hux (funext h)
    rcases hex with ⟨i, hi⟩
    exact Finset.sum_pos' (fun j _ => hnn j) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-! ## Part 2: Odd-Prime `p`-adic Power-Series Square Root in `Mat_3(ℤ_p ⊗_ℤ E)` -/

/-- For a prime `p` not dividing `m : ℕ`, `(m : ℤ_[p])` is a unit in `ℤ_[p]`. -/
private lemma isUnit_natCast_padicInt (p m : ℕ) [Fact p.Prime] (hndvd : ¬ p ∣ m) :
    IsUnit (m : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff]
  by_contra hne
  have hlt : ‖(m : ℤ_[p])‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _) hne
  have hdvd : (p : ℤ_[p]) ^ 1 ∣ ((m : ℤ) : ℤ_[p]) := by
    simpa [pow_one] using (PadicInt.norm_lt_one_iff_dvd (m : ℤ_[p])).mp hlt
  have hdivZ : ((p : ℤ) ^ 1 : ℤ) ∣ (m : ℤ) := (PadicInt.pow_p_dvd_int_iff 1 (m : ℤ)).mp hdvd
  rw [pow_one] at hdivZ
  exact hndvd (Int.ofNat_dvd.mp hdivZ)

/-- For an odd prime `p`, `2` is a unit in `ℤ_[p]`. -/
private lemma isUnit_two_padicInt (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : IsUnit (2 : ℤ_[p]) := by
  have hndvd : ¬ p ∣ 2 := by
    intro h
    have hp : p.Prime := Fact.out
    rcases (Nat.dvd_prime Nat.prime_two).mp h with h1 | h2
    · exact hp.ne_one h1
    · exact hp2 h2
  simpa using isUnit_natCast_padicInt p 2 hndvd

/-- Power-series coefficients `c_n` of `(1 + x)^{1/2}` in `ℤ_[p]` (with `twoInv = 2⁻¹`). -/
private noncomputable def sqrtCoeff {p : ℕ} [Fact p.Prime] (twoInv : ℤ_[p]) : ℕ → ℤ_[p]
  | 0 => 1
  | 1 => twoInv
  | n + 2 => -twoInv * ∑ k : Fin (n + 1), sqrtCoeff twoInv (k.1 + 1) * sqrtCoeff twoInv (n + 1 - k.1)

private lemma sqrtCoeff_cauchy {p : ℕ} [Fact p.Prime] {twoInv : ℤ_[p]} (h2 : 2 * twoInv = 1) :
    ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), sqrtCoeff twoInv i * sqrtCoeff twoInv (n - i) =
      if n = 0 then 1 else if n = 1 then 1 else 0
  | 0 => by simp [sqrtCoeff]
  | 1 => by
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
      Nat.sub_self, sqrtCoeff, one_mul, mul_one, ↓reduceIte, one_ne_zero]
    rw [← two_mul, h2]
  | n + 2 => by
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
      Nat.reduceEqDiff]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.sub_self, Nat.sub_zero, sqrtCoeff, one_mul, mul_one]
    have hmid : ∑ k ∈ Finset.range (n + 1),
        sqrtCoeff twoInv (k + 1) * sqrtCoeff twoInv (n + 2 - (k + 1)) =
        ∑ k : Fin (n + 1), sqrtCoeff twoInv (k.1 + 1) * sqrtCoeff twoInv (n + 1 - k.1) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : n + 2 - (k.1 + 1) = n + 1 - k.1 := by omega
      rw [hk]
    rw [hmid]
    set S := ∑ k : Fin (n + 1), sqrtCoeff twoInv (k.1 + 1) * sqrtCoeff twoInv (n + 1 - k.1)
    linear_combination -S * h2

/-- Power-series coefficients `d_n` of `(1 + x)^{-1/2}` satisfying `c * d = 1`. -/
private noncomputable def sqrtInvCoeff {p : ℕ} [Fact p.Prime] (twoInv : ℤ_[p]) : ℕ → ℤ_[p]
  | 0 => 1
  | n + 1 => - ∑ k : Fin (n + 1), sqrtCoeff twoInv (k.1 + 1) * sqrtInvCoeff twoInv (n - k.1)

private lemma sqrtInvCoeff_cauchy {p : ℕ} [Fact p.Prime] (twoInv : ℤ_[p]) :
    ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), sqrtCoeff twoInv i * sqrtInvCoeff twoInv (n - i) =
      if n = 0 then 1 else 0
  | 0 => by simp [sqrtCoeff, sqrtInvCoeff]
  | n + 1 => by
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, sqrtCoeff, one_mul, sqrtInvCoeff]
    have hmid : ∑ k ∈ Finset.range (n + 1),
        sqrtCoeff twoInv (k + 1) * sqrtInvCoeff twoInv (n + 1 - (k + 1)) =
        ∑ k : Fin (n + 1), sqrtCoeff twoInv (k.1 + 1) * sqrtInvCoeff twoInv (n - k.1) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : n + 1 - (k.1 + 1) = n - k.1 := by omega
      rw [hk]
    rw [hmid]
    abel

private lemma padicOrder_smul_mul {g : ℕ} {O : RosatiEndOrder g} {p : ℕ} [Fact p.Prime]
    (a b : ℤ_[p]) (x y : PadicOrder O p) :
    (a • x) * (b • y) = (a * b) • (x * y) := by
  induction x using TensorProduct.inductionOn with
  | tmul q₁ e₁ =>
    induction y using TensorProduct.inductionOn with
    | tmul q₂ e₂ =>
      simp only [TensorProduct.smul_tmul', smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul]
      congr 1; ring
    | add y₁ y₂ hy₁ hy₂ => simp only [smul_add, mul_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => simp only [smul_add, add_mul, hx₁, hx₂]

private lemma padicMat_smul_mul {g : ℕ} {O : RosatiEndOrder g} {p : ℕ} [Fact p.Prime]
    (a b : ℤ_[p]) (A B : Matrix (Fin 3) (Fin 3) (PadicOrder O p)) :
    (a • A) * (b • B) = (a * b) • (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, padicOrder_smul_mul, Finset.smul_sum]

private lemma padicMat_smul_mul_left {g : ℕ} {O : RosatiEndOrder g} {p : ℕ} [Fact p.Prime]
    (a : ℤ_[p]) (A B : Matrix (Fin 3) (Fin 3) (PadicOrder O p)) :
    (a • A) * B = a • (A * B) := by
  have h := padicMat_smul_mul a 1 A B
  simp only [one_smul, mul_one] at h
  exact h

private lemma padicMat_mul_smul_right {g : ℕ} {O : RosatiEndOrder g} {p : ℕ} [Fact p.Prime]
    (b : ℤ_[p]) (A B : Matrix (Fin 3) (Fin 3) (PadicOrder O p)) :
    A * (b • B) = b • (A * B) := by
  have h := padicMat_smul_mul 1 b A B
  simp only [one_smul, one_mul] at h
  exact h

/-- Coordinate equivalence `ℤ_[p] ⊗[ℤ] O.E ≃ₗ[ℤ_[p]] (Fin O.r → ℤ_[p])`. -/
private noncomputable def padicCoordEquiv {g : ℕ} (O : RosatiEndOrder g) (p : ℕ) [Fact p.Prime] :
    PadicOrder O p ≃ₗ[ℤ_[p]] (Fin O.r → ℤ_[p]) :=
  let bil : ℤ_[p] →ₗ[ℤ] O.E →ₗ[ℤ] (Fin O.r → ℤ_[p]) :=
    { toFun := fun q =>
        { toFun := fun x i => q * (O.basis.repr x i : ℤ_[p])
          map_add' := fun x y => by funext i; simp [mul_add]
          map_smul' := fun c x => by
            funext i
            have h1 : O.basis.repr (c • x) i = c * O.basis.repr x i := by
              rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul]
            change q * (O.basis.repr (c • x) i : ℤ_[p]) = c • (q * (O.basis.repr x i : ℤ_[p]))
            rw [h1, Int.cast_mul, zsmul_eq_mul]
            ring }
      map_add' := fun q₁ q₂ => LinearMap.ext fun x => funext fun i => by simp [add_mul]
      map_smul' := fun c q => LinearMap.ext fun x => funext fun i => by
        change (c • q) * (O.basis.repr x i : ℤ_[p]) = c • (q * (O.basis.repr x i : ℤ_[p]))
        rw [zsmul_eq_mul, zsmul_eq_mul]
        ring }
  let toZ : PadicOrder O p →ₗ[ℤ] (Fin O.r → ℤ_[p]) := TensorProduct.lift bil
  have htoZ_tmul : ∀ (q : ℤ_[p]) (a : O.E) (i : Fin O.r),
      toZ (q ⊗ₜ[ℤ] a) i = q * (O.basis.repr a i : ℤ_[p]) := fun q a i => by
    have htmul : toZ (q ⊗ₜ[ℤ] a) = bil q a := TensorProduct.lift.tmul q a
    exact congr_fun htmul i
  LinearEquiv.ofLinearMap
    { toFun := toZ
      map_add' := toZ.map_add
      map_smul' := fun c x => by
        induction x using TensorProduct.inductionOn with
        | tmul q a =>
          funext i
          rw [TensorProduct.smul_tmul', smul_eq_mul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
            htoZ_tmul, htoZ_tmul, mul_assoc]
        | add x₁ x₂ hx₁ hx₂ =>
          simp only [smul_add, map_add, hx₁, hx₂] }
    { toFun := fun f => ∑ i : Fin O.r, f i ⊗ₜ[ℤ] O.basis i
      map_add' := fun f₁ f₂ => by
        simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
          TensorProduct.smul_tmul'] }
    (LinearMap.ext fun f => funext fun i => by
      change toZ (∑ j : Fin O.r, f j ⊗ₜ[ℤ] O.basis j) i = f i
      rw [map_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single i]
      · rw [htoZ_tmul, Module.Basis.repr_self, Finsupp.single_eq_same]; simp
      · intro j _ hji
        rw [htoZ_tmul, Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hji)]; simp
      · intro h; exact absurd (Finset.mem_univ i) h)
    (LinearMap.ext fun x => by
      change ∑ i : Fin O.r, toZ x i ⊗ₜ[ℤ] O.basis i = x
      induction x using TensorProduct.inductionOn with
      | tmul q a =>
        have ha : a = ∑ i : Fin O.r, (O.basis.repr a i) • O.basis i :=
          (O.basis.sum_repr a).symm
        conv_rhs => rw [ha]
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [htoZ_tmul]
        have h1 : (q * (O.basis.repr a i : ℤ_[p])) ⊗ₜ[ℤ] O.basis i =
            ((O.basis.repr a i) • q) ⊗ₜ[ℤ] O.basis i := by
          congr 1; rw [zsmul_eq_mul, mul_comm]
        rw [h1, TensorProduct.smul_tmul]
      | add x₁ x₂ hx₁ hx₂ =>
        simp only [map_add, Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib, hx₁, hx₂])

/-- If `x : ℤ_[p]` is divisible by `p^N` for all `N`, then `x = 0`. -/
private lemma eq_zero_of_forall_pow_dvd_padicInt {p : ℕ} [Fact p.Prime] (x : ℤ_[p])
    (h : ∀ N : ℕ, (p : ℤ_[p]) ^ N ∣ x) : x = 0 := by
  by_contra hx
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by
    have : 1 < p := (Fact.out : p.Prime).one_lt
    exact_mod_cast this
  have htend : Filter.Tendsto (fun N : ℕ => ((p : ℝ)⁻¹) ^ N) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp_gt1)
  rcases (Metric.tendsto_atTop.mp htend ‖x‖ hpos) with ⟨N, hN⟩
  have hle : ‖x‖ ≤ (p : ℝ) ^ (-(N : ℤ)) :=
    (PadicInt.norm_le_pow_iff_mem_span_pow x N).mpr (Ideal.mem_span_singleton.mpr (h N))
  have heq : (p : ℝ) ^ (-(N : ℤ)) = ((p : ℝ)⁻¹) ^ N := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  rw [heq] at hle
  have hlt : ((p : ℝ)⁻¹) ^ N < ‖x‖ := by
    have hdist := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    exact hdist
  linarith

/-- Matrix-level divisibility by `p^N` in `Mat_3(PadicOrder O p)`. -/
private def PadicMatDvd {g : ℕ} (O : RosatiEndOrder g) (p : ℕ) [Fact p.Prime]
    (N : ℕ) (X : Matrix (Fin 3) (Fin 3) (PadicOrder O p)) : Prop :=
  ∃ Z : Matrix (Fin 3) (Fin 3) (PadicOrder O p), X = ((p : ℤ_[p]) ^ N) • Z

private lemma padicMatDvd_iff_coord {g : ℕ} (O : RosatiEndOrder g) (p : ℕ) [Fact p.Prime]
    (N : ℕ) (X : Matrix (Fin 3) (Fin 3) (PadicOrder O p)) :
    PadicMatDvd O p N X ↔ ∀ i j k, (p : ℤ_[p]) ^ N ∣ padicCoordEquiv O p (X i j) k := by
  constructor
  · rintro ⟨Z, rfl⟩ i j k
    refine ⟨padicCoordEquiv O p (Z i j) k, ?_⟩
    simp [Matrix.smul_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  · intro h
    choose q hq using h
    refine ⟨Matrix.of fun i j => (padicCoordEquiv O p).symm (fun k => q i j k), ?_⟩
    ext i j
    apply (padicCoordEquiv O p).injective
    funext k
    simp only [Matrix.smul_apply, map_smul, Pi.smul_apply, smul_eq_mul, Matrix.of_apply,
      LinearEquiv.apply_symm_apply]
    exact hq i j k

private lemma padicMat_eq_of_forall_dvd {g : ℕ} (O : RosatiEndOrder g) (p : ℕ) [Fact p.Prime]
    (X Y : Matrix (Fin 3) (Fin 3) (PadicOrder O p))
    (h : ∀ N : ℕ, PadicMatDvd O p N (X - Y)) : X = Y := by
  ext i j
  apply sub_eq_zero.mp
  apply (padicCoordEquiv O p).injective
  funext k
  simp only [map_zero, Pi.zero_apply]
  exact eq_zero_of_forall_pow_dvd_padicInt (padicCoordEquiv O p (X i j - Y i j) k) fun N => by
    have hN := (padicMatDvd_iff_coord O p N (X - Y)).mp (h N) i j k
    simpa [Matrix.sub_apply] using hN

/-- Limit of a power series `∑_{n ≥ 0} (a n * p^n) • M^n` in `Mat_3(PadicOrder O p)`,
together with the mod-`p^N` tail bound. -/
private lemma exists_padic_power_series_limit {g : ℕ} (O : RosatiEndOrder g) (p : ℕ) [Fact p.Prime]
    (a : ℕ → ℤ_[p]) (M : Matrix (Fin 3) (Fin 3) (PadicOrder O p)) :
    ∃ L : Matrix (Fin 3) (Fin 3) (PadicOrder O p),
      ∀ N : ℕ, PadicMatDvd O p N
        (L - ∑ n ∈ Finset.range N, (a n * (p : ℤ_[p]) ^ n) • M ^ n) := by
  let S : ℕ → Matrix (Fin 3) (Fin 3) (PadicOrder O p) :=
    fun N => ∑ n ∈ Finset.range N, (a n * (p : ℤ_[p]) ^ n) • M ^ n
  have hstep : ∀ i j k n,
      ‖padicCoordEquiv O p (S (n + 1) i j) k - padicCoordEquiv O p (S n i j) k‖ ≤
        ((p : ℝ)⁻¹) ^ n := by
    intro i j k n
    have hdiff : S (n + 1) - S n = (a n * (p : ℤ_[p]) ^ n) • M ^ n := by
      dsimp only [S]
      rw [Finset.sum_range_succ, add_sub_cancel_left]
    have hcoord : padicCoordEquiv O p (S (n + 1) i j) k - padicCoordEquiv O p (S n i j) k =
        (p : ℤ_[p]) ^ n * (a n * padicCoordEquiv O p ((M ^ n) i j) k) := by
      rw [← Pi.sub_apply, ← map_sub, ← Matrix.sub_apply, hdiff, Matrix.smul_apply, map_smul,
        Pi.smul_apply, smul_eq_mul]
      ring
    rw [hcoord, norm_mul]
    have h1 : ‖(p : ℤ_[p]) ^ n‖ = ((p : ℝ)⁻¹) ^ n := by
      rw [PadicInt.norm_p_pow, zpow_neg, zpow_natCast, inv_pow]
    have h2 : ‖a n * padicCoordEquiv O p ((M ^ n) i j) k‖ ≤ 1 := PadicInt.norm_le_one _
    calc ‖(p : ℤ_[p]) ^ n‖ * ‖a n * padicCoordEquiv O p ((M ^ n) i j) k‖
        ≤ ((p : ℝ)⁻¹) ^ n * 1 := by
          rw [h1]
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((p : ℝ)⁻¹) ^ n := mul_one _
  have hlim_coord : ∀ i j k, ∃ l : ℤ_[p],
      Filter.Tendsto (fun N => padicCoordEquiv O p (S N i j) k) Filter.atTop (nhds l) := by
    intro i j k
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by
      have : 1 < p := (Fact.out : p.Prime).one_lt
      exact_mod_cast this
    have hcauchy : CauchySeq (fun N => padicCoordEquiv O p (S N i j) k) := by
      refine cauchySeq_of_le_geometric ((p : ℝ)⁻¹) 1 (inv_lt_one_of_one_lt₀ hp_gt1) ?_
      intro n
      rw [dist_comm, dist_eq_norm, one_mul]
      exact hstep i j k n
    exact cauchySeq_tendsto_of_complete hcauchy
  choose lim hlim using hlim_coord
  let L : Matrix (Fin 3) (Fin 3) (PadicOrder O p) :=
    Matrix.of fun i j => (padicCoordEquiv O p).symm (fun k => lim i j k)
  refine ⟨L, ?_⟩
  intro N
  rw [padicMatDvd_iff_coord]
  intro i j k
  rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  have hsub_tend : Filter.Tendsto
      (fun m => padicCoordEquiv O p (S m i j) k - padicCoordEquiv O p (S N i j) k)
      Filter.atTop (nhds (lim i j k - padicCoordEquiv O p (S N i j) k)) :=
    (hlim i j k).sub tendsto_const_nhds
  have hnorm_tend : Filter.Tendsto
      (fun m => ‖padicCoordEquiv O p (S m i j) k - padicCoordEquiv O p (S N i j) k‖)
      Filter.atTop (nhds ‖lim i j k - padicCoordEquiv O p (S N i j) k‖) :=
    hsub_tend.norm
  have hev : ∀ m ≥ N,
      ‖padicCoordEquiv O p (S m i j) k - padicCoordEquiv O p (S N i j) k‖ ≤
        (p : ℝ) ^ (-(N : ℤ)) := by
    intro m hm
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
    have hdiff : S m - S N = ∑ n ∈ Finset.Ico N m, (a n * (p : ℤ_[p]) ^ n) • M ^ n := by
      dsimp only [S]
      have hsplit : Finset.range m = Finset.range N ∪ Finset.Ico N m := by
        ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range N) (Finset.Ico N m) := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
        omega
      rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
    rw [← Pi.sub_apply, ← map_sub, ← Matrix.sub_apply, hdiff, Matrix.sum_apply, map_sum,
      Finset.sum_apply]
    refine Finset.dvd_sum fun n hn => ?_
    have hnN : N ≤ n := (Finset.mem_Ico.mp hn).1
    simp only [Matrix.smul_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ_[p]) hnN) _) _
  have hle : ‖lim i j k - padicCoordEquiv O p (S N i j) k‖ ≤ (p : ℝ) ^ (-(N : ℤ)) :=
    le_of_tendsto hnorm_tend (Filter.eventually_atTop.mpr ⟨N, hev⟩)
  simpa [L, Matrix.sub_apply, map_sub, Pi.sub_apply] using hle

/-- Cauchy product modulo `p^N` for two power-series partial sums in `M`. -/
private lemma partialSum_mul_sub_dvd {g : ℕ} (O : RosatiEndOrder g) (p : ℕ) [Fact p.Prime]
    (a b : ℕ → ℤ_[p]) (M : Matrix (Fin 3) (Fin 3) (PadicOrder O p)) (N : ℕ) :
    PadicMatDvd O p N
      ((∑ i ∈ Finset.range N, (a i * (p : ℤ_[p]) ^ i) • M ^ i) *
        (∑ j ∈ Finset.range N, (b j * (p : ℤ_[p]) ^ j) • M ^ j) -
        ∑ k ∈ Finset.range N,
          ((∑ i ∈ Finset.range (k + 1), a i * b (k - i)) * (p : ℤ_[p]) ^ k) • M ^ k) := by
  have hexp :
      (∑ i ∈ Finset.range N, (a i * (p : ℤ_[p]) ^ i) • M ^ i) *
        (∑ j ∈ Finset.range N, (b j * (p : ℤ_[p]) ^ j) • M ^ j) =
      ∑ x ∈ Finset.range N ×ˢ Finset.range N,
        ((a x.1 * b x.2) * (p : ℤ_[p]) ^ (x.1 + x.2)) • M ^ (x.1 + x.2) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [padicMat_smul_mul, ← pow_add]
    congr 1
    rw [pow_add]
    ring
  have hdiag :
      ∑ k ∈ Finset.range N,
        ((∑ i ∈ Finset.range (k + 1), a i * b (k - i)) * (p : ℤ_[p]) ^ k) • M ^ k =
      ∑ x ∈ (Finset.range N ×ˢ Finset.range N).filter (fun x => x.1 + x.2 < N),
        ((a x.1 * b x.2) * (p : ℤ_[p]) ^ (x.1 + x.2)) • M ^ (x.1 + x.2) := by
    have h1 : ∀ k ∈ Finset.range N,
        ((∑ i ∈ Finset.range (k + 1), a i * b (k - i)) * (p : ℤ_[p]) ^ k) • M ^ k =
        ∑ i ∈ Finset.range (k + 1), ((a i * b (k - i)) * (p : ℤ_[p]) ^ k) • M ^ k := by
      intro k _
      rw [Finset.sum_mul, Finset.sum_smul]
    rw [Finset.sum_congr rfl h1, Finset.sum_sigma']
    refine Finset.sum_nbij (fun s => (s.2, s.1 - s.2)) ?_ ?_ ?_ ?_
    · intro ⟨k, i⟩ hs
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_product] at hs ⊢
      omega
    · intro ⟨k₁, i₁⟩ h₁ ⟨k₂, i₂⟩ h₂ heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at h₁ h₂
      simp only [Prod.mk.injEq] at heq
      have hi : i₁ = i₂ := heq.1
      have hk : k₁ = k₂ := by omega
      subst hi hk; rfl
    · intro ⟨i, j⟩ hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
      refine ⟨⟨i + j, i⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
        omega
      · exact Prod.ext rfl (Nat.add_sub_cancel_left i j)
    · intro ⟨k, i⟩ hs
      simp only [Finset.mem_sigma, Finset.mem_range] at hs
      have hadd : i + (k - i) = k := by omega
      dsimp only
      rw [hadd]
  rw [hexp, hdiag]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.range N ×ˢ Finset.range N) (fun x => x.1 + x.2 < N)
    (fun x => ((a x.1 * b x.2) * (p : ℤ_[p]) ^ (x.1 + x.2)) • M ^ (x.1 + x.2))
  rw [← hsplit, add_sub_cancel_left]
  refine ⟨∑ x ∈ (Finset.range N ×ˢ Finset.range N).filter (fun x => ¬ x.1 + x.2 < N),
    ((a x.1 * b x.2) * (p : ℤ_[p]) ^ (x.1 + x.2 - N)) • M ^ (x.1 + x.2), ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hge : N ≤ x.1 + x.2 := by
    have := (Finset.mem_filter.mp hx).2
    omega
  rw [smul_smul]
  congr 1
  have hpow : (p : ℤ_[p]) ^ N * (p : ℤ_[p]) ^ (x.1 + x.2 - N) = (p : ℤ_[p]) ^ (x.1 + x.2) := by
    rw [← pow_add, Nat.add_sub_of_le hge]
  calc (a x.1 * b x.2) * (p : ℤ_[p]) ^ (x.1 + x.2)
      = (a x.1 * b x.2) * ((p : ℤ_[p]) ^ N * (p : ℤ_[p]) ^ (x.1 + x.2 - N)) := by rw [hpow]
    _ = (p : ℤ_[p]) ^ N * ((a x.1 * b x.2) * (p : ℤ_[p]) ^ (x.1 + x.2 - N)) := by ring

private lemma matStarQ_one {g : ℕ} (O : RosatiEndOrder g) :
    matStarQ O (1 : Matrix (Fin 3) (Fin 3) (RatAlg O)) = 1 := by
  ext i j
  simp only [matStarQ, Matrix.of_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte]
    have h1 : (1 : RatAlg O) = toQ O 1 := (map_one (toQ O)).symm
    rw [h1, starQ_toQ, O.star_one]
  · simp [h, Ne.symm h]

private lemma matStarPadic_one {g : ℕ} (O : RosatiEndOrder g) (p : ℕ) [Fact p.Prime] :
    matStarPadic O p (1 : Matrix (Fin 3) (Fin 3) (PadicOrder O p)) = 1 := by
  ext i j
  simp only [matStarPadic, Matrix.of_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte]
    have h1 : (1 : PadicOrder O p) = toPadic O p 1 := (map_one (toPadic O p)).symm
    rw [h1, starPadic_toPadic, O.star_one]
  · simp [h, Ne.symm h]

/-- Odd-prime `p`-adic square root: for any self-adjoint `M ∈ Mat_3(ℤ_p ⊗_ℤ E)` and odd prime `p`,
there exists a self-adjoint unit `Y` with `Y^2 = 1 + p • M`. -/
private lemma exists_padic_selfAdj_sqrt {g : ℕ} (O : RosatiEndOrder g)
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (M : Matrix (Fin 3) (Fin 3) (PadicOrder O p))
    (hM : matStarPadic O p M = M) :
    ∃ Y : (Matrix (Fin 3) (Fin 3) (PadicOrder O p))ˣ,
      matStarPadic O p Y.val = Y.val ∧
      Y.val * Y.val = 1 + (p : ℤ_[p]) • M := by
  rcases isUnit_two_padicInt p hp2 with ⟨u2, hu2⟩
  let twoInv : ℤ_[p] := (u2⁻¹ : ℤ_[p]ˣ).val
  have h2 : (2 : ℤ_[p]) * twoInv = 1 := by
    dsimp only [twoInv]
    rw [← hu2, Units.mul_inv]
  let c := sqrtCoeff twoInv
  let d := sqrtInvCoeff twoInv
  rcases exists_padic_power_series_limit O p c M with ⟨Y, hY⟩
  rcases exists_padic_power_series_limit O p d M with ⟨Yinv, hYinv⟩
  let S : ℕ → Matrix (Fin 3) (Fin 3) (PadicOrder O p) :=
    fun N => ∑ n ∈ Finset.range N, (c n * (p : ℤ_[p]) ^ n) • M ^ n
  let T : ℕ → Matrix (Fin 3) (Fin 3) (PadicOrder O p) :=
    fun N => ∑ n ∈ Finset.range N, (d n * (p : ℤ_[p]) ^ n) • M ^ n
  have hmul_dvd : ∀ {A B A' B' : Matrix (Fin 3) (Fin 3) (PadicOrder O p)} {N : ℕ},
      PadicMatDvd O p N (A - A') → PadicMatDvd O p N (B - B') →
      PadicMatDvd O p N (A * B - A' * B') := by
    rintro A B A' B' N ⟨ZA, hZA⟩ ⟨ZB, hZB⟩
    refine ⟨ZA * B + A' * ZB, ?_⟩
    have hsplit : A * B - A' * B' = (A - A') * B + A' * (B - B') := by
      rw [sub_mul, mul_sub]; abel
    rw [hsplit, hZA, hZB, padicMat_smul_mul_left, padicMat_mul_smul_right, smul_add]
  have hadd_dvd : ∀ {A B : Matrix (Fin 3) (Fin 3) (PadicOrder O p)} {N : ℕ},
      PadicMatDvd O p N A → PadicMatDvd O p N B → PadicMatDvd O p N (A + B) := by
    rintro A B N ⟨ZA, hZA⟩ ⟨ZB, hZB⟩
    exact ⟨ZA + ZB, by rw [hZA, hZB, smul_add]⟩
  have hsq : Y * Y = 1 + (p : ℤ_[p]) • M := by
    apply padicMat_eq_of_forall_dvd O p
    intro N
    have hN2 : PadicMatDvd O p (N + 2) (Y * Y - (1 + (p : ℤ_[p]) • M)) := by
      have h1 : PadicMatDvd O p (N + 2) (Y * Y - S (N + 2) * S (N + 2)) :=
        hmul_dvd (hY (N + 2)) (hY (N + 2))
      have h2' : PadicMatDvd O p (N + 2)
          (S (N + 2) * S (N + 2) -
            ∑ k ∈ Finset.range (N + 2),
              ((∑ i ∈ Finset.range (k + 1), c i * c (k - i)) * (p : ℤ_[p]) ^ k) • M ^ k) :=
        partialSum_mul_sub_dvd O p c c M (N + 2)
      have hsum : ∑ k ∈ Finset.range (N + 2),
          ((∑ i ∈ Finset.range (k + 1), c i * c (k - i)) * (p : ℤ_[p]) ^ k) • M ^ k =
          1 + (p : ℤ_[p]) • M := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hrest : ∑ k ∈ Finset.range N,
            ((∑ i ∈ Finset.range (k + 1 + 1 + 1), c i * c (k + 1 + 1 - i)) *
              (p : ℤ_[p]) ^ (k + 1 + 1)) • M ^ (k + 1 + 1) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          have hc := sqrtCoeff_cauchy h2 (k + 2)
          simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
            Nat.reduceEqDiff] at hc
          change ((∑ i ∈ Finset.range (k + 2 + 1), sqrtCoeff twoInv i * sqrtCoeff twoInv (k + 2 - i)) *
            (p : ℤ_[p]) ^ (k + 2)) • M ^ (k + 2) = 0
          rw [hc, zero_mul, zero_smul]
        have h0 : ∑ i ∈ Finset.range 1, c i * c (0 - i) = 1 := by
          simpa [c] using sqrtCoeff_cauchy h2 0
        have h1' : ∑ i ∈ Finset.range 2, c i * c (1 - i) = 1 := by
          simpa [c] using sqrtCoeff_cauchy h2 1
        rw [hrest, zero_add]
        have h0' : ((∑ i ∈ Finset.range 1, c i * c (0 - i)) * (p : ℤ_[p]) ^ 0) • M ^ 0 = 1 := by
          rw [h0, pow_zero, pow_zero, mul_one, one_smul]
        have h1'' : ((∑ i ∈ Finset.range 2, c i * c (1 - i)) * (p : ℤ_[p]) ^ 1) • M ^ 1 =
            (p : ℤ_[p]) • M := by
          rw [h1', pow_one, pow_one, one_mul]
        rw [h0', h1'']
        abel
      rw [hsum] at h2'
      have hcomb := hadd_dvd h1 h2'
      simpa [sub_add_sub_cancel] using hcomb
    rcases hN2 with ⟨Z, hZ⟩
    refine ⟨((p : ℤ_[p]) ^ 2) • Z, ?_⟩
    rw [hZ, smul_smul, ← pow_add]
  have hsum_cd : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1),
      ((∑ i ∈ Finset.range (k + 1), c i * d (k - i)) * (p : ℤ_[p]) ^ k) • M ^ k = 1 := by
    intro N
    rw [Finset.sum_range_succ']
    have hrest : ∑ k ∈ Finset.range N,
        ((∑ i ∈ Finset.range (k + 1 + 1), c i * d (k + 1 - i)) *
          (p : ℤ_[p]) ^ (k + 1)) • M ^ (k + 1) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hc := sqrtInvCoeff_cauchy twoInv (k + 1)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hc
      change ((∑ i ∈ Finset.range (k + 1 + 1), sqrtCoeff twoInv i * sqrtInvCoeff twoInv (k + 1 - i)) *
        (p : ℤ_[p]) ^ (k + 1)) • M ^ (k + 1) = 0
      rw [hc, zero_mul, zero_smul]
    have h0 : ∑ i ∈ Finset.range 1, c i * d (0 - i) = 1 := by
      simpa [c, d] using sqrtInvCoeff_cauchy twoInv 0
    rw [hrest, zero_add, h0]
    simp
  have hmul_inv : Y * Yinv = 1 := by
    apply padicMat_eq_of_forall_dvd O p
    intro N
    have hN1 : PadicMatDvd O p (N + 1) (Y * Yinv - 1) := by
      have h1 : PadicMatDvd O p (N + 1) (Y * Yinv - S (N + 1) * T (N + 1)) :=
        hmul_dvd (hY (N + 1)) (hYinv (N + 1))
      have h2' : PadicMatDvd O p (N + 1)
          (S (N + 1) * T (N + 1) -
            ∑ k ∈ Finset.range (N + 1),
              ((∑ i ∈ Finset.range (k + 1), c i * d (k - i)) * (p : ℤ_[p]) ^ k) • M ^ k) :=
        partialSum_mul_sub_dvd O p c d M (N + 1)
      rw [hsum_cd N] at h2'
      have hcomb := hadd_dvd h1 h2'
      simpa [sub_add_sub_cancel] using hcomb
    rcases hN1 with ⟨Z, hZ⟩
    refine ⟨(p : ℤ_[p]) • Z, ?_⟩
    rw [hZ, smul_smul, pow_succ]
  have hinv_mul : Yinv * Y = 1 := by
    apply padicMat_eq_of_forall_dvd O p
    intro N
    have hN1 : PadicMatDvd O p (N + 1) (Yinv * Y - 1) := by
      have h1 : PadicMatDvd O p (N + 1) (Yinv * Y - T (N + 1) * S (N + 1)) :=
        hmul_dvd (hYinv (N + 1)) (hY (N + 1))
      have hcomm : T (N + 1) * S (N + 1) = S (N + 1) * T (N + 1) := by
        dsimp only [S, T]
        rw [Finset.sum_mul, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [padicMat_smul_mul, padicMat_smul_mul, ← pow_add, ← pow_add, add_comm j i, mul_comm]
      rw [hcomm] at h1
      have h2' : PadicMatDvd O p (N + 1)
          (S (N + 1) * T (N + 1) -
            ∑ k ∈ Finset.range (N + 1),
              ((∑ i ∈ Finset.range (k + 1), c i * d (k - i)) * (p : ℤ_[p]) ^ k) • M ^ k) :=
        partialSum_mul_sub_dvd O p c d M (N + 1)
      rw [hsum_cd N] at h2'
      have hcomb := hadd_dvd h1 h2'
      simpa [sub_add_sub_cancel] using hcomb
    rcases hN1 with ⟨Z, hZ⟩
    refine ⟨(p : ℤ_[p]) • Z, ?_⟩
    rw [hZ, smul_smul, pow_succ]
  have hstar_pow : ∀ n : ℕ, matStarPadic O p (M ^ n) = M ^ n := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact matStarPadic_one O p
    | succ n ih => rw [pow_succ, matStarPadic_mul, hM, ih, ← pow_succ', pow_succ]
  have hstar_smul : ∀ (a : ℤ_[p]) (X : Matrix (Fin 3) (Fin 3) (PadicOrder O p)),
      matStarPadic O p (a • X) = a • matStarPadic O p X := by
    intro a X
    ext i j
    simp only [matStarPadic, Matrix.of_apply, Matrix.smul_apply]
    induction (X j i) using TensorProduct.inductionOn with
    | tmul q e =>
      rw [TensorProduct.smul_tmul', smul_eq_mul, starPadic_tmul, starPadic_tmul,
        TensorProduct.smul_tmul', smul_eq_mul]
    | add x₁ x₂ hx₁ hx₂ =>
      simp only [smul_add, map_add, hx₁, hx₂]
  have hstar_sum : ∀ N : ℕ, matStarPadic O p (S N) = S N := by
    intro N
    dsimp only [S]
    ext i j
    simp only [matStarPadic, Matrix.of_apply, Matrix.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have h := congr_fun (congr_fun (hstar_smul (c n * (p : ℤ_[p]) ^ n) (M ^ n)) i) j
    rw [hstar_pow n] at h
    exact h
  have hstar_Y : matStarPadic O p Y = Y := by
    apply padicMat_eq_of_forall_dvd O p
    intro N
    rcases hY N with ⟨Z, hZ⟩
    have hstar_sub : matStarPadic O p (Y - S N) = matStarPadic O p Y - S N := by
      ext i j
      simp only [matStarPadic, Matrix.of_apply, Matrix.sub_apply, map_sub]
      congr 1
      exact congr_fun (congr_fun (hstar_sum N) i) j
    have h1 : matStarPadic O p Y - S N = ((p : ℤ_[p]) ^ N) • matStarPadic O p Z := by
      rw [← hstar_sub, hZ, hstar_smul]
    have h2 : matStarPadic O p Y - Y = (matStarPadic O p Y - S N) - (Y - S N) := by abel
    refine ⟨matStarPadic O p Z - Z, ?_⟩
    rw [h2, h1, hZ, smul_sub]
  exact ⟨⟨Y, Yinv, hmul_inv, hinv_mul⟩, hstar_Y, hsq⟩

/-! ## Part 3: Algebraic Matrix Helpers for Proposition 3.2 -/

private lemma ratOrder_smul_mul {g : ℕ} {O : RosatiEndOrder g}
    (a b : ℚ) (x y : RatAlg O) :
    (a • x) * (b • y) = (a * b) • (x * y) := by
  induction x using TensorProduct.inductionOn with
  | tmul q₁ e₁ =>
    induction y using TensorProduct.inductionOn with
    | tmul q₂ e₂ =>
      simp only [TensorProduct.smul_tmul', smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul]
      congr 1; ring
    | add y₁ y₂ hy₁ hy₂ => simp only [smul_add, mul_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => simp only [smul_add, add_mul, hx₁, hx₂]

private lemma ratMat_smul_mul_left {g : ℕ} {O : RosatiEndOrder g}
    (a : ℚ) (A B : Matrix (Fin 3) (Fin 3) (RatAlg O)) :
    (a • A) * B = a • (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => by simpa using ratOrder_smul_mul a 1 (A i k) (B k j)

private lemma ratMat_mul_smul_right {g : ℕ} {O : RosatiEndOrder g}
    (b : ℚ) (A B : Matrix (Fin 3) (Fin 3) (RatAlg O)) :
    A * (b • B) = b • (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => by simpa using ratOrder_smul_mul 1 b (A i k) (B k j)

private lemma matStar_matIntToE {g : ℕ} (O : RosatiEndOrder g) (A : Matrix (Fin 3) (Fin 3) ℤ) :
    matStar O (matIntToE O A) = matIntToE O Aᵀ := by
  ext i j
  simp only [matStar, matIntToE, RingHom.mapMatrix_apply, Matrix.of_apply, Matrix.map_apply,
    Matrix.transpose_apply, Int.coe_castRingHom]
  have h1 : ((A j i : ℤ) : O.E) = (A j i : ℤ) • (1 : O.E) := by simp
  rw [h1]
  change O.starLinearMap ((A j i : ℤ) • (1 : O.E)) = (A j i : ℤ) • (1 : O.E)
  rw [map_zsmul]
  change (A j i : ℤ) • O.star 1 = (A j i : ℤ) • 1
  rw [O.star_one]

private def matVinv {g : ℕ} (O : RosatiEndOrder g) (z : O.E) (k : ℤ) :
    Matrix (Fin 3) (Fin 3) O.E :=
  ![![1, 0, 0], ![-z, 1, 0], ![k • (O.star z * z), -(2 * k) • O.star z, 1]]

private lemma matV_inv {g : ℕ} (O : RosatiEndOrder g) (z : O.E) (k : ℤ) :
    matV O z k * matVinv O z k = 1 ∧ matVinv O z k * matV O z k = 1 := by
  constructor
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> (simp [matV, matVinv]; try noncomm_ring)
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> (simp [matV, matVinv]; try noncomm_ring)

private lemma matStar_V_J_V {g : ℕ} (O : RosatiEndOrder g) (z : O.E) (B u k : ℤ) :
    matStar O (matV O z k) * matIntToE O (matJ B u) * matV O z k =
      matIntToE O (matJ B u) +
        (2 * B * k + u) • Matrix.of ![![O.star z * z, O.star z, 0], ![z, 0, 0], ![0, 0, 0]] := by
  have hstar_k : ∀ (c : ℤ) (x : O.E), O.star (c • x) = c • O.star x := fun c x =>
    map_zsmul O.starLinearMap c x
  have hstar_int : ∀ c : ℤ, O.star (c : O.E) = (c : O.E) := fun c => by
    rw [← zsmul_one, hstar_k, O.star_one, zsmul_one]
  have hstar2 : O.star (2 : O.E) = 2 := by simpa using hstar_int 2
  have hc : ∀ (c : ℤ) (x : O.E), x * (c : O.E) = (c : O.E) * x := fun c x =>
    (Int.cast_comm c x).symm
  have hc2 : ∀ x : O.E, x * (2 : O.E) = (2 : O.E) * x := fun x => by simpa using hc 2 x
  have hBk : (B : O.E) * (k : O.E) = (k : O.E) * (B : O.E) := Int.cast_comm B (k : O.E)
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply,
    Matrix.of_apply, matStar, matIntToE, RingHom.mapMatrix_apply, Matrix.map_apply,
    Int.coe_castRingHom]
  fin_cases i <;> fin_cases j <;>
    simp [matV, matJ, O.star_one, O.star_zero, O.star_mul, hstar_int, hstar2, O.star_star,
      zsmul_eq_mul]
  · rw [hc k (O.star z * z), mul_assoc (k : O.E), hc B (O.star z * z), ← mul_assoc (k : O.E),
      ← hBk, hc u (O.star z), mul_assoc (u : O.E)]
    noncomm_ring
  · rw [hc u (O.star z), ← mul_assoc (B : O.E), ← mul_assoc (B : O.E), hc2 (B : O.E)]
    noncomm_ring
  · rw [hc2 (k : O.E), ← mul_assoc z, hc2 z, mul_assoc 2, hc k z, mul_assoc 2, mul_assoc (k : O.E),
      hc B z, ← mul_assoc (k : O.E), ← hBk]
    noncomm_ring

private lemma Vinv_Jinv_VinvStar {g : ℕ} (O : RosatiEndOrder g) (z : O.E)
    (Binv uinv k : ℤ) :
    matVinv O z k * matIntToE O (matJ Binv uinv) * matStar O (matVinv O z k) =
      matIntToE O (matJ Binv uinv) +
        (Binv + 2 * k * uinv) •
          Matrix.of ![![0, 0, 0], ![0, 0, -z], ![0, -O.star z, (2 * k) • (O.star z * z)]] := by
  have hstar_k : ∀ (c : ℤ) (x : O.E), O.star (c • x) = c • O.star x := fun c x =>
    map_zsmul O.starLinearMap c x
  have hstar_int : ∀ c : ℤ, O.star (c : O.E) = (c : O.E) := fun c => by
    rw [← zsmul_one, hstar_k, O.star_one, zsmul_one]
  have hstar2 : O.star (2 : O.E) = 2 := by simpa using hstar_int 2
  have hc : ∀ (c : ℤ) (x : O.E), x * (c : O.E) = (c : O.E) * x := fun c x =>
    (Int.cast_comm c x).symm
  have hc2 : ∀ x : O.E, x * (2 : O.E) = (2 : O.E) * x := fun x => by simpa using hc 2 x
  have huk : (uinv : O.E) * (k : O.E) = (k : O.E) * (uinv : O.E) := Int.cast_comm uinv (k : O.E)
  have hBk : (Binv : O.E) * (k : O.E) = (k : O.E) * (Binv : O.E) := Int.cast_comm Binv (k : O.E)
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply,
    Matrix.of_apply, matStar, matIntToE, RingHom.mapMatrix_apply, Matrix.map_apply,
    Int.coe_castRingHom]
  fin_cases i <;> fin_cases j <;>
    simp [matVinv, matJ, O.star_one, O.star_zero, O.star_neg, O.star_mul, hstar_int, hstar2,
      O.star_star, zsmul_eq_mul]
  · rw [hc Binv z, hc2 (k : O.E), ← mul_assoc z, hc2 z, mul_assoc 2, hc k z,
      ← mul_assoc (uinv : O.E), hc2 (uinv : O.E), mul_assoc 2, ← mul_assoc (uinv : O.E), huk]
    noncomm_ring
  · rw [mul_assoc (2 * (k : O.E)), hc uinv (O.star z)]
    noncomm_ring
  · have ht1 : (Binv : O.E) * (O.star z * z * (k : O.E)) = (Binv : O.E) * ((k : O.E) * (O.star z * z)) := by
      rw [hc k]
    have ht3 : (k : O.E) * (O.star z * z) * (Binv : O.E) = (Binv : O.E) * ((k : O.E) * (O.star z * z)) := by
      rw [mul_assoc, hc Binv, ← mul_assoc, ← hBk, mul_assoc]
    have ht2 : 2 * (k : O.E) * O.star z * (uinv : O.E) * (z * ((k : O.E) * 2)) =
        2 * (k : O.E) * (uinv : O.E) * (2 * (k : O.E) * (O.star z * z)) := by
      calc 2 * (k : O.E) * O.star z * (uinv : O.E) * (z * ((k : O.E) * 2))
          = 2 * (k : O.E) * (O.star z * (uinv : O.E)) * (z * (2 * (k : O.E))) := by
              rw [hc2 (k : O.E)]; simp only [mul_assoc]
        _ = 2 * (k : O.E) * ((uinv : O.E) * O.star z) * (2 * (k : O.E) * z) := by
              rw [hc uinv (O.star z), ← mul_assoc z, hc2 z, mul_assoc 2 z, hc k z, ← mul_assoc 2,
                mul_assoc (2 * (k : O.E))]
        _ = 2 * (k : O.E) * (uinv : O.E) * ((O.star z * 2) * (k : O.E) * z) := by
              simp only [mul_assoc]
        _ = 2 * (k : O.E) * (uinv : O.E) * (2 * (O.star z * (k : O.E)) * z) := by
              rw [hc2 (O.star z)]; simp only [mul_assoc]
        _ = 2 * (k : O.E) * (uinv : O.E) * (2 * (k : O.E) * (O.star z * z)) := by
              rw [hc k (O.star z)]; simp only [mul_assoc]
    rw [ht1, ht2, ht3, add_mul, ← mul_assoc (Binv : O.E) (2 * (k : O.E)), ← mul_assoc (Binv : O.E) 2,
      hc2 (Binv : O.E)]
    noncomm_ring

private lemma matRatToQ_intCast {g : ℕ} (O : RosatiEndOrder g) (A : Matrix (Fin 3) (Fin 3) ℤ) :
    matRatToQ O (A.map (Int.castRingHom ℚ)) = matToQ O (matIntToE O A) := by
  ext i j
  simp only [matRatToQ, matToQ, matIntToE, RingHom.mapMatrix_apply, Matrix.map_apply,
    Int.coe_castRingHom]
  change (A i j : ℚ) ⊗ₜ[ℤ] (1 : O.E) = (1 : ℚ) ⊗ₜ[ℤ] ((A i j : ℤ) : O.E)
  rw [← zsmul_one (A i j), TensorProduct.smul_tmul, zsmul_one]

private lemma matIntToE_zsmul {g : ℕ} (O : RosatiEndOrder g) (c : ℤ) (A : Matrix (Fin 3) (Fin 3) ℤ) :
    matIntToE O (c • A) = c • matIntToE O A := by
  ext i j
  change ((c * A i j : ℤ) : O.E) = c • ((A i j : ℤ) : O.E)
  rw [Int.cast_mul, zsmul_eq_mul]

private lemma matStarQ_matRatToQ_diag {g : ℕ} (O : RosatiEndOrder g) (d : Fin 3 → ℚ) :
    matStarQ O (matRatToQ O (Matrix.diagonal d)) = matRatToQ O (Matrix.diagonal d) := by
  ext i j
  simp only [matStarQ, matRatToQ, RingHom.mapMatrix_apply, Matrix.of_apply, Matrix.map_apply,
    Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte, Algebra.TensorProduct.includeLeftRingHom_apply]
    rw [starQ_tmul, O.star_one]
  · simp [h, Ne.symm h]

/-- Modular helper: diagonal conjugation `d * matToQ Z * d` for a rational diagonal matrix `d`. -/
private lemma diag_conj_matToQ {g : ℕ} (O : RosatiEndOrder g) (d : Fin 3 → ℚ)
    (Z : Matrix (Fin 3) (Fin 3) O.E) (i j : Fin 3) :
    (matRatToQ O (Matrix.diagonal d) * matToQ O Z * matRatToQ O (Matrix.diagonal d)) i j =
      (d i * d j) • toQ O (Z i j) := by
  have hdiag : ∀ l : Fin 3, (matRatToQ O (Matrix.diagonal d)) l l = (d l) ⊗ₜ[ℤ] (1 : O.E) :=
    fun l => by simp [matRatToQ, Algebra.TensorProduct.includeLeftRingHom_apply]
  have hoff : ∀ l₁ l₂ : Fin 3, l₁ ≠ l₂ → (matRatToQ O (Matrix.diagonal d)) l₁ l₂ = 0 :=
    fun l₁ l₂ hne => by simp [matRatToQ, Matrix.diagonal_apply_ne _ hne]
  simp only [Matrix.mul_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · rw [hdiag i, hdiag j]
      change (d i ⊗ₜ[ℤ] (1 : O.E)) * ((1 : ℚ) ⊗ₜ[ℤ] Z i j) * (d j ⊗ₜ[ℤ] (1 : O.E)) =
        (d i * d j) • ((1 : ℚ) ⊗ₜ[ℤ] Z i j)
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, TensorProduct.smul_tmul',
        smul_eq_mul]
    · intro l _ hli; rw [hoff i l hli.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  · intro l _ hlj; rw [hoff l j hlj, mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Modular helper: `Hmat` is a unit in `Mat_3(E)` when `1 < m`. -/
private lemma construct_Hm_isUnit {g : ℕ} (O : RosatiEndOrder g) (z : O.E)
    (m : ℕ) (hm_gt1 : 1 < m) (W : Matrix (Fin 3) (Fin 3) ℤ) (B u k : ℤ)
    (hWdet : W.det = 1)
    (hB : Nat.Coprime B.natAbs m) (hu : Nat.Coprime u.natAbs m)
    (hWJ : ∀ i j : Fin 3, ((m ^ 3 : ℕ) : ℤ) ∣ ((Wᵀ * W) i j - matJ B u i j))
    (hk : ((m ^ 3 : ℕ) : ℤ) ∣ (2 * B * k + u))
    (Tm_unit : (Matrix (Fin 3) (Fin 3) (RatAlg O))ˣ)
    (hTminv : Tm_unit⁻¹.val =
      matRatToQ O (Matrix.diagonal ![(m : ℚ), 1, (m : ℚ)⁻¹]) *
        matToQ O (matVinv O z k * matIntToE O W.adjugate))
    (Hmat : Matrix (Fin 3) (Fin 3) O.E)
    (hH_fac : matToQ O Hmat = matStarQ O Tm_unit.val * Tm_unit.val) :
    IsUnit Hmat := by
  have hm_ne0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let Winv : Matrix (Fin 3) (Fin 3) ℤ := W.adjugate
  have hW_mul_inv : W * Winv = 1 := by dsimp only [Winv]; rw [Matrix.mul_adjugate, hWdet, one_smul]
  have hWinv_mul : Winv * W = 1 := by dsimp only [Winv]; rw [Matrix.adjugate_mul, hWdet, one_smul]
  have hcopB3 : IsCoprime B ((m ^ 3 : ℕ) : ℤ) := by
    have h1 : IsCoprime B (m : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hB)
    have h3 : IsCoprime B ((m : ℤ) ^ 3) := h1.pow_right
    simpa using h3
  have hcopu3 : IsCoprime u ((m ^ 3 : ℕ) : ℤ) := by
    have h1 : IsCoprime u (m : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hu)
    have h3 : IsCoprime u ((m : ℤ) ^ 3) := h1.pow_right
    simpa using h3
  rcases hcopB3 with ⟨Binv, yB, hBinv⟩
  rcases hcopu3 with ⟨uinv, yu, huinv⟩
  rcases hk with ⟨qk, hqk⟩
  have hJJinv : ∀ i j : Fin 3,
      ((m ^ 3 : ℕ) : ℤ) ∣ ((matJ B u * matJ Binv uinv - 1) i j) := by
    intro i j
    rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [matJ]
    · exact ⟨-yB, by push_cast at hBinv ⊢; linear_combination hBinv⟩
    · exact ⟨-yu, by push_cast at huinv ⊢; linear_combination huinv⟩
    · exact ⟨-yB, by push_cast at hBinv ⊢; linear_combination hBinv⟩
  have hWinvGram_dvd : ∀ i j : Fin 3,
      ((m ^ 3 : ℕ) : ℤ) ∣ ((Winv * Winvᵀ - matJ Binv uinv) i j) := by
    intro i j
    have hid : Winv * Winvᵀ - matJ Binv uinv =
        -(Winv * Winvᵀ) * ((Wᵀ * W - matJ B u) * matJ Binv uinv + (matJ B u * matJ Binv uinv - 1)) := by
      have h1 : (Winv * Winvᵀ) * (Wᵀ * W) = 1 := by
        calc (Winv * Winvᵀ) * (Wᵀ * W)
            = Winv * (Winvᵀ * Wᵀ) * W := by simp only [Matrix.mul_assoc]
          _ = Winv * (W * Winv)ᵀ * W := by rw [Matrix.transpose_mul]
          _ = 1 := by rw [hW_mul_inv, Matrix.transpose_one, mul_one, hWinv_mul]
      calc Winv * Winvᵀ - matJ Binv uinv
          = (Winv * Winvᵀ) * 1 - 1 * matJ Binv uinv := by simp
        _ = (Winv * Winvᵀ) * 1 - (Winv * Winvᵀ) * (Wᵀ * W) * matJ Binv uinv := by rw [h1]
        _ = -(Winv * Winvᵀ) * ((Wᵀ * W - matJ B u) * matJ Binv uinv + (matJ B u * matJ Binv uinv - 1)) := by
              noncomm_ring
    rw [hid, Matrix.mul_apply]
    refine Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right ?_ _
    rw [Matrix.add_apply]
    refine dvd_add ?_ (hJJinv l j)
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum fun r _ => dvd_mul_of_dvd_left (hWJ l r) _
  choose Kinv hKinv using hWinvGram_dvd
  let KinvM : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of Kinv
  have hWinvGram_eq : Winv * Winvᵀ = matJ Binv uinv + ((m ^ 3 : ℕ) : ℤ) • KinvM := by
    ext i j
    have hij := hKinv i j
    simp only [Matrix.sub_apply] at hij
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, KinvM, Matrix.of_apply]
    linarith
  have hBu_dvd : ((m ^ 3 : ℕ) : ℤ) ∣ (Binv + 2 * k * uinv) := by
    refine ⟨Binv * uinv * qk + Binv * yu + 2 * k * uinv * yB, ?_⟩
    push_cast at hqk hBinv huinv ⊢
    linear_combination Binv * uinv * hqk - Binv * huinv - 2 * k * uinv * hBinv
  rcases hBu_dvd with ⟨qinv, hqinv⟩
  let Z1 : Matrix (Fin 3) (Fin 3) O.E :=
    qinv • Matrix.of ![![0, 0, 0], ![0, 0, -z], ![0, -O.star z, (2 * k) • (O.star z * z)]] +
      matVinv O z k * matIntToE O KinvM * matStar O (matVinv O z k)
  have hVinv_Gram : matVinv O z k * matIntToE O (Winv * Winvᵀ) * matStar O (matVinv O z k) =
      matIntToE O (matJ Binv uinv) + ((m ^ 3 : ℕ) : ℤ) • Z1 := by
    rw [hWinvGram_eq, map_add, matIntToE_zsmul, mul_add, add_mul, Vinv_Jinv_VinvStar, hqinv,
      mul_smul_comm, smul_mul_assoc]
    dsimp only [Z1]
    rw [smul_add, smul_smul, add_assoc]
  let dvec : Fin 3 → ℚ := ![(m : ℚ), 1, (m : ℚ)⁻¹]
  let dminv : Matrix (Fin 3) (Fin 3) ℚ := Matrix.diagonal dvec
  let scaleInv : Fin 3 → Fin 3 → ℤ := fun i j => (m : ℤ) ^ (4 - i.1 - j.1)
  let HinvMat : Matrix (Fin 3) (Fin 3) O.E :=
    matIntToE O (matJ Binv uinv) + (m : ℤ) • Matrix.of fun i j => scaleInv i j • Z1 i j
  have hHinv_fac : matToQ O HinvMat = Tm_unit⁻¹.val * matStarQ O Tm_unit⁻¹.val := by
    have hstar_dminv : matStarQ O (matRatToQ O dminv) = matRatToQ O dminv :=
      matStarQ_matRatToQ_diag O dvec
    have hRHS : Tm_unit⁻¹.val * matStarQ O Tm_unit⁻¹.val =
        matRatToQ O dminv *
          matToQ O (matVinv O z k * matIntToE O (Winv * Winvᵀ) * matStar O (matVinv O z k)) *
          matRatToQ O dminv := by
      rw [hTminv]
      change (matRatToQ O dminv * matToQ O (matVinv O z k * matIntToE O Winv)) *
          matStarQ O (matRatToQ O dminv * matToQ O (matVinv O z k * matIntToE O Winv)) = _
      rw [matStarQ_mul, hstar_dminv, matStarQ_matToQ]
      have hmid : (matVinv O z k * matIntToE O Winv) * matStar O (matVinv O z k * matIntToE O Winv) =
          matVinv O z k * matIntToE O (Winv * Winvᵀ) * matStar O (matVinv O z k) := by
        rw [matStar_mul, matStar_matIntToE, map_mul]
        simp only [Matrix.mul_assoc]
      calc (matRatToQ O dminv * matToQ O (matVinv O z k * matIntToE O Winv)) *
            (matToQ O (matStar O (matVinv O z k * matIntToE O Winv)) * matRatToQ O dminv)
          = matRatToQ O dminv *
              (matToQ O (matVinv O z k * matIntToE O Winv) *
                matToQ O (matStar O (matVinv O z k * matIntToE O Winv))) * matRatToQ O dminv := by
              simp only [Matrix.mul_assoc]
        _ = matRatToQ O dminv *
              matToQ O (matVinv O z k * matIntToE O (Winv * Winvᵀ) * matStar O (matVinv O z k)) *
              matRatToQ O dminv := by rw [← map_mul, hmid]
    rw [hRHS, hVinv_Gram]
    have hdminv_J : matRatToQ O dminv * matToQ O (matIntToE O (matJ Binv uinv)) *
        matRatToQ O dminv = matToQ O (matIntToE O (matJ Binv uinv)) := by
      rw [← matRatToQ_intCast, ← map_mul, ← map_mul]
      congr 1
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.map_apply, Int.coe_castRingHom]
      fin_cases i <;> fin_cases j <;> simp [dminv, dvec, matJ] <;> field_simp [hm_ne0]
    have hsmQ : matToQ O (((m ^ 3 : ℕ) : ℤ) • Z1) = ((m : ℚ) ^ 3) • matToQ O Z1 := by
      ext i j
      simp only [matToQ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, map_zsmul]
      change ((m ^ 3 : ℕ) : ℤ) • ((1 : ℚ) ⊗ₜ[ℤ] Z1 i j) = ((m : ℚ) ^ 3) • ((1 : ℚ) ⊗ₜ[ℤ] Z1 i j)
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul']
      simp
    dsimp only [HinvMat, dminv]
    rw [map_add, map_add, mul_add, add_mul, hdminv_J, hsmQ, ratMat_mul_smul_right,
      ratMat_smul_mul_left]
    congr 1
    ext i j
    rw [Matrix.smul_apply, diag_conj_matToQ O dvec Z1 i j, smul_smul]
    change (matToQ O ((m : ℤ) • Matrix.of fun i j => scaleInv i j • Z1 i j)) i j =
      ((m : ℚ) ^ 3 * (dvec i * dvec j)) • toQ O (Z1 i j)
    simp only [matToQ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
      Matrix.of_apply, map_zsmul]
    change (m : ℤ) • (scaleInv i j • ((1 : ℚ) ⊗ₜ[ℤ] Z1 i j)) =
      ((m : ℚ) ^ 3 * (dvec i * dvec j)) • ((1 : ℚ) ⊗ₜ[ℤ] Z1 i j)
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    congr 1
    fin_cases i <;> fin_cases j <;>
      simp [scaleInv, dvec, hm_ne0] <;> field_simp
  have hmul1 : Hmat * HinvMat = 1 := by
    apply matToQ_injective O
    rw [map_mul, map_one, hH_fac, hHinv_fac]
    have hstar_inv : matStarQ O Tm_unit.val * matStarQ O Tm_unit⁻¹.val = 1 := by
      rw [← matStarQ_mul, Units.inv_mul, matStarQ_one]
    calc matStarQ O Tm_unit.val * Tm_unit.val * (Tm_unit⁻¹.val * matStarQ O Tm_unit⁻¹.val)
        = matStarQ O Tm_unit.val * (Tm_unit.val * Tm_unit⁻¹.val) * matStarQ O Tm_unit⁻¹.val := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Units.mul_inv, mul_one, hstar_inv]
  have hmul2 : HinvMat * Hmat = 1 := by
    apply matToQ_injective O
    rw [map_mul, map_one, hH_fac, hHinv_fac]
    have hstar_inv : matStarQ O Tm_unit⁻¹.val * matStarQ O Tm_unit.val = 1 := by
      rw [← matStarQ_mul, Units.mul_inv, matStarQ_one]
    calc Tm_unit⁻¹.val * matStarQ O Tm_unit⁻¹.val * (matStarQ O Tm_unit.val * Tm_unit.val)
        = Tm_unit⁻¹.val * (matStarQ O Tm_unit⁻¹.val * matStarQ O Tm_unit.val) * Tm_unit.val := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hstar_inv, mul_one, Units.inv_mul]
  exact Units.isUnit ⟨Hmat, HinvMat, hmul1, hmul2⟩

/-- Modular helper: local `p`-adic isometry when `p ∣ m` (odd prime). -/
private lemma construct_Hm_local_div {g : ℕ} (O : RosatiEndOrder g)
    (m p : ℕ) [Fact p.Prime] (hodd : Odd m) (hpm : p ∣ m)
    (W : Matrix (Fin 3) (Fin 3) ℤ) (hWdet : W.det = 1)
    (Hmat : Matrix (Fin 3) (Fin 3) O.E) (hH_selfAdj : matStar O Hmat = Hmat)
    (hH_cong : ∃ Z : Matrix (Fin 3) (Fin 3) O.E, Hmat - matIntToE O (Wᵀ * W) = (m : ℤ) • Z) :
    ∃ S : (Matrix (Fin 3) (Fin 3) (PadicOrder O p))ˣ,
      matStarPadic O p S.val * S.val = matToPadic O p Hmat := by
  have hp2 : p ≠ 2 := by
    intro h2; rw [h2] at hpm; rcases hodd with ⟨r, rfl⟩; omega
  rcases hpm with ⟨m1, hm_eq⟩
  rcases hH_cong with ⟨Z, hZ⟩
  have hH_eq : Hmat = matIntToE O (Wᵀ * W) + (m : ℤ) • Z := by rw [← hZ]; abel
  let Winv : Matrix (Fin 3) (Fin 3) ℤ := W.adjugate
  have hW_mul_inv : W * Winv = 1 := by dsimp only [Winv]; rw [Matrix.mul_adjugate, hWdet, one_smul]
  have hWinv_mul : Winv * W = 1 := by dsimp only [Winv]; rw [Matrix.adjugate_mul, hWdet, one_smul]
  let Wp : Matrix (Fin 3) (Fin 3) (PadicOrder O p) := matToPadic O p (matIntToE O W)
  let Wpinv : Matrix (Fin 3) (Fin 3) (PadicOrder O p) := matToPadic O p (matIntToE O Winv)
  have hWp_mul : Wp * Wpinv = 1 := by
    dsimp only [Wp, Wpinv]; rw [← map_mul, ← map_mul, hW_mul_inv, map_one, map_one]
  have hWpinv_mul : Wpinv * Wp = 1 := by
    dsimp only [Wp, Wpinv]; rw [← map_mul, ← map_mul, hWinv_mul, map_one, map_one]
  let Wp_unit : (Matrix (Fin 3) (Fin 3) (PadicOrder O p))ˣ := ⟨Wp, Wpinv, hWp_mul, hWpinv_mul⟩
  let M : Matrix (Fin 3) (Fin 3) (PadicOrder O p) :=
    (m1 : ℤ_[p]) • (matStarPadic O p Wpinv * matToPadic O p Z * Wpinv)
  have hC_eq : matStarPadic O p Wpinv * matToPadic O p Hmat * Wpinv = 1 + (p : ℤ_[p]) • M := by
    rw [hH_eq, map_add]
    have hsm : matToPadic O p ((m : ℤ) • Z) = (p : ℤ_[p]) • ((m1 : ℤ_[p]) • matToPadic O p Z) := by
      ext i j
      simp only [matToPadic, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
        map_zsmul, smul_smul]
      change (m : ℤ) • ((1 : ℤ_[p]) ⊗ₜ[ℤ] Z i j) =
        ((p : ℤ_[p]) * (m1 : ℤ_[p])) • ((1 : ℤ_[p]) ⊗ₜ[ℤ] Z i j)
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul']
      congr 1; simp [hm_eq]
    rw [hsm, mul_add, add_mul, padicMat_mul_smul_right, padicMat_mul_smul_right,
      padicMat_smul_mul_left, padicMat_smul_mul_left]
    have h1 : matStarPadic O p Wpinv * matToPadic O p (matIntToE O (Wᵀ * W)) * Wpinv = 1 := by
      rw [map_mul, map_mul]
      have hWt : matToPadic O p (matIntToE O Wᵀ) = matStarPadic O p Wp := by
        dsimp only [Wp]; rw [matStarPadic_matToPadic, matStar_matIntToE]
      rw [hWt]
      have hstar_inv : matStarPadic O p Wpinv * matStarPadic O p Wp = 1 := by
        rw [← matStarPadic_mul, hWp_mul, matStarPadic_one]
      calc matStarPadic O p Wpinv * (matStarPadic O p Wp * Wp) * Wpinv
          = (matStarPadic O p Wpinv * matStarPadic O p Wp) * (Wp * Wpinv) := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hstar_inv, hWp_mul, mul_one]
    rw [h1]
  have hM_selfAdj : matStarPadic O p M = M := by
    have hC_sa : matStarPadic O p (1 + (p : ℤ_[p]) • M) = 1 + (p : ℤ_[p]) • M := by
      rw [← hC_eq, matStarPadic_mul, matStarPadic_mul]
      have hss : matStarPadic O p (matStarPadic O p Wpinv) = Wpinv := by
        ext i j
        simp only [matStarPadic, Matrix.of_apply]
        induction (Wpinv i j) using TensorProduct.inductionOn with
        | tmul q a => simp [starPadic_tmul, O.star_star]
        | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
      rw [hss, matStarPadic_matToPadic O p Hmat, hH_selfAdj, Matrix.mul_assoc]
    have hstar_smul : ∀ (a : ℤ_[p]) (X : Matrix (Fin 3) (Fin 3) (PadicOrder O p)),
        matStarPadic O p (a • X) = a • matStarPadic O p X := by
      intro a X; ext i j
      simp only [matStarPadic, Matrix.of_apply, Matrix.smul_apply]
      induction (X j i) using TensorProduct.inductionOn with
      | tmul q e =>
        rw [TensorProduct.smul_tmul', smul_eq_mul, starPadic_tmul, starPadic_tmul,
          TensorProduct.smul_tmul', smul_eq_mul]
      | add x₁ x₂ hx₁ hx₂ => simp [smul_add, map_add, hx₁, hx₂]
    have hstar_add : ∀ A B : Matrix (Fin 3) (Fin 3) (PadicOrder O p),
        matStarPadic O p (A + B) = matStarPadic O p A + matStarPadic O p B := by
      intro A B; ext i j; simp [matStarPadic]
    rw [hstar_add, matStarPadic_one, hstar_smul] at hC_sa
    have hpM : (p : ℤ_[p]) • matStarPadic O p M = (p : ℤ_[p]) • M := add_left_cancel hC_sa
    have hp_ne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    ext i j
    apply (padicCoordEquiv O p).injective
    funext l
    have h1 := congr_fun (congr_arg (padicCoordEquiv O p)
      (congr_fun (congr_fun hpM i) j)) l
    simp only [Matrix.smul_apply, map_smul, Pi.smul_apply, smul_eq_mul] at h1
    exact mul_left_cancel₀ hp_ne h1
  rcases exists_padic_selfAdj_sqrt O p hp2 M hM_selfAdj with ⟨Y, hY_sa, hY_sq⟩
  refine ⟨Y * Wp_unit, ?_⟩
  simp only [Units.val_mul, matStarPadic_mul]
  calc matStarPadic O p Wp * matStarPadic O p Y.val * (Y.val * Wp)
      = matStarPadic O p Wp * (Y.val * Y.val) * Wp := by
          rw [hY_sa]; simp only [Matrix.mul_assoc]
    _ = matStarPadic O p Wp * (matStarPadic O p Wpinv * matToPadic O p Hmat * Wpinv) * Wp := by
          rw [hY_sq, ← hC_eq]
    _ = (matStarPadic O p Wp * matStarPadic O p Wpinv) * matToPadic O p Hmat * (Wpinv * Wp) := by
          simp only [Matrix.mul_assoc]
    _ = matToPadic O p Hmat := by
          have hstar_inv : matStarPadic O p Wp * matStarPadic O p Wpinv = 1 := by
            rw [← matStarPadic_mul, hWpinv_mul, matStarPadic_one]
          rw [hstar_inv, hWpinv_mul, one_mul, mul_one]

/-- Modular helper: local `p`-adic isometry when `¬ p ∣ m`. -/
private lemma construct_Hm_local_ndiv {g : ℕ} (O : RosatiEndOrder g) (z : O.E)
    (m p : ℕ) [Fact p.Prime] (hpm : ¬ p ∣ m)
    (W : Matrix (Fin 3) (Fin 3) ℤ) (B u k : ℤ) (hWdet : W.det = 1)
    (Z0 : Matrix (Fin 3) (Fin 3) O.E)
    (hV_WtW_V : matStar O (matV O z k) * matIntToE O (Wᵀ * W) * matV O z k =
      matIntToE O (matJ B u) + ((m ^ 3 : ℕ) : ℤ) • Z0) :
    let Zscaled : Matrix (Fin 3) (Fin 3) O.E := Matrix.of fun i j => ((m : ℤ) ^ (i.1 + j.1)) • Z0 i j
    let Hmat : Matrix (Fin 3) (Fin 3) O.E := matIntToE O (matJ B u) + (m : ℤ) • Zscaled
    ∃ S : (Matrix (Fin 3) (Fin 3) (PadicOrder O p))ˣ,
      matStarPadic O p S.val * S.val = matToPadic O p Hmat := by
  intro Zscaled Hmat
  rcases isUnit_natCast_padicInt p m hpm with ⟨um, hum⟩
  let Winv : Matrix (Fin 3) (Fin 3) ℤ := W.adjugate
  have hW_mul_inv : W * Winv = 1 := by dsimp only [Winv]; rw [Matrix.mul_adjugate, hWdet, one_smul]
  have hWinv_mul : Winv * W = 1 := by dsimp only [Winv]; rw [Matrix.adjugate_mul, hWdet, one_smul]
  let V := matV O z k
  let Vinv := matVinv O z k
  have hV_mul_inv : V * Vinv = 1 := (matV_inv O z k).1
  have hVinv_mul : Vinv * V = 1 := (matV_inv O z k).2
  let dvec : Fin 3 → ℤ_[p] := ![((um⁻¹ : ℤ_[p]ˣ).val), 1, (m : ℤ_[p])]
  let dmp : Matrix (Fin 3) (Fin 3) ℤ_[p] := Matrix.diagonal dvec
  let dmpinv : Matrix (Fin 3) (Fin 3) ℤ_[p] := Matrix.diagonal ![(m : ℤ_[p]), 1, ((um⁻¹ : ℤ_[p]ˣ).val)]
  let matPadicToP : Matrix (Fin 3) (Fin 3) ℤ_[p] →+* Matrix (Fin 3) (Fin 3) (PadicOrder O p) :=
    RingHom.mapMatrix (Algebra.TensorProduct.includeLeftRingHom : ℤ_[p] →+* PadicOrder O p)
  have hdmp_mul : dmp * dmpinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dmp, dvec, dmpinv, Matrix.mul_apply, Fin.sum_univ_three, ← hum]
  have hdmpinv_mul : dmpinv * dmp = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dmp, dvec, dmpinv, Matrix.mul_apply, Fin.sum_univ_three, ← hum]
  let Sp : Matrix (Fin 3) (Fin 3) (PadicOrder O p) :=
    matToPadic O p (matIntToE O W * V) * matPadicToP dmp
  let Spinv : Matrix (Fin 3) (Fin 3) (PadicOrder O p) :=
    matPadicToP dmpinv * matToPadic O p (Vinv * matIntToE O Winv)
  have hSp_mul : Sp * Spinv = 1 := by
    calc Sp * Spinv
        = matToPadic O p (matIntToE O W * V) * (matPadicToP dmp * matPadicToP dmpinv) *
            matToPadic O p (Vinv * matIntToE O Winv) := by simp only [Sp, Spinv, Matrix.mul_assoc]
      _ = matToPadic O p (matIntToE O W * (V * Vinv) * matIntToE O Winv) := by
            rw [← map_mul, hdmp_mul, map_one, mul_one, ← map_mul]
            congr 1; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV_mul_inv, mul_one, ← map_mul, hW_mul_inv, map_one, map_one]
  have hSpinv_mul : Spinv * Sp = 1 := by
    calc Spinv * Sp
        = matPadicToP dmpinv *
            (matToPadic O p (Vinv * matIntToE O Winv) * matToPadic O p (matIntToE O W * V)) *
            matPadicToP dmp := by simp only [Sp, Spinv, Matrix.mul_assoc]
      _ = matPadicToP dmpinv *
            matToPadic O p (Vinv * (matIntToE O Winv * matIntToE O W) * V) *
            matPadicToP dmp := by
              rw [← map_mul]; congr 2; simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [← map_mul, hWinv_mul, map_one, mul_one, hVinv_mul, map_one, mul_one,
              ← map_mul, hdmpinv_mul, map_one]
  refine ⟨⟨Sp, Spinv, hSp_mul, hSpinv_mul⟩, ?_⟩
  have hstar_dmp : matStarPadic O p (matPadicToP dmp) = matPadicToP dmp := by
    ext i j
    simp only [matStarPadic, matPadicToP, dmp, RingHom.mapMatrix_apply, Matrix.of_apply,
      Matrix.map_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h
      simp only [↓reduceIte, Algebra.TensorProduct.includeLeftRingHom_apply]
      rw [starPadic_tmul, O.star_one]
    · simp [h, Ne.symm h]
  have hRHS : matStarPadic O p Sp * Sp =
      matPadicToP dmp * matToPadic O p (matStar O V * matIntToE O (Wᵀ * W) * V) *
        matPadicToP dmp := by
    dsimp only [Sp]
    rw [matStarPadic_mul, hstar_dmp, matStarPadic_matToPadic]
    simp only [Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc (matToPadic O p (matStar O (matIntToE O W * V))), ← map_mul,
      matStar_mul, matStar_matIntToE]
    congr 1; simp only [Matrix.mul_assoc]; congr 1
    rw [← Matrix.mul_assoc (matIntToE O Wᵀ), ← map_mul]
  rw [hRHS, hV_WtW_V]
  have hmatPadic_int : ∀ A : Matrix (Fin 3) (Fin 3) ℤ,
      matPadicToP (A.map (Int.castRingHom ℤ_[p])) = matToPadic O p (matIntToE O A) := by
    intro A; ext i j
    simp only [matPadicToP, matToPadic, matIntToE, RingHom.mapMatrix_apply, Matrix.map_apply,
      Int.coe_castRingHom]
    change (A i j : ℤ_[p]) ⊗ₜ[ℤ] (1 : O.E) = (1 : ℤ_[p]) ⊗ₜ[ℤ] ((A i j : ℤ) : O.E)
    rw [← zsmul_one (A i j), TensorProduct.smul_tmul, zsmul_one]
  have hdmp_J : matPadicToP dmp * matToPadic O p (matIntToE O (matJ B u)) * matPadicToP dmp =
      matToPadic O p (matIntToE O (matJ B u)) := by
    have huminv' : (m : ℤ_[p]) * (um⁻¹ : ℤ_[p]ˣ).val = 1 := by rw [← hum, Units.mul_inv]
    rw [← hmatPadic_int, ← map_mul, ← map_mul]
    congr 1
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.map_apply, Int.coe_castRingHom]
    fin_cases i <;> fin_cases j <;> simp [dmp, dvec, matJ]
    · calc (um⁻¹ : ℤ_[p]ˣ).val * (B : ℤ_[p]) * (m : ℤ_[p])
          = (B : ℤ_[p]) * ((m : ℤ_[p]) * (um⁻¹ : ℤ_[p]ˣ).val) := by ring
        _ = (B : ℤ_[p]) := by rw [huminv', mul_one]
    · calc (m : ℤ_[p]) * (B : ℤ_[p]) * (um⁻¹ : ℤ_[p]ˣ).val
          = (B : ℤ_[p]) * ((m : ℤ_[p]) * (um⁻¹ : ℤ_[p]ˣ).val) := by ring
        _ = (B : ℤ_[p]) := by rw [huminv', mul_one]
  have hsmP : matToPadic O p (((m ^ 3 : ℕ) : ℤ) • Z0) =
      ((m : ℤ_[p]) ^ 3) • matToPadic O p Z0 := by
    ext i j
    simp only [matToPadic, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
      map_zsmul]
    change ((m ^ 3 : ℕ) : ℤ) • ((1 : ℤ_[p]) ⊗ₜ[ℤ] Z0 i j) =
      ((m : ℤ_[p]) ^ 3) • ((1 : ℤ_[p]) ⊗ₜ[ℤ] Z0 i j)
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    simp
  change matPadicToP dmp * matToPadic O p (matIntToE O (matJ B u) + ((m ^ 3 : ℕ) : ℤ) • Z0) *
      matPadicToP dmp = matToPadic O p (matIntToE O (matJ B u) + (m : ℤ) • Zscaled)
  rw [map_add, map_add, mul_add, add_mul, hdmp_J, hsmP, padicMat_mul_smul_right,
    padicMat_smul_mul_left]
  congr 1
  ext i j
  have hentry : (matPadicToP dmp * matToPadic O p Z0 * matPadicToP dmp) i j =
      (dvec i * dvec j) • toPadic O p (Z0 i j) := by
    have hdiag : ∀ l : Fin 3, (matPadicToP dmp) l l = (dvec l) ⊗ₜ[ℤ] (1 : O.E) := fun l => by
      simp [matPadicToP, dmp, Algebra.TensorProduct.includeLeftRingHom_apply]
    have hoff : ∀ l₁ l₂ : Fin 3, l₁ ≠ l₂ → (matPadicToP dmp) l₁ l₂ = 0 := fun l₁ l₂ hne => by
      simp [matPadicToP, dmp, Matrix.diagonal_apply_ne _ hne]
    simp only [Matrix.mul_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · rw [hdiag i, hdiag j]
        change (dvec i ⊗ₜ[ℤ] (1 : O.E)) * ((1 : ℤ_[p]) ⊗ₜ[ℤ] Z0 i j) * (dvec j ⊗ₜ[ℤ] (1 : O.E)) =
          (dvec i * dvec j) • ((1 : ℤ_[p]) ⊗ₜ[ℤ] Z0 i j)
        simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
          TensorProduct.smul_tmul', smul_eq_mul]
      · intro l _ hli; rw [hoff i l hli.symm, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro l _ hlj; rw [hoff l j hlj, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [Matrix.smul_apply, hentry, smul_smul]
  simp only [matToPadic, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
    Zscaled, Matrix.of_apply, map_zsmul]
  change (((m : ℤ_[p]) ^ 3) * (dvec i * dvec j)) • ((1 : ℤ_[p]) ⊗ₜ[ℤ] Z0 i j) =
    (m : ℤ) • (((m : ℤ) ^ (i.1 + j.1)) • ((1 : ℤ_[p]) ⊗ₜ[ℤ] Z0 i j))
  rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', TensorProduct.smul_tmul']
  congr 1
  have huminv' : (m : ℤ_[p]) * (um⁻¹ : ℤ_[p]ˣ).val = 1 := by rw [← hum, Units.mul_inv]
  fin_cases i <;> fin_cases j <;> simp [dvec]
  · linear_combination ((m : ℤ_[p]) ^ 2 * (um⁻¹ : ℤ_[p]ˣ).val + (m : ℤ_[p])) * huminv'
  · linear_combination (m : ℤ_[p]) ^ 2 * huminv'
  · linear_combination (m : ℤ_[p]) ^ 3 * huminv'
  · linear_combination (m : ℤ_[p]) ^ 2 * huminv'
  · ring
  · ring
  · linear_combination (m : ℤ_[p]) ^ 3 * huminv'
  · ring
  · ring

/-- Proposition 3.2 proved. -/
theorem prop_3_2_construct_Hm_proved {g : ℕ} (O : RosatiEndOrder g) (z : O.E)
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
      InProductGenus O H := by
  by_cases hm1 : m = 1
  · subst hm1
    have hW : W = 1 := hW1 rfl
    refine ⟨1, productPolarization O, ?_, ⟨1, by simp⟩, ⟨1, by simp⟩, ?_, ?_, ?_⟩
    · simp [matTm]
    · simp [productPolarization, matStarQ_one]
    · refine ⟨0, ?_⟩
      simp [productPolarization, hW]
    · constructor
      · exact ⟨1, by simp [productPolarization, matStarQ_one]⟩
      · intro p _
        exact ⟨1, by simp [productPolarization, matStarPadic_one]⟩
  have hm_gt1 : 1 < m := by omega
  have hm_ne0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let Winv : Matrix (Fin 3) (Fin 3) ℤ := W.adjugate
  have hW_mul_inv : W * Winv = 1 := by dsimp only [Winv]; rw [Matrix.mul_adjugate, hWdet, one_smul]
  have hWinv_mul : Winv * W = 1 := by dsimp only [Winv]; rw [Matrix.adjugate_mul, hWdet, one_smul]
  let V := matV O z k
  let Vinv := matVinv O z k
  have hV_mul_inv : V * Vinv = 1 := (matV_inv O z k).1
  have hVinv_mul : Vinv * V = 1 := (matV_inv O z k).2
  let dvec : Fin 3 → ℚ := ![(m : ℚ)⁻¹, 1, (m : ℚ)]
  let dm : Matrix (Fin 3) (Fin 3) ℚ := Matrix.diagonal dvec
  let dminv : Matrix (Fin 3) (Fin 3) ℚ := Matrix.diagonal ![(m : ℚ), 1, (m : ℚ)⁻¹]
  have hdm_eq : dm = matDm m := rfl
  have hdm_mul : dm * dminv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dm, dvec, dminv, Matrix.mul_apply, Fin.sum_univ_three, hm_ne0]
  have hdminv_mul : dminv * dm = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dm, dvec, dminv, Matrix.mul_apply, Fin.sum_univ_three, hm_ne0]
  let Tm : Matrix (Fin 3) (Fin 3) (RatAlg O) := matToQ O (matIntToE O W * V) * matRatToQ O dm
  let Tminv : Matrix (Fin 3) (Fin 3) (RatAlg O) := matRatToQ O dminv * matToQ O (Vinv * matIntToE O Winv)
  have hTm_mul : Tm * Tminv = 1 := by
    calc Tm * Tminv
        = matToQ O (matIntToE O W * V) * (matRatToQ O dm * matRatToQ O dminv) *
            matToQ O (Vinv * matIntToE O Winv) := by simp only [Tm, Tminv, Matrix.mul_assoc]
      _ = matToQ O (matIntToE O W * (V * Vinv) * matIntToE O Winv) := by
            rw [← map_mul, hdm_mul, map_one, mul_one, ← map_mul]
            congr 1; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV_mul_inv, mul_one, ← map_mul, hW_mul_inv, map_one, map_one]
  have hTminv_mul : Tminv * Tm = 1 := by
    calc Tminv * Tm
        = matRatToQ O dminv * (matToQ O (Vinv * matIntToE O Winv) * matToQ O (matIntToE O W * V)) *
            matRatToQ O dm := by simp only [Tm, Tminv, Matrix.mul_assoc]
      _ = matRatToQ O dminv * matToQ O (Vinv * (matIntToE O Winv * matIntToE O W) * V) *
            matRatToQ O dm := by
            rw [← map_mul]; congr 2; simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [← map_mul, hWinv_mul, map_one, mul_one, hVinv_mul, map_one, mul_one,
              ← map_mul, hdminv_mul, map_one]
  let Tm_unit : (Matrix (Fin 3) (Fin 3) (RatAlg O))ˣ := ⟨Tm, Tminv, hTm_mul, hTminv_mul⟩
  -- Part (1a): `m • Tm` and `m • Tminv` are integral.
  have h_mTm : ∃ A : Matrix (Fin 3) (Fin 3) O.E, (m : ℚ) • Tm_unit.val = matToQ O A := by
    let Dint : Matrix (Fin 3) (Fin 3) ℤ := Matrix.diagonal ![1, (m : ℤ), (m : ℤ) ^ 2]
    refine ⟨matIntToE O W * V * matIntToE O Dint, ?_⟩
    have hD : (m : ℚ) • dm = Dint.map (Int.castRingHom ℚ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [dm, dvec, Dint, hm_ne0, sq]
    change (m : ℚ) • (matToQ O (matIntToE O W * V) * matRatToQ O dm) = _
    rw [← ratMat_mul_smul_right]
    have hsmul : (m : ℚ) • matRatToQ O dm = matRatToQ O ((m : ℚ) • dm) := by
      ext i j
      simp [matRatToQ, Matrix.smul_apply, Matrix.map_apply,
        Algebra.TensorProduct.includeLeftRingHom_apply, TensorProduct.smul_tmul']
    rw [hsmul, hD, matRatToQ_intCast, ← map_mul]
  have h_mTminv : ∃ Ainv : Matrix (Fin 3) (Fin 3) O.E,
      (m : ℚ) • (Tm_unit⁻¹ : (Matrix (Fin 3) (Fin 3) (RatAlg O))ˣ).val = matToQ O Ainv := by
    let Dint : Matrix (Fin 3) (Fin 3) ℤ := Matrix.diagonal ![(m : ℤ) ^ 2, (m : ℤ), 1]
    refine ⟨matIntToE O Dint * (Vinv * matIntToE O Winv), ?_⟩
    have hD : (m : ℚ) • dminv = Dint.map (Int.castRingHom ℚ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [dminv, Dint, hm_ne0, sq]
    change (m : ℚ) • (matRatToQ O dminv * matToQ O (Vinv * matIntToE O Winv)) = _
    rw [← ratMat_smul_mul_left]
    have hsmul : (m : ℚ) • matRatToQ O dminv = matRatToQ O ((m : ℚ) • dminv) := by
      ext i j
      simp [matRatToQ, Matrix.smul_apply, Matrix.map_apply,
        Algebra.TensorProduct.includeLeftRingHom_apply, TensorProduct.smul_tmul']
    rw [hsmul, hD, matRatToQ_intCast, ← map_mul]
  -- Part (1b): Construct `Hmat ∈ Mat_3(E)` with `matToQ Hmat = Tm^* Tm` and `Hmat - Wᵀ W = m • Z`.
  have hWJ_dvd : ∀ i j : Fin 3, ((m ^ 3 : ℕ) : ℤ) ∣ ((Wᵀ * W) i j - matJ B u i j) := hWJ hm_gt1
  choose K hK using hWJ_dvd
  let Km : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of K
  have hWtW_eq : Wᵀ * W = matJ B u + ((m ^ 3 : ℕ) : ℤ) • Km := by
    ext i j
    have hij := hK i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Km, Matrix.of_apply]
    linarith
  rcases hk hm_gt1 with ⟨qk, hqk⟩
  let Z0 : Matrix (Fin 3) (Fin 3) O.E :=
    qk • Matrix.of ![![O.star z * z, O.star z, 0], ![z, 0, 0], ![0, 0, 0]] +
      matStar O V * matIntToE O Km * V
  have hV_WtW_V : matStar O V * matIntToE O (Wᵀ * W) * V =
      matIntToE O (matJ B u) + ((m ^ 3 : ℕ) : ℤ) • Z0 := by
    rw [hWtW_eq, map_add, matIntToE_zsmul, mul_add, add_mul, matStar_V_J_V, hqk,
      mul_smul_comm, smul_mul_assoc]
    dsimp only [Z0]
    rw [smul_add, smul_smul, add_assoc]
  let Zscaled : Matrix (Fin 3) (Fin 3) O.E := Matrix.of fun i j => ((m : ℤ) ^ (i.1 + j.1)) • Z0 i j
  let Hmat : Matrix (Fin 3) (Fin 3) O.E := matIntToE O (matJ B u) + (m : ℤ) • Zscaled
  have hH_fac : matToQ O Hmat = matStarQ O Tm_unit.val * Tm_unit.val := by
    have hstar_dm : matStarQ O (matRatToQ O dm) = matRatToQ O dm :=
      matStarQ_matRatToQ_diag O dvec
    have hRHS : matStarQ O Tm_unit.val * Tm_unit.val =
        matRatToQ O dm * matToQ O (matStar O V * matIntToE O (Wᵀ * W) * V) * matRatToQ O dm := by
      change matStarQ O (matToQ O (matIntToE O W * V) * matRatToQ O dm) *
          (matToQ O (matIntToE O W * V) * matRatToQ O dm) = _
      rw [matStarQ_mul, hstar_dm, matStarQ_matToQ]
      simp only [Matrix.mul_assoc]
      congr 1
      rw [← Matrix.mul_assoc (matToQ O (matStar O (matIntToE O W * V))), ← map_mul, matStar_mul,
        matStar_matIntToE]
      congr 1; simp only [Matrix.mul_assoc]; congr 1
      rw [← Matrix.mul_assoc (matIntToE O Wᵀ), ← map_mul]
    rw [hRHS, hV_WtW_V]
    have hdm_J_dm : matRatToQ O dm * matToQ O (matIntToE O (matJ B u)) * matRatToQ O dm =
        matToQ O (matIntToE O (matJ B u)) := by
      rw [← matRatToQ_intCast, ← map_mul, ← map_mul]
      congr 1
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.map_apply, Int.coe_castRingHom]
      fin_cases i <;> fin_cases j <;> simp [dm, dvec, matJ] <;> field_simp [hm_ne0]
    have hsmQ : matToQ O (((m ^ 3 : ℕ) : ℤ) • Z0) = ((m : ℚ) ^ 3) • matToQ O Z0 := by
      ext i j
      simp only [matToQ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, map_zsmul]
      change ((m ^ 3 : ℕ) : ℤ) • ((1 : ℚ) ⊗ₜ[ℤ] Z0 i j) = ((m : ℚ) ^ 3) • ((1 : ℚ) ⊗ₜ[ℤ] Z0 i j)
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul']
      simp
    dsimp only [Hmat]
    rw [map_add, map_add, mul_add, add_mul, hdm_J_dm, hsmQ, ratMat_mul_smul_right, ratMat_smul_mul_left]
    congr 1
    ext i j
    rw [Matrix.smul_apply, diag_conj_matToQ O dvec Z0 i j, smul_smul]
    simp only [matToQ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
      Zscaled, Matrix.of_apply, map_zsmul]
    change (m : ℤ) • (((m : ℤ) ^ (i.1 + j.1)) • ((1 : ℚ) ⊗ₜ[ℤ] Z0 i j)) =
      ((m : ℚ) ^ 3 * (dvec i * dvec j)) • ((1 : ℚ) ⊗ₜ[ℤ] Z0 i j)
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    congr 1
    fin_cases i <;> fin_cases j <;>
      simp [dvec, hm_ne0] <;> field_simp
  have hH_cong : ∃ Z : Matrix (Fin 3) (Fin 3) O.E,
      Hmat - matIntToE O (Wᵀ * W) = (m : ℤ) • Z := by
    refine ⟨Zscaled - ((m : ℤ) ^ 2) • matIntToE O Km, ?_⟩
    dsimp only [Hmat]
    rw [hWtW_eq, map_add, matIntToE_zsmul]
    have hsm : ((m ^ 3 : ℕ) : ℤ) • matIntToE O Km = (m : ℤ) • (((m : ℤ) ^ 2) • matIntToE O Km) := by
      rw [smul_smul]; congr 1; push_cast; ring
    rw [hsm, smul_sub]
    abel
  -- Part (2): `Hmat` is self-adjoint, positive definite, and a unit in `Mat_3(E)`.
  have hH_selfAdj : matStar O Hmat = Hmat := by
    apply matToQ_injective O
    rw [← matStarQ_matToQ, hH_fac, matStarQ_mul]
    have hstar2 : matStarQ O (matStarQ O Tm_unit.val) = Tm_unit.val := by
      ext i j
      simp only [matStarQ, Matrix.of_apply]
      induction (Tm_unit.val i j) using TensorProduct.inductionOn with
      | tmul q a => simp [starQ_tmul, O.star_star]
      | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
    rw [hstar2]
  have hH_posDef : (rho3 O Hmat).PosDef := by
    rw [← rho3Q_matToQ, hH_fac, map_mul, rho3Q_matStarQ]
    exact posDef_transpose_mul_self_of_isUnit (rho3Q O Tm_unit.val)
      (Units.isUnit (Units.map (rho3Q O).toMonoidHom Tm_unit))
  have hH_isUnit : IsUnit Hmat :=
    construct_Hm_isUnit O z m hm_gt1 W B u k hWdet (hB hm_gt1) (hu hm_gt1) (hWJ hm_gt1)
      (hk hm_gt1) Tm_unit rfl Hmat hH_fac
  let H : PrincipalPolarization O := ⟨Hmat, hH_isUnit, hH_selfAdj, hH_posDef⟩
  -- Part (3): `InProductGenus O H`.
  have hgenus : InProductGenus O H := by
    constructor
    · exact ⟨Tm_unit, hH_fac.symm⟩
    · intro p _
      by_cases hpm : p ∣ m
      · exact construct_Hm_local_div O m p hodd hpm W hWdet Hmat hH_selfAdj hH_cong
      · exact construct_Hm_local_ndiv O z m p hpm W B u k hWdet Z0 hV_WtW_V
  have hTm_val : Tm_unit.val = matTm O W z k m := by
    dsimp only [Tm_unit, Tm, V, matTm]
    rw [ite_eq_right hm1, hdm_eq]
  exact ⟨Tm_unit, H, hTm_val, h_mTm, h_mTminv, hH_fac, hH_cong, hgenus⟩

end ColemanCube
