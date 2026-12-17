/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ColemanCube.Defs.RosatiOrder
public import ColemanCube.Defs.SuccessiveMinima
public import ColemanCube.Proofs.Section3ScalarW
public import ColemanCube.Proofs.Section3ConstructHm
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

@[expose] public section

/-!
# Section 4 — Gap Trapping (`lemma_4_1_gap_traps_proved`) and Theorem 1.3 Lower Bound

Proves:
- `lemma_4_1_gap_traps_proved`: Under a successive-minima gap `b_{i+1} > (4 U^2 - 1) b_i`,
  any `GL_3(E)`-equivalence between `H_m` and `H_n` (distinct odd `m, n ≤ 2 U + 1`) induces a
  Rosati isometry `G = T_n f T_m⁻¹` preserving `S_i^3`, forcing `c_m = c_n`.
- `theorem_1_3_lower_proved`: Combines `lemma_3_1_scalar_W_proved`, `prop_3_2_construct_Hm_proved`,
  `lemma_4_1_gap_traps_proved`, hypothesis-parametrized `lemma_4_2` and `lemma_4_3`, and Hadamard's
  inequality to prove `δ ≤ (2 g)^r (4 U^2 - 1)^{r (r - 1)}`.
-/

open scoped TensorProduct Matrix

namespace ColemanCube

/-! ## Part 1: Rational Basis of `RatAlg O`, Rosati Norm, and Trace Helpers -/

/-- Helper: clearing denominators of a finite family of rationals. -/
private lemma exists_common_den_mul {ι : Type*} [Fintype ι] (f : ι → ℚ) :
    ∃ (D : ℕ) (z : ι → ℤ), 0 < D ∧ ∀ j, (D : ℚ) * f j = (z j : ℚ) := by
  let D : ℕ := ∏ j : ι, (f j).den
  have hD : 0 < D := Finset.prod_pos fun j _ => (f j).pos
  have hmul : ∀ j : ι, ∃ z : ℤ, (D : ℚ) * f j = (z : ℚ) := by
    intro j
    rcases Finset.dvd_prod_of_mem (fun k => (f k).den) (Finset.mem_univ j) with ⟨c, hc⟩
    refine ⟨(c : ℤ) * (f j).num, ?_⟩
    dsimp only [D]
    rw [hc]
    push_cast
    calc ((f j).den : ℚ) * (c : ℚ) * f j
        = (c : ℚ) * (f j * ((f j).den : ℚ)) := by ring
      _ = (c : ℚ) * ((f j).num : ℚ) := by rw [Rat.mul_den_eq_num]
  choose z hz using hmul
  exact ⟨D, z, hD, hz⟩

/-- `ℚ`-linear coordinate equivalence `RatAlg O = ℚ ⊗[ℤ] O.E ≃ₗ[ℚ] (Fin O.r → ℚ)`. -/
private noncomputable def ratCoordEquiv {g : ℕ} (O : RosatiEndOrder g) :
    RatAlg O ≃ₗ[ℚ] (Fin O.r → ℚ) :=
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
      map_add' := fun q₁ q₂ => LinearMap.ext fun x => funext fun i => by simp [add_mul]
      map_smul' := fun c q => LinearMap.ext fun x => funext fun i => by
        change (c • q) * (O.basis.repr x i : ℚ) = c • (q * (O.basis.repr x i : ℚ))
        rw [zsmul_eq_mul, zsmul_eq_mul]
        ring }
  let toZ : RatAlg O →ₗ[ℤ] (Fin O.r → ℚ) := TensorProduct.lift bil
  have htoZ_tmul : ∀ (q : ℚ) (a : O.E) (i : Fin O.r),
      toZ (q ⊗ₜ[ℤ] a) i = q * (O.basis.repr a i : ℚ) := fun q a i =>
    congr_fun (TensorProduct.lift.tmul q a) i
  LinearEquiv.ofLinearMap
    { toFun := toZ
      map_add' := toZ.map_add
      map_smul' := fun c x => by
        induction x using TensorProduct.inductionOn with
        | tmul q a =>
          funext i
          rw [TensorProduct.smul_tmul', smul_eq_mul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
            htoZ_tmul, htoZ_tmul, mul_assoc]
        | add x₁ x₂ hx₁ hx₂ => simp only [smul_add, map_add, hx₁, hx₂] }
    { toFun := fun f => ∑ i : Fin O.r, f i ⊗ₜ[ℤ] O.basis i
      map_add' := fun f₁ f₂ => by
        simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
          TensorProduct.smul_tmul'] }
    (LinearMap.ext fun f => funext fun i => by
      change toZ (∑ j : Fin O.r, f j ⊗ₜ[ℤ] O.basis j) i = f i
      rw [map_sum, Finset.sum_apply, Finset.sum_eq_single i]
      · rw [htoZ_tmul, Module.Basis.repr_self, Finsupp.single_eq_same]; simp
      · intro j _ hji
        rw [htoZ_tmul, Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hji)]; simp
      · intro h; exact absurd (Finset.mem_univ i) h)
    (LinearMap.ext fun x => by
      change ∑ i : Fin O.r, toZ x i ⊗ₜ[ℤ] O.basis i = x
      induction x using TensorProduct.inductionOn with
      | tmul q a =>
        have ha : a = ∑ i : Fin O.r, (O.basis.repr a i) • O.basis i := (O.basis.sum_repr a).symm
        conv_rhs => rw [ha]
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [htoZ_tmul]
        have h1 : (q * (O.basis.repr a i : ℚ)) ⊗ₜ[ℤ] O.basis i =
            ((O.basis.repr a i) • q) ⊗ₜ[ℤ] O.basis i := by
          congr 1; rw [zsmul_eq_mul, mul_comm]
        rw [h1, TensorProduct.smul_tmul]
      | add x₁ x₂ hx₁ hx₂ =>
        simp only [map_add, Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib, hx₁, hx₂])

private noncomputable def basisQ {g : ℕ} (O : RosatiEndOrder g) :
    Module.Basis (Fin O.r) ℚ (RatAlg O) :=
  Module.Basis.ofEquivFun (ratCoordEquiv O)

private lemma ratCoordEquiv_toQ {g : ℕ} (O : RosatiEndOrder g) (x : O.E) (j : Fin O.r) :
    ratCoordEquiv O (toQ O x) j = (O.basis.repr x j : ℚ) := by
  have htmul : ratCoordEquiv O ((1 : ℚ) ⊗ₜ[ℤ] x) j = (1 : ℚ) * (O.basis.repr x j : ℚ) :=
    congr_fun (TensorProduct.lift.tmul (1 : ℚ) x) j
  simpa [toQ] using htmul

private lemma basisQ_apply {g : ℕ} (O : RosatiEndOrder g) (i : Fin O.r) :
    basisQ O i = toQ O (O.basis i) := by
  apply (ratCoordEquiv O).injective
  funext j
  have h1 : ratCoordEquiv O (basisQ O i) j = if i = j then 1 else 0 := by
    simp [basisQ, Pi.single_apply, eq_comm]
  have h2 : ratCoordEquiv O (toQ O (O.basis i)) j = if i = j then 1 else 0 := by
    rw [ratCoordEquiv_toQ, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hij : i = j <;> simp [hij]
  rw [h1, h2]

private lemma finiteDimensional_ratAlg {g : ℕ} (O : RosatiEndOrder g) :
    FiniteDimensional ℚ (RatAlg O) :=
  Module.Finite.of_basis (basisQ O)

private lemma exists_pos_nat_smul_mem_toQ {g : ℕ} (O : RosatiEndOrder g) (y : RatAlg O) :
    ∃ (d : ℕ) (x : O.E), 0 < d ∧ (d : ℚ) • y = toQ O x := by
  rcases exists_common_den_mul (ratCoordEquiv O y) with ⟨d, z, hd, hz⟩
  refine ⟨d, ∑ j : Fin O.r, z j • O.basis j, hd, ?_⟩
  apply (ratCoordEquiv O).injective
  funext j
  rw [map_smul, Pi.smul_apply, smul_eq_mul, hz j, ratCoordEquiv_toQ]
  simp only [map_sum, map_zsmul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma rosatiNormSq_eq_sum_sq' {g : ℕ} (O : RosatiEndOrder g) (x : O.E) :
    (rosatiNormSq O x : ℝ) = ∑ a : Fin (2 * g), ∑ b : Fin (2 * g), (O.ρ x a b) ^ 2 := by
  rw [rosatiNormSq, O.trInt_eq, map_mul, O.ρ_star, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [Finset.sum_comm]

private lemma rosatiNormSq_nonneg' {g : ℕ} (O : RosatiEndOrder g) (x : O.E) :
    0 ≤ rosatiNormSq O x := by
  have h : (0 : ℝ) ≤ (rosatiNormSq O x : ℝ) := by
    rw [rosatiNormSq_eq_sum_sq']
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact_mod_cast h

private lemma rosatiNorm_sq {g : ℕ} (O : RosatiEndOrder g) (x : O.E) :
    (rosatiNorm O x) ^ 2 = (rosatiNormSq O x : ℝ) :=
  Real.sq_sqrt (by exact_mod_cast rosatiNormSq_nonneg' O x)

private lemma rosatiNorm_one {g : ℕ} (O : RosatiEndOrder g) :
    rosatiNorm O 1 = Real.sqrt (2 * g : ℝ) := by
  dsimp only [rosatiNorm]
  congr 1
  rw [rosatiNormSq, O.star_one, one_mul, O.trInt_eq, map_one, Matrix.trace_one, Fintype.card_fin]
  push_cast; rfl

private lemma ratAlg_smul_mul_left {g : ℕ} {O : RosatiEndOrder g}
    (a : ℚ) (x y : RatAlg O) : (a • x) * y = a • (x * y) := by
  induction x using TensorProduct.inductionOn with
  | tmul q₁ e₁ =>
    induction y using TensorProduct.inductionOn with
    | tmul q₂ e₂ =>
      simp only [TensorProduct.smul_tmul', smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul]
      congr 1; ring
    | add y₁ y₂ hy₁ hy₂ => simp only [mul_add, smul_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => simp only [smul_add, add_mul, hx₁, hx₂]

private lemma ratAlg_mul_smul_right {g : ℕ} {O : RosatiEndOrder g}
    (b : ℚ) (x y : RatAlg O) : x * (b • y) = b • (x * y) := by
  induction x using TensorProduct.inductionOn with
  | tmul q₁ e₁ =>
    induction y using TensorProduct.inductionOn with
    | tmul q₂ e₂ =>
      simp only [TensorProduct.smul_tmul', smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul]
      congr 1; ring
    | add y₁ y₂ hy₁ hy₂ => simp only [smul_add, mul_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => simp only [add_mul, smul_add, hx₁, hx₂]

private lemma ratMat_smul_mul_left' {g : ℕ} {O : RosatiEndOrder g}
    (a : ℚ) (A B : Matrix (Fin 3) (Fin 3) (RatAlg O)) : (a • A) * B = a • (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, ratAlg_smul_mul_left, Finset.smul_sum]

private lemma ratMat_mul_smul_right' {g : ℕ} {O : RosatiEndOrder g}
    (b : ℚ) (A B : Matrix (Fin 3) (Fin 3) (RatAlg O)) : A * (b • B) = b • (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, ratAlg_mul_smul_right, Finset.smul_sum]

private lemma ratMat_mulVec_smul' {g : ℕ} {O : RosatiEndOrder g}
    (a : ℚ) (A : Matrix (Fin 3) (Fin 3) (RatAlg O)) (v : Fin 3 → RatAlg O) :
    A.mulVec (a • v) = a • A.mulVec v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, ratAlg_mul_smul_right, Finset.smul_sum]

private lemma ratMat_smul_mulVec' {g : ℕ} {O : RosatiEndOrder g}
    (a : ℚ) (A : Matrix (Fin 3) (Fin 3) (RatAlg O)) (v : Fin 3 → RatAlg O) :
    (a • A).mulVec v = a • A.mulVec v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply, ratAlg_smul_mul_left,
    Finset.smul_sum]

private lemma rhoQ_smul {g : ℕ} (O : RosatiEndOrder g) (q : ℚ) (y : RatAlg O) :
    rhoQ O (q • y) = (q : ℝ) • rhoQ O y := by
  induction y using TensorProduct.inductionOn with
  | tmul r e =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, rhoQ_tmul, rhoQ_tmul, Rat.cast_mul, smul_smul]
  | add y₁ y₂ hy₁ hy₂ => simp [smul_add, map_add, hy₁, hy₂]

/-! ## Part 2: Successive Minima Achievement and Short Subspace Dimension -/

private lemma succMin_set_nonempty {g : ℕ} (O : RosatiEndOrder g) {k : ℕ} (hk : k ≤ O.r) :
    { t : ℝ | 0 ≤ t ∧ ∃ (v : Fin k → O.E),
      LinearIndependent ℚ (fun j => toQ O (v j)) ∧ ∀ j, rosatiNorm O (v j) ≤ t }.Nonempty := by
  let v : Fin k → O.E := fun j => O.basis ⟨j.1, lt_of_lt_of_le j.2 hk⟩
  refine ⟨∑ j : Fin k, rosatiNorm O (v j),
    Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _, v, ?_, fun j => ?_⟩
  · have hv : (fun j : Fin k => toQ O (v j)) =
        (basisQ O) ∘ (fun j : Fin k => (⟨j.1, lt_of_lt_of_le j.2 hk⟩ : Fin O.r)) := by
      ext j; exact (basisQ_apply O _).symm
    rw [hv]
    exact (basisQ O).linearIndependent.comp _ (fun a b h => Fin.ext (by simpa using congr_arg Fin.val h))
  · exact Finset.single_le_sum (f := fun j : Fin k => rosatiNorm O (v j))
      (fun j _ => Real.sqrt_nonneg _) (Finset.mem_univ j)

private lemma succMin_nonneg {g : ℕ} (O : RosatiEndOrder g) (k : ℕ) :
    0 ≤ succMin O k :=
  Real.sInf_nonneg fun _ h => h.1

/-- Every successive minimum `λ_k` (`k ≤ r`) is achieved by `k` `ℚ`-linearly independent elements. -/
private lemma succMin_achieved {g : ℕ} (O : RosatiEndOrder g) {k : ℕ} (hk : k ≤ O.r) :
    ∃ v : Fin k → O.E,
      LinearIndependent ℚ (fun j => toQ O (v j)) ∧ ∀ j, rosatiNorm O (v j) ≤ succMin O k := by
  let S := { t : ℝ | 0 ≤ t ∧ ∃ (v : Fin k → O.E),
    LinearIndependent ℚ (fun j => toQ O (v j)) ∧ ∀ j, rosatiNorm O (v j) ≤ t }
  have hne : S.Nonempty := succMin_set_nonempty O hk
  have hbdd : BddBelow S := ⟨0, fun _ h => h.1⟩
  let N : ℕ := Nat.floor ((succMin O k) ^ 2)
  have hlt_sq : (succMin O k) ^ 2 < (N + 1 : ℝ) := Nat.lt_floor_add_one _
  have hlt : succMin O k < Real.sqrt (N + 1 : ℝ) := by
    have hnn : 0 ≤ succMin O k := succMin_nonneg O k
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt_sq
  rcases (csInf_lt_iff hbdd hne).mp hlt with ⟨t, ⟨ht0, v, hli, hv⟩, ht_lt⟩
  have hv_le_N : ∀ j : Fin k, rosatiNormSq O (v j) ≤ (N : ℤ) := by
    intro j
    have hsq : (rosatiNormSq O (v j) : ℝ) < (N + 1 : ℝ) := by
      have h1 : rosatiNorm O (v j) < Real.sqrt (N + 1 : ℝ) := lt_of_le_of_lt (hv j) ht_lt
      have h2 := mul_self_lt_mul_self (Real.sqrt_nonneg _) h1
      rw [← sq, ← sq, Real.sq_sqrt (by exact_mod_cast rosatiNormSq_nonneg' O (v j)),
        Real.sq_sqrt (by positivity)] at h2
      exact h2
    have hltZ : rosatiNormSq O (v j) < (N : ℤ) + 1 := by exact_mod_cast hsq
    omega
  refine ⟨v, hli, fun j => ?_⟩
  have hN_le : (N : ℝ) ≤ (succMin O k) ^ 2 := Nat.floor_le (sq_nonneg _)
  have hle_sq : (rosatiNormSq O (v j) : ℝ) ≤ (succMin O k) ^ 2 := by
    have h1 : (rosatiNormSq O (v j) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hv_le_N j
    linarith
  have hnn : 0 ≤ succMin O k := succMin_nonneg O k
  calc rosatiNorm O (v j) = Real.sqrt (rosatiNormSq O (v j) : ℝ) := rfl
    _ ≤ Real.sqrt ((succMin O k) ^ 2) := Real.sqrt_le_sqrt hle_sq
    _ = succMin O k := Real.sqrt_sq hnn

private lemma succMin_one_le {g : ℕ} (hg : 0 < g) (O : RosatiEndOrder g) :
    succMin O 1 ≤ Real.sqrt (2 * g : ℝ) := by
  have hmem : Real.sqrt (2 * g : ℝ) ∈
      { t : ℝ | 0 ≤ t ∧ ∃ (v : Fin 1 → O.E),
        LinearIndependent ℚ (fun j => toQ O (v j)) ∧ ∀ j, rosatiNorm O (v j) ≤ t } := by
    refine ⟨Real.sqrt_nonneg _, fun _ => 1, ?_, fun _ => by rw [rosatiNorm_one]⟩
    have h1ne : toQ O (1 : O.E) ≠ 0 := by
      intro h0
      have h10 : (1 : O.E) = 0 := toQ_injective O (by simpa using h0)
      have hρ := congr_arg O.ρ h10
      simp only [map_one, map_zero] at hρ
      have h00 := congr_fun (congr_fun hρ ⟨0, by omega⟩) ⟨0, by omega⟩
      simp at h00
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    have h0 : c 0 • toQ O 1 = 0 := by simpa using hc
    exact (smul_eq_zero.mp h0).resolve_right h1ne
  exact csInf_le ⟨0, fun _ h => h.1⟩ hmem

private lemma bVal_one {g : ℕ} (hg : 0 < g) (O : RosatiEndOrder g) :
    bVal O 1 = Real.sqrt (2 * g : ℝ) :=
  max_eq_left (succMin_one_le hg O)

private lemma mem_shortSubspace_of_lt_succMin {g : ℕ} (O : RosatiEndOrder g)
    {i : ℕ} (hir : i < O.r) (hbi : bVal O i < succMin O (i + 1))
    {x : O.E} (hx : rosatiNorm O x < succMin O (i + 1)) :
    toQ O x ∈ shortSubspace O i := by
  by_contra hxnot
  rcases succMin_achieved O (le_of_lt hir) with ⟨v, hli, hv⟩
  have hv_mem : ∀ j : Fin i, toQ O (v j) ∈ shortSubspace O i := fun j =>
    Submodule.subset_span ⟨v j, le_trans (hv j) (le_max_right _ _), rfl⟩
  have hnotspan : toQ O x ∉ Submodule.span ℚ (Set.range (fun j => toQ O (v j))) := by
    intro hmem
    apply hxnot
    have hsub : Submodule.span ℚ (Set.range (fun j => toQ O (v j))) ≤ shortSubspace O i := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact hv_mem j
    exact hsub hmem
  let w : Fin (i + 1) → O.E := Fin.cons x v
  have hw_li : LinearIndependent ℚ (fun j => toQ O (w j)) := by
    have hfun : (fun j => toQ O (w j)) = Fin.cons (toQ O x) (fun j => toQ O (v j)) := by
      ext j; refine Fin.cases rfl (fun _ => rfl) j
    rw [hfun]
    exact linearIndependent_finCons.mpr ⟨hli, hnotspan⟩
  let t : ℝ := max (rosatiNorm O x) (bVal O i)
  have ht_mem : t ∈ { s : ℝ | 0 ≤ s ∧ ∃ (u : Fin (i + 1) → O.E),
      LinearIndependent ℚ (fun j => toQ O (u j)) ∧ ∀ j, rosatiNorm O (u j) ≤ s } := by
    refine ⟨le_trans (Real.sqrt_nonneg _) (le_max_left _ _), w, hw_li, fun j => ?_⟩
    refine Fin.cases (le_max_left _ _) (fun j' => ?_) j
    exact le_trans (le_trans (hv j') (le_max_right _ _)) (le_max_right _ _)
  have hle : succMin O (i + 1) ≤ t := csInf_le ⟨0, fun _ h => h.1⟩ ht_mem
  have ht_lt : t < succMin O (i + 1) := max_lt hx hbi
  linarith

private lemma finrank_shortSubspace_eq {g : ℕ} (O : RosatiEndOrder g)
    {i : ℕ} (hir : i < O.r) (hbi : bVal O i < succMin O (i + 1)) :
    Module.finrank ℚ (shortSubspace O i) = i := by
  have : FiniteDimensional ℚ (RatAlg O) := finiteDimensional_ratAlg O
  rcases succMin_achieved O (le_of_lt hir) with ⟨v, hli, hv⟩
  have hge : i ≤ Module.finrank ℚ (shortSubspace O i) := by
    let vS : Fin i → shortSubspace O i := fun j =>
      ⟨toQ O (v j), Submodule.subset_span ⟨v j, le_trans (hv j) (le_max_right _ _), rfl⟩⟩
    have hvS_li : LinearIndependent ℚ vS := LinearIndependent.of_comp (shortSubspace O i).subtype hli
    simpa using hvS_li.fintype_card_le_finrank
  have hle : Module.finrank ℚ (shortSubspace O i) ≤ i := by
    by_contra hgt
    have hge1 : i + 1 ≤ Module.finrank ℚ (shortSubspace O i) := by omega
    let Sgen : Set (RatAlg O) := { y | ∃ x : O.E, rosatiNorm O x ≤ bVal O i ∧ toQ O x = y }
    have hsp : shortSubspace O i = Submodule.span ℚ Sgen := rfl
    rcases exists_linearIndependent ℚ Sgen with ⟨I, hIsub, hspanI, hIli⟩
    have hIspan : Submodule.span ℚ (Set.range (Subtype.val : I → RatAlg O)) = shortSubspace O i := by
      rw [Subtype.range_coe]; exact hspanI.trans hsp.symm
    let bI : Module.Basis I ℚ (shortSubspace O i) :=
      (Module.Basis.span hIli).map (LinearEquiv.ofEq _ _ hIspan)
    have : Finite I := Module.Finite.finite_basis bI
    have : Fintype I := Fintype.ofFinite I
    have hIcard : Fintype.card I = Module.finrank ℚ (shortSubspace O i) :=
      (Module.finrank_eq_card_basis bI).symm
    have hcard_ge : i + 1 ≤ Fintype.card I := hIcard ▸ hge1
    let eI : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
    let inj : Fin (i + 1) → I := fun j => eI ⟨j.1, lt_of_lt_of_le j.2 hcard_ge⟩
    have hinj : Function.Injective inj := fun a b h => by
      have := eI.injective h
      exact Fin.ext (by simpa using congr_arg Fin.val this)
    have hx_ex : ∀ j : Fin (i + 1), ∃ x : O.E, rosatiNorm O x ≤ bVal O i ∧ toQ O x = (inj j).1 :=
      fun j => hIsub (inj j).2
    choose u hu_norm hu_eq using hx_ex
    have hu_li : LinearIndependent ℚ (fun j => toQ O (u j)) := by
      have hfun : (fun j => toQ O (u j)) = (fun a : I => (a : RatAlg O)) ∘ inj := by
        ext j; exact hu_eq j
      rw [hfun]
      exact hIli.comp inj hinj
    have hmem : bVal O i ∈ { s : ℝ | 0 ≤ s ∧ ∃ (w : Fin (i + 1) → O.E),
        LinearIndependent ℚ (fun j => toQ O (w j)) ∧ ∀ j, rosatiNorm O (w j) ≤ s } :=
      ⟨le_trans (Real.sqrt_nonneg _) (le_max_left _ _), u, hu_li, hu_norm⟩
    have hle_succ : succMin O (i + 1) ≤ bVal O i := csInf_le ⟨0, fun _ h => h.1⟩ hmem
    linarith
  omega

/-- `shortLattice O i` admits a `ℤ`-basis of size `i` whose `toQ`-image is a `ℚ`-basis of
`shortSubspace O i`. -/
private lemma exists_shortLattice_basis {g : ℕ} (O : RosatiEndOrder g)
    {i : ℕ} (hdim : Module.finrank ℚ (shortSubspace O i) = i) :
    ∃ (bO : Module.Basis (Fin i) ℤ (shortLattice O i))
      (bS : Module.Basis (Fin i) ℚ (shortSubspace O i)),
      ∀ j : Fin i, (bS j).val = toQ O (bO j).val := by
  have : Module.Free ℤ O.E := Module.Free.of_basis O.basis
  have : Module.Finite ℤ O.E := Module.Finite.of_basis O.basis
  let Lsub : Submodule ℤ O.E := (shortLattice O i).toIntSubmodule
  have : Module.Free ℤ Lsub := inferInstance
  have : Module.Finite ℤ Lsub := inferInstance
  let k := Module.finrank ℤ Lsub
  let bL : Module.Basis (Fin k) ℤ Lsub := Module.finBasis ℤ Lsub
  let vS : Fin k → shortSubspace O i := fun j => ⟨toQ O (bL j).val, (bL j).2⟩
  have hvS_li : LinearIndependent ℚ vS := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rcases exists_common_den_mul c with ⟨D, z, hD, hz⟩
    have hsumZ : toQ O (∑ j : Fin k, z j • (bL j).val) = 0 := by
      rw [map_sum]
      have h1 : ∑ j : Fin k, toQ O (z j • (bL j).val) = (D : ℚ) • ∑ j : Fin k, c j • (vS j).val := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_zsmul, smul_smul, hz j]
        change (z j : ℤ) • ((1 : ℚ) ⊗ₜ[ℤ] (bL j).val) = (z j : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] (bL j).val)
        rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul']; simp
      have h2 : ∑ j : Fin k, c j • (vS j).val = 0 := by simpa using congr_arg Subtype.val hc
      rw [h1, h2, smul_zero]
    have hsum0 : ∑ j : Fin k, z j • bL j = 0 := by
      apply Subtype.ext
      have h0 : ∑ j : Fin k, z j • (bL j).val = 0 := toQ_injective O (by simpa using hsumZ)
      simpa using h0
    have hz0 : ∀ j, z j = 0 := Fintype.linearIndependent_iff.mp bL.linearIndependent z hsum0
    intro j
    have hDj : (D : ℚ) * c j = 0 := by rw [hz j, hz0 j, Int.cast_zero]
    exact (mul_eq_zero.mp hDj).resolve_left (Nat.cast_ne_zero.mpr hD.ne')
  have hvS_span : Submodule.span ℚ (Set.range vS) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, hy⟩ _
    rcases exists_pos_nat_smul_mem_toQ O y with ⟨d, x, hd, hdx⟩
    have hx_mem : x ∈ Lsub := by
      change toQ O x ∈ shortSubspace O i
      rw [← hdx]
      exact (shortSubspace O i).smul_mem (d : ℚ) hy
    have hx_eq : (⟨x, hx_mem⟩ : Lsub) = ∑ j : Fin k, bL.repr ⟨x, hx_mem⟩ j • bL j :=
      (bL.sum_repr ⟨x, hx_mem⟩).symm
    have hy_eq : (⟨y, hy⟩ : shortSubspace O i) =
        ∑ j : Fin k, ((bL.repr ⟨x, hx_mem⟩ j : ℚ) / (d : ℚ)) • vS j := by
      apply Subtype.ext
      have hdne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      apply smul_right_injective (RatAlg O) hdne
      dsimp only
      rw [hdx]
      have hxval : x = ∑ j : Fin k, bL.repr ⟨x, hx_mem⟩ j • (bL j).val := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using congr_arg Subtype.val hx_eq
      conv_lhs => rw [hxval, map_sum]
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, smul_smul, mul_div_cancel₀ _ hdne]
      change (bL.repr ⟨x, hx_mem⟩ j : ℤ) • ((1 : ℚ) ⊗ₜ[ℤ] (bL j).val) =
        (bL.repr ⟨x, hx_mem⟩ j : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] (bL j).val)
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul']; simp
    rw [hy_eq]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let bSk : Module.Basis (Fin k) ℚ (shortSubspace O i) := Module.Basis.mk hvS_li hvS_span.ge
  have hki : k = i := by
    have h1 := Module.finrank_eq_card_basis bSk
    rw [hdim, Fintype.card_fin] at h1
    exact h1.symm
  let e : Fin k ≃ Fin i := finCongr hki
  let eL : Lsub ≃ₗ[ℤ] shortLattice O i :=
    { toFun := id, invFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let bO : Module.Basis (Fin i) ℤ (shortLattice O i) := (bL.reindex e).map eL
  let bS : Module.Basis (Fin i) ℚ (shortSubspace O i) := bSk.reindex e
  refine ⟨bO, bS, fun j => ?_⟩
  simp only [bO, bS, Module.Basis.map_apply, Module.Basis.reindex_apply, eL,
    bSk, Module.Basis.coe_mk, vS]
  rfl

/-! ## Part 3: Modular Helpers for Lemma 4.1 (`lem:gap-traps`) -/

private noncomputable def colToRealMatQ {g : ℕ} (O : RosatiEndOrder g) (v : Fin 3 → RatAlg O) :
    Matrix (Fin 3 × Fin (2 * g)) (Fin (2 * g)) ℝ :=
  Matrix.of fun p b => rhoQ O (v p.1) p.2 b

private lemma colToRealMatQ_mulVec {g : ℕ} (O : RosatiEndOrder g)
    (G : Matrix (Fin 3) (Fin 3) (RatAlg O)) (v : Fin 3 → RatAlg O) :
    colToRealMatQ O (G.mulVec v) = rho3Q O G * colToRealMatQ O v := by
  ext ⟨k, a⟩ b
  simp only [colToRealMatQ, rho3Q, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.of_apply, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.sum_apply,
    Matrix.mul_apply]
  rw [Fintype.sum_prod_type]

private lemma trace_colToRealMatQ_toQ {g : ℕ} (O : RosatiEndOrder g) (v : Fin 3 → O.E) :
    Matrix.trace ((colToRealMatQ O (fun k => toQ O (v k)))ᵀ *
        colToRealMatQ O (fun k => toQ O (v k))) =
      ∑ k : Fin 3, (rosatiNormSq O (v k) : ℝ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    colToRealMatQ, Matrix.of_apply, rhoQ_toQ, rosatiNormSq_eq_sum_sq']
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => (sq _).symm

private lemma ortho_preserves_rosati_inner {g : ℕ} (O : RosatiEndOrder g)
    (G : Matrix (Fin 3) (Fin 3) (RatAlg O)) (hG : matStarQ O G * G = 1)
    (u v : Fin 3 → RatAlg O) :
    Matrix.trace ((colToRealMatQ O (G.mulVec u))ᵀ * colToRealMatQ O (G.mulVec v)) =
      Matrix.trace ((colToRealMatQ O u)ᵀ * colToRealMatQ O v) := by
  have hρG : (rho3Q O G)ᵀ * rho3Q O G = 1 := by
    rw [← rho3Q_matStarQ, ← map_mul, hG, map_one]
  rw [colToRealMatQ_mulVec, colToRealMatQ_mulVec, Matrix.transpose_mul]
  calc Matrix.trace ((colToRealMatQ O u)ᵀ * (rho3Q O G)ᵀ * (rho3Q O G * colToRealMatQ O v))
      = Matrix.trace ((colToRealMatQ O u)ᵀ * ((rho3Q O G)ᵀ * rho3Q O G) * colToRealMatQ O v) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((colToRealMatQ O u)ᵀ * colToRealMatQ O v) := by rw [hρG, Matrix.mul_one]

/-- Modular helper: any orthogonal `ℚ`-linear automorphism `GS` of `S_i^3` induced by `G` with
`G^* G = 1` satisfies `|det GS| = 1`. -/
private lemma ortho_det_abs_one {g : ℕ} (O : RosatiEndOrder g) (i : ℕ)
    (G : Matrix (Fin 3) (Fin 3) (RatAlg O)) (hG_ortho : matStarQ O G * G = 1)
    (GS : (Fin 3 → shortSubspace O i) ≃ₗ[ℚ] (Fin 3 → shortSubspace O i))
    (hGS_val : ∀ (v : Fin 3 → shortSubspace O i) (k : Fin 3),
      (GS v k).val = G.mulVec (fun l => (v l).val) k)
    (bO3 : Module.Basis (Fin 3 × Fin i) ℤ (Fin 3 → shortLattice O i))
    (bS3 : Module.Basis (Fin 3 × Fin i) ℚ (Fin 3 → shortSubspace O i))
    (hbOS3 : ∀ (p : Fin 3 × Fin i) (k : Fin 3), (bS3 p k).val = toQ O (bO3 p k).val) :
    |LinearMap.det GS.toLinearMap| = 1 := by
  let MG : Matrix (Fin 3 × Fin i) (Fin 3 × Fin i) ℚ :=
    LinearMap.toMatrix bS3 bS3 GS.toLinearMap
  let MG_R : Matrix (Fin 3 × Fin i) (Fin 3 × Fin i) ℝ := MG.map (Rat.castHom ℝ)
  let GramR : Matrix (Fin 3 × Fin i) (Fin 3 × Fin i) ℝ :=
    Matrix.of fun p q =>
      Matrix.trace ((colToRealMatQ O (fun k => (bS3 p k).val))ᵀ *
        colToRealMatQ O (fun k => (bS3 q k).val))
  have hGram_eq : MG_Rᵀ * GramR * MG_R = GramR := by
    ext p q
    have hGS_col : ∀ r : Fin 3 × Fin i,
        colToRealMatQ O (G.mulVec (fun k => (bS3 r k).val)) =
          ∑ s : Fin 3 × Fin i, MG_R s r • colToRealMatQ O (fun k => (bS3 s k).val) := by
      intro r
      have h1 : GS (bS3 r) = ∑ s : Fin 3 × Fin i, MG s r • bS3 s := by
        have := (bS3.sum_repr (GS (bS3 r))).symm
        refine this.trans (Finset.sum_congr rfl fun s _ => ?_)
        simp [MG, LinearMap.toMatrix_apply]
      ext ⟨k, a⟩ b
      have hk : G.mulVec (fun l => (bS3 r l).val) k =
          ∑ s : Fin 3 × Fin i, MG s r • (bS3 s k).val := by
        rw [← hGS_val (bS3 r) k, h1]
        simp
      simp only [colToRealMatQ, Matrix.of_apply, hk, map_sum, rhoQ_smul, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, MG_R, Matrix.map_apply, Rat.coe_castHom]
    have hortho := ortho_preserves_rosati_inner O G hG_ortho
      (fun k => (bS3 p k).val) (fun k => (bS3 q k).val)
    rw [hGS_col p, hGS_col q] at hortho
    have hLHS : Matrix.trace
        ((∑ s : Fin 3 × Fin i, MG_R s p • colToRealMatQ O (fun k => (bS3 s k).val))ᵀ *
          ∑ t : Fin 3 × Fin i, MG_R t q • colToRealMatQ O (fun k => (bS3 t k).val)) =
        (MG_Rᵀ * GramR * MG_R) p q := by
      rw [Matrix.transpose_sum, Matrix.sum_mul, Matrix.trace_sum]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, GramR, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.transpose_smul, Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
        smul_eq_mul]
      ring
    rw [← hLHS, hortho]
    rfl
  have hGram_det_ne : GramR.det ≠ 0 := by
    let GramZ : Matrix (Fin 3 × Fin i) (Fin 3 × Fin i) ℤ :=
      Matrix.of fun p q => betaH O (productPolarization O)
        (fun k => (bO3 p k).val) (fun k => (bO3 q k).val)
    have hGram_cast : GramR = GramZ.map (Int.castRingHom ℝ) := by
      ext p q
      have hbeta1 : ∀ u v : Fin 3 → O.E,
          (betaH O (productPolarization O) u v : ℝ) =
            ∑ k : Fin 3, ∑ a : Fin (2 * g), ∑ b : Fin (2 * g), O.ρ (u k) b a * O.ρ (v k) b a := by
        intro u v
        rw [betaH, O.trInt_eq, colPairing]
        have hcol : ∑ k : Fin 3, ∑ l : Fin 3, O.star (u k) * (productPolarization O).mat k l * v l =
            ∑ k : Fin 3, O.star (u k) * v k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single k]
          · simp [productPolarization]
          · intro l _ hlk; simp [productPolarization, Ne.symm hlk]
          · intro h; exact absurd (Finset.mem_univ k) h
        rw [hcol, map_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, O.ρ_star, Matrix.trace]
        simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      simp only [GramR, GramZ, Matrix.of_apply, Matrix.map_apply, Int.coe_castRingHom]
      rw [hbeta1]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        colToRealMatQ, Matrix.of_apply, hbOS3, rhoQ_toQ]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
    have hdetQ_ne : (GramZ.map (Int.castRingHom ℚ)).det ≠ 0 := by
      intro hdet0
      have hnotinj : ¬ Function.Injective (GramZ.map (Int.castRingHom ℚ)).mulVec := by
        intro hinj
        exact ((Matrix.isUnit_iff_isUnit_det _).mp
          (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero hdet0
      have hker : ∃ c : Fin 3 × Fin i → ℚ, c ≠ 0 ∧ (GramZ.map (Int.castRingHom ℚ)) *ᵥ c = 0 := by
        by_contra hall; push Not at hall; apply hnotinj
        intro x y hxy; by_contra hne
        exact hall (x - y) (sub_ne_zero.mpr hne) (by rw [Matrix.mulVec_sub, hxy, sub_self])
      rcases hker with ⟨c, hc_ne, hc_zero⟩
      rcases exists_common_den_mul c with ⟨D, w, hD, hw_cast⟩
      have hw_ne : w ≠ 0 := by
        intro h0; apply hc_ne; ext p
        have hp := hw_cast p; rw [congr_fun h0 p] at hp
        simp only [Pi.zero_apply, Int.cast_zero] at hp
        exact (mul_eq_zero.mp hp).resolve_left (Nat.cast_ne_zero.mpr hD.ne')
      have hGw : GramZ *ᵥ w = 0 := by
        ext p
        have h1 : ((GramZ.map (Int.castRingHom ℚ)) *ᵥ (fun q => (w q : ℚ))) p = 0 := by
          have hfun : (fun q => (w q : ℚ)) = (D : ℚ) • c := funext fun q => (hw_cast q).symm
          rw [hfun, Matrix.mulVec_smul, hc_zero, smul_zero, Pi.zero_apply]
        have h2 : (((GramZ *ᵥ w) p : ℤ) : ℚ) = 0 := by
          simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
          simpa [Matrix.mulVec, dotProduct] using h1
        exact Int.cast_injective h2
      have hquad0 : ((w ⬝ᵥ GramZ *ᵥ w : ℤ) : ℝ) = 0 := by rw [hGw, dotProduct_zero, Int.cast_zero]
      let v : Fin 3 → shortLattice O i := ∑ p, w p • bO3 p
      have hv_ne : v ≠ 0 := by
        intro h0; apply hw_ne; ext p
        have := congr_arg (fun z => bO3.repr z p) h0
        simpa [v, map_sum, Module.Basis.repr_self, Finsupp.single_apply] using this
      have hquad_eq : ((w ⬝ᵥ GramZ *ᵥ w : ℤ) : ℝ) = ∑ k : Fin 3, (rosatiNormSq O (v k).val : ℝ) := by
        have hcol_v : colToRealMatQ O (fun k => toQ O (v k).val) =
            ∑ p, (w p : ℝ) • colToRealMatQ O (fun k => (bS3 p k).val) := by
          ext ⟨k, a⟩ b
          have hv_k : (v k).val = ∑ p, w p • (bO3 p k).val := by
            simp [v, Finset.sum_apply, Pi.smul_apply]
          simp only [colToRealMatQ, Matrix.of_apply, rhoQ_toQ, hv_k, map_sum, Matrix.sum_apply,
            Matrix.smul_apply, smul_eq_mul, hbOS3]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [map_zsmul, Matrix.smul_apply, zsmul_eq_mul]
        rw [← trace_colToRealMatQ_toQ O (fun k => (v k).val), hcol_v]
        rw [Matrix.transpose_sum, Matrix.sum_mul, Matrix.trace_sum]
        simp only [dotProduct, Matrix.mulVec, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Matrix.transpose_smul, Matrix.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
          smul_eq_mul]
        have hGq : (GramZ p q : ℝ) = GramR p q := by rw [hGram_cast]; simp
        rw [hGq]
        dsimp only [GramR, Matrix.of_apply]
        ring
      rw [hquad_eq] at hquad0
      have hall0 : ∀ k : Fin 3, (rosatiNormSq O (v k).val : ℝ) = 0 :=
        fun k => (Finset.sum_eq_zero_iff_of_nonneg fun l _ => by
          exact_mod_cast rosatiNormSq_nonneg' O (v l).val).mp hquad0 k (Finset.mem_univ k)
      apply hv_ne; ext k
      have hsq0 := hall0 k
      rw [rosatiNormSq_eq_sum_sq'] at hsq0
      apply O.ρ_injective; ext a b
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a' _ =>
        Finset.sum_nonneg fun b' _ => sq_nonneg (O.ρ (v k).val a' b')).mp hsq0 a (Finset.mem_univ a)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b' _ =>
        sq_nonneg (O.ρ (v k).val a b')).mp h1 b (Finset.mem_univ b)
      simpa using sq_eq_zero_iff.mp h2
    rw [hGram_cast]
    have hcast : ((GramZ.map (Int.castRingHom ℚ)).det : ℝ) = (GramZ.map (Int.castRingHom ℝ)).det := by
      have h1 := RingHom.map_det (Rat.castHom ℝ) (GramZ.map (Int.castRingHom ℚ))
      simpa [RingHom.mapMatrix_apply, Matrix.map_map, Function.comp_def, Rat.cast_intCast] using h1
    rw [← hcast]
    exact Rat.cast_ne_zero.mpr hdetQ_ne
  have hdet_sqR : MG_R.det ^ 2 = 1 := by
    have h1 := congr_arg Matrix.det hGram_eq
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h1
    have h2 : MG_R.det ^ 2 * GramR.det = 1 * GramR.det := by linarith [h1, sq MG_R.det]
    exact mul_right_cancel₀ hGram_det_ne h2
  have hdet_sq : MG.det ^ 2 = 1 := by
    have hcast : ((MG.det ^ 2 : ℚ) : ℝ) = (1 : ℝ) := by
      have h1 := RingHom.map_det (Rat.castHom ℝ) MG
      have h2 : (MG.det : ℝ) = MG_R.det := by simpa [MG_R, RingHom.mapMatrix_apply] using h1
      rw [Rat.cast_pow, h2, hdet_sqR]
    exact Rat.cast_injective (by simpa only [Rat.cast_pow, Rat.cast_one] using hcast)
  have hdet_eq : LinearMap.det GS.toLinearMap = MG.det := (LinearMap.det_toMatrix bS3 _).symm
  rw [hdet_eq]
  rcases sq_eq_one_iff.mp hdet_sq with h1 | h1 <;> simp [h1]

/-- Modular helper: a full-rank subgroup of `O_i^3` containing `d • O_i^3` (`d > 0`) admits a
`ℤ`-basis indexed by `Fin 3 × Fin i`. -/
private lemma full_rank_subgroup_basis {g : ℕ} (O : RosatiEndOrder g) (i : ℕ)
    (bO3 : Module.Basis (Fin 3 × Fin i) ℤ (Fin 3 → shortLattice O i))
    (L : AddSubgroup (Fin 3 → shortLattice O i)) (d : ℕ) (hd : 0 < d)
    (hfull : ∀ v, (d : ℤ) • v ∈ L) :
    Nonempty (Module.Basis (Fin 3 × Fin i) ℤ L) := by
  have : Module.Free ℤ (Fin 3 → shortLattice O i) := Module.Free.of_basis bO3
  have : Module.Finite ℤ (Fin 3 → shortLattice O i) := Module.Finite.of_basis bO3
  let Lsub : Submodule ℤ (Fin 3 → shortLattice O i) := L.toIntSubmodule
  have : Module.Free ℤ Lsub := inferInstance
  have : Module.Finite ℤ Lsub := inferInstance
  have hle : Module.finrank ℤ Lsub ≤ Fintype.card (Fin 3 × Fin i) := by
    have h1 := Submodule.finrank_le Lsub
    rwa [Module.finrank_eq_card_basis bO3] at h1
  have hge : Fintype.card (Fin 3 × Fin i) ≤ Module.finrank ℤ Lsub := by
    let f : (Fin 3 → shortLattice O i) →ₗ[ℤ] Lsub :=
      { toFun := fun v => ⟨(d : ℤ) • v, hfull v⟩
        map_add' := fun u v => by ext; simp [smul_add]
        map_smul' := fun c v => by
          apply Subtype.ext
          change (d : ℤ) • (c • v) = c • ((d : ℤ) • v)
          exact smul_comm (d : ℤ) c v }
    have hf_inj : Function.Injective f := by
      intro u v huv
      have h1 : (d : ℤ) • u = (d : ℤ) • v := congr_arg Subtype.val huv
      ext k
      have h2 := congr_arg (fun z : shortLattice O i => z.val) (congr_fun h1 k)
      have h3 : (d : ℚ) • toQ O (u k).val = (d : ℚ) • toQ O (v k).val := by
        have h4 := congr_arg (toQ O) h2
        simp only [Pi.smul_apply, AddSubgroup.coe_zsmul, map_zsmul] at h4
        change (d : ℤ) • ((1 : ℚ) ⊗ₜ[ℤ] (u k).val) = (d : ℤ) • ((1 : ℚ) ⊗ₜ[ℤ] (v k).val) at h4
        change (d : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] (u k).val) = (d : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] (v k).val)
        rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul'] at h4 ⊢
        have hd1 : ((d : ℤ) • (1 : ℚ)) = ((d : ℚ) • (1 : ℚ)) := by simp
        rwa [hd1] at h4
      exact toQ_injective O (smul_right_injective (RatAlg O) (Nat.cast_ne_zero.mpr hd.ne') h3)
    exact (bO3.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hf_inj)).fintype_card_le_finrank
  have heq : Module.finrank ℤ Lsub = Fintype.card (Fin 3 × Fin i) := le_antisymm hle hge
  exact ⟨(Module.finBasis ℤ Lsub).reindex ((finCongr heq).trans (Fintype.equivFin (Fin 3 × Fin i)).symm)⟩

/-- Modular helper: `scaledLambda O i T m` contains `m^2 • O_i^3` whenever `m • T⁻¹` is integral. -/
private lemma scaledLambda_contains_sq_smul {g : ℕ} (O : RosatiEndOrder g) (i m : ℕ)
    (T : (Matrix (Fin 3) (Fin 3) (RatAlg O))ˣ)
    (hTinv : ∃ Ainv : Matrix (Fin 3) (Fin 3) O.E, (m : ℚ) • T⁻¹.val = matToQ O Ainv)
    (v : Fin 3 → shortLattice O i) :
    ((m ^ 2 : ℕ) : ℤ) • v ∈ scaledLambda O i T.val m := by
  rcases hTinv with ⟨Ainv, hAinv⟩
  refine ⟨Ainv.mulVec (fun l => (v l).val), ?_⟩
  have h1 : (fun l => toQ O (Ainv.mulVec (fun r => (v r).val) l)) =
      (matToQ O Ainv).mulVec (fun r => toQ O (v r).val) := by
    ext l; simp [Matrix.mulVec, dotProduct, matToQ, map_sum, map_mul]
  rw [h1, ← hAinv, ratMat_smul_mulVec', ratMat_mulVec_smul', Matrix.mulVec_mulVec,
    Units.mul_inv, Matrix.one_mulVec, smul_smul]
  ext l
  simp only [Pi.smul_apply, AddSubgroup.coe_zsmul]
  change ((m : ℚ) * (m : ℚ)) • ((1 : ℚ) ⊗ₜ[ℤ] (v l).val) =
    (1 : ℚ) ⊗ₜ[ℤ] (((m ^ 2 : ℕ) : ℤ) • (v l).val)
  rw [TensorProduct.smul_tmul', ← TensorProduct.smul_tmul]
  congr 1
  simp [sq]

/-- Modular helper: if `ψ : Lm ≃ₗ[ℤ] Ln` intertwines `n • GS` and `m • id` with `|det GS| = 1`,
then `n^{3 i} * Lm.index = m^{3 i} * Ln.index`. -/
private lemma index_eq_of_intertwined_ortho {g : ℕ} (O : RosatiEndOrder g) (i m n : ℕ)
    (bO3 : Module.Basis (Fin 3 × Fin i) ℤ (Fin 3 → shortLattice O i))
    (bS3 : Module.Basis (Fin 3 × Fin i) ℚ (Fin 3 → shortSubspace O i))
    (toS3 : (Fin 3 → shortLattice O i) →ₗ[ℤ] (Fin 3 → shortSubspace O i))
    (htoS3_basis : ∀ p : Fin 3 × Fin i, toS3 (bO3 p) = bS3 p)
    (GS : (Fin 3 → shortSubspace O i) ≃ₗ[ℚ] (Fin 3 → shortSubspace O i))
    (hGS_det_abs : |LinearMap.det GS.toLinearMap| = 1)
    (Lm Ln : AddSubgroup (Fin 3 → shortLattice O i))
    (bLm : Module.Basis (Fin 3 × Fin i) ℤ Lm)
    (bLn : Module.Basis (Fin 3 × Fin i) ℤ Ln)
    (ψ : Lm ≃ₗ[ℤ] Ln)
    (hψ : ∀ v : Lm, (n : ℚ) • GS (toS3 v.val) = (m : ℚ) • toS3 (ψ v).val) :
    (n : ℚ) ^ (3 * i) * (Lm.index : ℚ) = (m : ℚ) ^ (3 * i) * (Ln.index : ℚ) := by
  have hrepr_toS3 : ∀ (v : Fin 3 → shortLattice O i) (p : Fin 3 × Fin i),
      bS3.repr (toS3 v) p = (bO3.repr v p : ℚ) := by
    intro v p
    have hv : v = ∑ r, bO3.repr v r • bO3 r := (bO3.sum_repr v).symm
    conv_lhs => rw [hv, map_sum, map_sum]
    rw [Finsupp.coe_finsetSum, Finset.sum_apply]
    rw [Finset.sum_eq_single p]
    · rw [map_zsmul, htoS3_basis, map_zsmul, Finsupp.coe_smul, Pi.smul_apply,
        Module.Basis.repr_self, Finsupp.single_eq_same, zsmul_eq_mul, mul_one]
    · intro r _ hrp
      rw [map_zsmul, htoS3_basis, map_zsmul, Finsupp.coe_smul, Pi.smul_apply,
        Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hrp), smul_zero]
    · intro h; exact absurd (Finset.mem_univ p) h
  have hind_eq : ∀ (L : AddSubgroup (Fin 3 → shortLattice O i))
      (bL : Module.Basis (Fin 3 × Fin i) ℤ L),
      (L.index : ℚ) = |bS3.det (fun p => toS3 (bL p).val)| := by
    intro L bL
    rw [AddSubgroup.index_eq_natAbs_det bO3 L bL]
    have hdet_eq : (bO3.det (fun p => (bL p).val) : ℚ) = bS3.det (fun p => toS3 (bL p).val) := by
      rw [Module.Basis.det_apply, Module.Basis.det_apply]
      have h1 := RingHom.map_det (Int.castRingHom ℚ) (bO3.toMatrix fun p => (bL p).val)
      have h2 : ((bO3.toMatrix fun p => (bL p).val).det : ℚ) =
          ((bO3.toMatrix fun p => (bL p).val).map (Int.castRingHom ℚ)).det := by
        simpa [RingHom.mapMatrix_apply] using h1
      rw [h2]
      congr 1; ext p q
      simp only [Matrix.map_apply, Int.coe_castRingHom, Module.Basis.toMatrix_apply, hrepr_toS3]
    rw [← hdet_eq, ← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
  have hdet_smul : ∀ (c : ℚ) (u : Fin 3 × Fin i → Fin 3 → shortSubspace O i),
      bS3.det (fun p => c • u p) = c ^ (3 * i) * bS3.det u := by
    intro c u
    rw [Module.Basis.det_apply, Module.Basis.det_apply]
    have hmat : bS3.toMatrix (fun p => c • u p) = c • bS3.toMatrix u := by
      ext r q
      simp [Module.Basis.toMatrix_apply]
    rw [hmat, Matrix.det_smul, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hdet_LHS : |bS3.det (fun p => (n : ℚ) • GS (toS3 (bLm p).val))| =
      (n : ℚ) ^ (3 * i) * |bS3.det (fun p => toS3 (bLm p).val)| := by
    have hcomp : bS3.det (fun p => GS (toS3 (bLm p).val)) =
        LinearMap.det GS.toLinearMap * bS3.det (fun p => toS3 (bLm p).val) := by
      rw [Module.Basis.det_apply, Module.Basis.det_apply, ← LinearMap.det_toMatrix bS3]
      have hmat : bS3.toMatrix (fun p => GS (toS3 (bLm p).val)) =
          LinearMap.toMatrix bS3 bS3 GS.toLinearMap * bS3.toMatrix (fun p => toS3 (bLm p).val) := by
        ext r q
        simp only [Module.Basis.toMatrix_apply, Matrix.mul_apply, LinearMap.toMatrix_apply]
        have hu : toS3 (bLm q).val = ∑ s, bS3.repr (toS3 (bLm q).val) s • bS3 s :=
          (bS3.sum_repr _).symm
        conv_lhs => rw [hu, map_sum]
        simp [map_sum, map_smul, mul_comm]
      rw [hmat, Matrix.det_mul]
    rw [hdet_smul, hcomp, abs_mul, abs_mul, hGS_det_abs, one_mul, abs_of_nonneg (by positivity)]
  have hdet_RHS : |bS3.det (fun p => (m : ℚ) • toS3 (ψ (bLm p)).val)| =
      (m : ℚ) ^ (3 * i) * |bS3.det (fun p => toS3 (bLn p).val)| := by
    let eB := bLn.equiv (bLm.map ψ) (Equiv.refl _)
    let P : Matrix (Fin 3 × Fin i) (Fin 3 × Fin i) ℤ := LinearMap.toMatrix bLn bLn eB.toLinearMap
    let Pi : Matrix (Fin 3 × Fin i) (Fin 3 × Fin i) ℤ := LinearMap.toMatrix bLn bLn eB.symm.toLinearMap
    have hP_unit : P.det * Pi.det = 1 := by
      rw [← Matrix.det_mul, ← LinearMap.toMatrix_mul]
      have hcomp : eB.toLinearMap.comp eB.symm.toLinearMap = LinearMap.id :=
        LinearMap.ext fun x => eB.apply_symm_apply x
      change (LinearMap.toMatrix bLn bLn (eB.toLinearMap.comp eB.symm.toLinearMap)).det = 1
      rw [hcomp, LinearMap.toMatrix_id, Matrix.det_one]
    have hP_abs : |(P.det : ℚ)| = 1 := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hP_unit with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
    have hψ_mat : bS3.toMatrix (fun p => toS3 (ψ (bLm p)).val) =
        bS3.toMatrix (fun p => toS3 (bLn p).val) * P.map (Int.castRingHom ℚ) := by
      ext r q
      have hq : ψ (bLm q) = ∑ s, P s q • bLn s := by
        have := (bLn.sum_repr (ψ (bLm q))).symm
        refine this.trans (Finset.sum_congr rfl fun s _ => ?_)
        simp [P, eB, LinearMap.toMatrix_apply]
      have hqS : toS3 (ψ (bLm q)).val = ∑ s, (P s q : ℚ) • toS3 (bLn s).val := by
        have hval : (ψ (bLm q)).val = ∑ s, P s q • (bLn s).val := by
          simpa only [AddSubmonoidClass.coe_finsetSum, AddSubgroup.coe_zsmul] using
            congr_arg Subtype.val hq
        rw [hval, map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]
      simp only [Module.Basis.toMatrix_apply, hqS, map_sum, map_smul, Finsupp.coe_finsetSum,
        Finsupp.coe_smul, Finset.sum_apply, Matrix.mul_apply,
        Matrix.map_apply, Int.coe_castRingHom]
      refine Finset.sum_congr rfl fun s _ => mul_comm _ _
    have hPdet : (P.map (Int.castRingHom ℚ)).det = (P.det : ℚ) := by
      simpa [RingHom.mapMatrix_apply] using (RingHom.map_det (Int.castRingHom ℚ) P).symm
    have h1 : bS3.det (fun p => (m : ℚ) • toS3 (ψ (bLm p)).val) =
        (m : ℚ) ^ (3 * i) * (bS3.det (fun p => toS3 (bLn p).val) * (P.det : ℚ)) := by
      rw [hdet_smul, Module.Basis.det_apply, hψ_mat, Matrix.det_mul, hPdet, ← Module.Basis.det_apply]
    rw [h1, abs_mul, abs_mul, hP_abs, mul_one, abs_of_nonneg (by positivity)]
  rw [hind_eq Lm bLm, hind_eq Ln bLn, ← hdet_LHS, ← hdet_RHS]
  congr 2
  funext p
  exact hψ (bLm p)

/-- Lemma 4.1 (Invariance of relative covolumes) proved. -/
theorem lemma_4_1_gap_traps_proved {g : ℕ} (hg : 0 < g) (O : RosatiEndOrder g)
    (i : ℕ) (_hi1 : 1 ≤ i) (hir : i < O.r)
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
    relCovolume O i Tm.val m = relCovolume O i Tn.val n := by
  set U := productGenusCount O
  have hU_ge1 : 1 ≤ U := by
    by_contra h0
    have hU0 : U = 0 := by omega
    rw [hU0] at hm_le hn_le
    omega
  have hmn_le : (m : ℝ) * (n : ℝ) ≤ 4 * (U : ℝ) ^ 2 - 1 := by
    have hnat : m * n ≤ (2 * U + 1) * (2 * U - 1) := by
      rcases hm_odd with ⟨km, rfl⟩
      rcases hn_odd with ⟨kn, rfl⟩
      have hkm : km ≤ U := by omega
      have hkn : kn ≤ U := by omega
      have hne : km ≠ kn := by omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : 2 * km + 1 ≤ 2 * U - 1 := by omega
        exact Nat.mul_le_mul h1 hn_le |>.trans_eq (Nat.mul_comm _ _)
      · have h1 : 2 * kn + 1 ≤ 2 * U - 1 := by omega
        exact Nat.mul_le_mul hm_le h1
    have hR : ((m * n : ℕ) : ℝ) ≤ (((2 * U + 1) * (2 * U - 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    have hsub : ((2 * U - 1 : ℕ) : ℝ) = 2 * (U : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    push_cast at hR; rw [hsub] at hR; linarith
  have hbi_ge : Real.sqrt (2 * g : ℝ) ≤ bVal O i := le_max_left _ _
  have hsqrt_pos : 0 < Real.sqrt (2 * g : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have h4U_ge3 : (3 : ℝ) ≤ 4 * (U : ℝ) ^ 2 - 1 := by
    have : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU_ge1
    nlinarith
  have hbi_lt : bVal O i < bVal O (i + 1) := by nlinarith
  have hb_succ_eq : bVal O (i + 1) = succMin O (i + 1) := by
    unfold bVal
    exact max_eq_right (by
      by_contra hlt; push Not at hlt
      have : bVal O (i + 1) = Real.sqrt (2 * g : ℝ) := max_eq_left hlt.le
      nlinarith)
  have hbi_lt_succ : bVal O i < succMin O (i + 1) := hb_succ_eq ▸ hbi_lt
  have hdim : Module.finrank ℚ (shortSubspace O i) = i :=
    finrank_shortSubspace_eq O hir hbi_lt_succ
  rcases heq with ⟨f, hf⟩
  let fQ : (Matrix (Fin 3) (Fin 3) (RatAlg O))ˣ := Units.map (matToQ O).toMonoidHom f
  let G_unit : (Matrix (Fin 3) (Fin 3) (RatAlg O))ˣ := Tn * fQ * Tm⁻¹
  let G : Matrix (Fin 3) (Fin 3) (RatAlg O) := G_unit.val
  have hG_ortho : matStarQ O G * G = 1 := by
    dsimp only [G, G_unit, fQ]
    simp only [Units.val_mul, Units.coe_map, matStarQ_mul]
    change matStarQ O Tm⁻¹.val * (matStarQ O (matToQ O f.val) * matStarQ O Tn.val) *
      (Tn.val * matToQ O f.val * Tm⁻¹.val) = 1
    rw [matStarQ_matToQ]
    have hstar_inv : matStarQ O Tm⁻¹.val * matStarQ O Tm.val = 1 := by
      rw [← matStarQ_mul, Units.mul_inv]
      ext a b
      simp only [matStarQ, Matrix.of_apply, Matrix.one_apply]
      by_cases h : a = b
      · subst h; simp only [↓reduceIte]
        have h1 : (1 : RatAlg O) = toQ O 1 := (map_one (toQ O)).symm
        rw [h1, starQ_toQ, O.star_one]
      · simp [h, Ne.symm h]
    calc matStarQ O Tm⁻¹.val * (matToQ O (matStar O f.val) * matStarQ O Tn.val) *
            (Tn.val * matToQ O f.val * Tm⁻¹.val)
        = matStarQ O Tm⁻¹.val *
            (matToQ O (matStar O f.val) * (matStarQ O Tn.val * Tn.val) * matToQ O f.val) *
            Tm⁻¹.val := by simp only [Matrix.mul_assoc]
      _ = matStarQ O Tm⁻¹.val * matToQ O Hm.mat * Tm⁻¹.val := by
            rw [← hHn_fac, ← map_mul, ← map_mul, hf]
      _ = (matStarQ O Tm⁻¹.val * matStarQ O Tm.val) * (Tm.val * Tm⁻¹.val) := by
            rw [hHm_fac]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hstar_inv, Units.mul_inv, mul_one]
  rcases hTm_inv_int with ⟨Aminv, hAminv⟩
  rcases hTn_int with ⟨An, hAn⟩
  let AG : Matrix (Fin 3) (Fin 3) O.E := An * f.val * Aminv
  have hmnG : ((m : ℚ) * (n : ℚ)) • G = matToQ O AG := by
    dsimp only [AG, G, G_unit, fQ]
    simp only [map_mul, Units.val_mul, Units.coe_map]
    rw [← hAn, ← hAminv, ratMat_smul_mul_left', ratMat_mul_smul_right', ratMat_smul_mul_left',
      smul_smul]
    rfl
  -- Gap traps `G` inside `(shortSubspace O i)^3`.
  have hG_maps_gen : ∀ (x : O.E), rosatiNorm O x ≤ bVal O i →
      ∀ (j k : Fin 3), G k j * toQ O x ∈ shortSubspace O i := by
    intro x hx j k
    let ej : Fin 3 → O.E := fun l => if l = j then x else 0
    let w : Fin 3 → O.E := AG.mulVec ej
    have hw_eq : (fun l => toQ O (w l)) = ((m : ℚ) * (n : ℚ)) • G.mulVec (fun l => toQ O (ej l)) := by
      have h1 : (fun l => toQ O (w l)) = (matToQ O AG).mulVec (fun r => toQ O (ej r)) := by
        ext l; simp [w, Matrix.mulVec, dotProduct, matToQ, map_sum, map_mul]
      rw [h1, ← hmnG, ratMat_smul_mulVec']
    have hnorm_sum : ∑ l : Fin 3, (rosatiNormSq O (w l) : ℝ) =
        ((m : ℝ) * (n : ℝ)) ^ 2 * (rosatiNormSq O x : ℝ) := by
      have h1 := trace_colToRealMatQ_toQ O w
      have hcol : colToRealMatQ O (fun l => toQ O (w l)) =
          ((m : ℝ) * (n : ℝ)) • colToRealMatQ O (G.mulVec (fun l => toQ O (ej l))) := by
        ext ⟨l, a⟩ b
        rw [hw_eq]
        simp only [colToRealMatQ, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
          rhoQ_smul, Rat.cast_mul, Rat.cast_natCast]
      rw [← h1, hcol, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
        Matrix.trace_smul, ortho_preserves_rosati_inner O G hG_ortho, trace_colToRealMatQ_toQ]
      have hej_sum : ∑ l : Fin 3, (rosatiNormSq O (ej l) : ℝ) = (rosatiNormSq O x : ℝ) := by
        rw [Finset.sum_eq_single j]
        · simp [ej]
        · intro l _ hlj; simp [ej, hlj, rosatiNormSq_eq_sum_sq']
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hej_sum, smul_eq_mul, smul_eq_mul]; ring
    have hwk_sq : (rosatiNormSq O (w k) : ℝ) ≤ ((m : ℝ) * (n : ℝ)) ^ 2 * (rosatiNormSq O x : ℝ) := by
      rw [← hnorm_sum]
      exact Finset.single_le_sum (f := fun l : Fin 3 => (rosatiNormSq O (w l) : ℝ))
        (fun l _ => by exact_mod_cast rosatiNormSq_nonneg' O (w l)) (Finset.mem_univ k)
    have hwk_norm : rosatiNorm O (w k) < succMin O (i + 1) := by
      have h1 : rosatiNorm O (w k) ≤ ((m : ℝ) * (n : ℝ)) * rosatiNorm O x := by
        dsimp only [rosatiNorm]
        calc Real.sqrt (rosatiNormSq O (w k) : ℝ)
            ≤ Real.sqrt (((m : ℝ) * (n : ℝ)) ^ 2 * (rosatiNormSq O x : ℝ)) :=
              Real.sqrt_le_sqrt hwk_sq
          _ = ((m : ℝ) * (n : ℝ)) * Real.sqrt (rosatiNormSq O x : ℝ) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      have h2 : ((m : ℝ) * (n : ℝ)) * rosatiNorm O x ≤ (4 * (U : ℝ) ^ 2 - 1) * bVal O i :=
        mul_le_mul hmn_le hx (Real.sqrt_nonneg _) (by linarith)
      linarith [hb_succ_eq ▸ hgap]
    have hwk_mem : toQ O (w k) ∈ shortSubspace O i :=
      mem_shortSubspace_of_lt_succMin O hir hbi_lt_succ hwk_norm
    have hwk_val : toQ O (w k) = ((m : ℚ) * (n : ℚ)) • (G k j * toQ O x) := by
      have := congr_fun hw_eq k
      simp only [Pi.smul_apply, Matrix.mulVec, dotProduct] at this
      rw [Finset.sum_eq_single j] at this
      · simpa [ej] using this
      · intro l _ hlj; simp [ej, hlj]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hmn_ne : ((m : ℚ) * (n : ℚ)) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hm_pos.ne')
      (Nat.cast_ne_zero.mpr hn_pos.ne')
    have hinv_mem : ((m : ℚ) * (n : ℚ))⁻¹ • toQ O (w k) ∈ shortSubspace O i :=
      (shortSubspace O i).smul_mem _ hwk_mem
    rwa [hwk_val, inv_smul_smul₀ hmn_ne] at hinv_mem
  have hG_maps_S : ∀ (v : Fin 3 → RatAlg O), (∀ l, v l ∈ shortSubspace O i) →
      ∀ k : Fin 3, G.mulVec v k ∈ shortSubspace O i := by
    intro v hv k
    simp only [Matrix.mulVec, dotProduct]
    refine Submodule.sum_mem _ fun j _ => ?_
    refine Submodule.span_induction ?_ ?_ ?_ ?_ (hv j)
    · rintro _ ⟨x, hx, rfl⟩; exact hG_maps_gen x hx j k
    · simp
    · intro a b _ _ ha hb; rw [mul_add]; exact (shortSubspace O i).add_mem ha hb
    · intro q a _ ha; rw [ratAlg_mul_smul_right]; exact (shortSubspace O i).smul_mem q ha
  have : FiniteDimensional ℚ (RatAlg O) := finiteDimensional_ratAlg O
  let GS_lin : (Fin 3 → shortSubspace O i) →ₗ[ℚ] (Fin 3 → shortSubspace O i) :=
    { toFun := fun v k => ⟨G.mulVec (fun l => (v l).val) k, hG_maps_S _ (fun l => (v l).2) k⟩
      map_add' := fun u v => by
        ext k
        change G.mulVec ((fun l => (u l).val) + (fun l => (v l).val)) k =
          G.mulVec (fun l => (u l).val) k + G.mulVec (fun l => (v l).val) k
        rw [Matrix.mulVec_add]; rfl
      map_smul' := fun q v => by
        ext k
        change G.mulVec (q • fun l => (v l).val) k = q • G.mulVec (fun l => (v l).val) k
        exact congr_fun (ratMat_mulVec_smul' q G (fun l => (v l).val)) k }
  have hGS_inj : Function.Injective GS_lin := by
    intro u v huv
    have hmul : G.mulVec (fun l => (u l).val) = G.mulVec (fun l => (v l).val) :=
      funext fun k => congr_arg Subtype.val (congr_fun huv k)
    have hback := congr_arg (G_unit⁻¹.val.mulVec) hmul
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec,
      Matrix.one_mulVec] at hback
    ext k; exact congr_fun hback k
  let GS : (Fin 3 → shortSubspace O i) ≃ₗ[ℚ] (Fin 3 → shortSubspace O i) :=
    LinearEquiv.ofInjectiveEndo GS_lin hGS_inj
  -- Build bases `bO3` and `bS3` and get `|det GS| = 1`.
  rcases exists_shortLattice_basis O hdim with ⟨bO, bS, hbOS⟩
  let bO3 : Module.Basis (Fin 3 × Fin i) ℤ (Fin 3 → shortLattice O i) :=
    Module.Basis.ofEquivFun
      { toFun := fun v p => bO.repr (v p.1) p.2
        map_add' := fun u v => by ext ⟨k, l⟩; simp
        map_smul' := fun c u => by ext ⟨k, l⟩; simp
        invFun := fun f k => bO.equivFun.symm (fun l => f (k, l))
        left_inv := fun v => funext fun k => bO.equivFun.symm_apply_apply (v k)
        right_inv := fun f => by
          ext ⟨k, l⟩; exact congr_fun (bO.equivFun.apply_symm_apply (fun j => f (k, j))) l }
  let bS3 : Module.Basis (Fin 3 × Fin i) ℚ (Fin 3 → shortSubspace O i) :=
    Module.Basis.ofEquivFun
      { toFun := fun v p => bS.repr (v p.1) p.2
        map_add' := fun u v => by ext ⟨k, l⟩; simp
        map_smul' := fun c u => by ext ⟨k, l⟩; simp
        invFun := fun f k => bS.equivFun.symm (fun l => f (k, l))
        left_inv := fun v => funext fun k => bS.equivFun.symm_apply_apply (v k)
        right_inv := fun f => by
          ext ⟨k, l⟩; exact congr_fun (bS.equivFun.apply_symm_apply (fun j => f (k, j))) l }
  let toS3 : (Fin 3 → shortLattice O i) →ₗ[ℤ] (Fin 3 → shortSubspace O i) :=
    { toFun := fun v k => ⟨toQ O (v k).val, (v k).2⟩
      map_add' := fun u v => by ext k; simp
      map_smul' := fun c u => by
        ext k; simp only [Pi.smul_apply, RingHom.id_apply]
        change toQ O (c • (u k).val) = c • toQ O (u k).val
        exact map_zsmul (toQ O) c (u k).val }
  have htoS3_basis : ∀ p : Fin 3 × Fin i, toS3 (bO3 p) = bS3 p := by
    rintro ⟨k, l⟩; ext k'
    have hO : ∀ a, bO3 (k, l) a = if a = k then bO l else 0 := by
      intro a; apply bO.repr.injective; ext j
      have h1 : bO3.repr (bO3 (k, l)) (a, j) = if (k, l) = (a, j) then 1 else 0 := by
        simp [Module.Basis.repr_self, Finsupp.single_apply]
      have h2 : bO3.repr (bO3 (k, l)) (a, j) = bO.repr (bO3 (k, l) a) j := rfl
      rw [← h2, h1]
      by_cases hak : a = k
      · subst hak; simp [Module.Basis.repr_self, Finsupp.single_apply]
      · simp [hak, Ne.symm hak]
    have hS : ∀ a, bS3 (k, l) a = if a = k then bS l else 0 := by
      intro a; apply bS.repr.injective; ext j
      have h1 : bS3.repr (bS3 (k, l)) (a, j) = if (k, l) = (a, j) then 1 else 0 := by
        simp [Module.Basis.repr_self, Finsupp.single_apply]
      have h2 : bS3.repr (bS3 (k, l)) (a, j) = bS.repr (bS3 (k, l) a) j := rfl
      rw [← h2, h1]
      by_cases hak : a = k
      · subst hak; simp [Module.Basis.repr_self, Finsupp.single_apply]
      · simp [hak, Ne.symm hak]
    change toQ O (bO3 (k, l) k').val = (bS3 (k, l) k').val
    rw [hO k', hS k']
    by_cases hkk' : k' = k
    · subst hkk'; simp [hbOS l]
    · simp [hkk']
  have hGS_det_abs : |LinearMap.det GS.toLinearMap| = 1 :=
    ortho_det_abs_one O i G hG_ortho GS (fun _ _ => rfl) bO3 bS3
      (fun p k => (congr_arg Subtype.val (congr_fun (htoS3_basis p) k)).symm)
  -- Get `ℤ`-bases of `scaledLambda Tm m` and `scaledLambda Tn n`.
  rcases full_rank_subgroup_basis O i bO3 (scaledLambda O i Tm.val m) (m ^ 2) (pow_pos hm_pos 2)
    (scaledLambda_contains_sq_smul O i m Tm ⟨Aminv, hAminv⟩) with ⟨bLm⟩
  rcases full_rank_subgroup_basis O i bO3 (scaledLambda O i Tn.val n) (n ^ 2) (pow_pos hn_pos 2)
    (scaledLambda_contains_sq_smul O i n Tn hTn_inv_int) with ⟨bLn⟩
  -- Intertwine `scaledLambda Tm m` and `scaledLambda Tn n` via `(n : ℚ) • GS (toS3 v) = (m : ℚ) • toS3 (ψ v)`.
  have hmap_Lm_to_Ln : ∀ v : scaledLambda O i Tm.val m,
      ∃ w : scaledLambda O i Tn.val n, (n : ℚ) • GS (toS3 v.val) = (m : ℚ) • toS3 w.val := by
    rintro ⟨v, e, he⟩
    let wE : Fin 3 → O.E := An.mulVec (f.val.mulVec e)
    have hwE_eq : (fun k => toQ O (wE k)) =
        (n : ℚ) • Tn.val.mulVec (fun l => toQ O ((f.val.mulVec e) l)) := by
      have h1 : (fun k => toQ O (wE k)) = (matToQ O An).mulVec (fun l => toQ O ((f.val.mulVec e) l)) := by
        funext k
        simp only [wE, matToQ, RingHom.mapMatrix_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
          map_sum, map_mul]
      rw [h1, ← hAn, ratMat_smul_mulVec']
    have hGS_eq : (n : ℚ) • (fun k => (GS (toS3 v) k).val) = (m : ℚ) • (fun k => toQ O (wE k)) := by
      have hf_eq : (fun l => toQ O ((f.val.mulVec e) l)) = fQ.val.mulVec (fun l => toQ O (e l)) := by
        ext l; simp [fQ, matToQ, Matrix.mulVec, dotProduct, map_sum, map_mul]
      have hGTm : G * Tm.val = Tn.val * fQ.val := by
        dsimp only [G, G_unit]
        simp only [Units.val_mul, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
      have hGS_v : (fun k => (GS (toS3 v) k).val) = G.mulVec (fun l => toQ O (v l).val) := rfl
      rw [hGS_v, ← he, hwE_eq, hf_eq, ratMat_mulVec_smul', Matrix.mulVec_mulVec, hGTm,
        Matrix.mulVec_mulVec, smul_comm (n : ℚ) (m : ℚ)]
    have hwE_mem : ∀ k, toQ O (wE k) ∈ shortSubspace O i := by
      intro k
      have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have hk := congr_fun hGS_eq k
      have hinv : toQ O (wE k) = (m : ℚ)⁻¹ • ((n : ℚ) • (GS (toS3 v) k).val) := by
        apply smul_right_injective (RatAlg O) hm_ne
        dsimp only
        rw [smul_inv_smul₀ hm_ne]
        exact hk.symm
      rw [hinv]
      exact (shortSubspace O i).smul_mem _ ((shortSubspace O i).smul_mem _ (GS (toS3 v) k).2)
    let wO : Fin 3 → shortLattice O i := fun k => ⟨wE k, hwE_mem k⟩
    refine ⟨⟨wO, ⟨f.val.mulVec e, hwE_eq.symm⟩⟩, ?_⟩
    ext k
    exact congr_fun hGS_eq k
  have hmap_Ln_to_Lm : ∀ w : scaledLambda O i Tn.val n,
      ∃ v : scaledLambda O i Tm.val m, (n : ℚ) • GS (toS3 v.val) = (m : ℚ) • toS3 w.val := by
    rintro ⟨w, e, he⟩
    rcases hTm_int with ⟨Am, hAm⟩
    let finv := (f⁻¹ : (Matrix (Fin 3) (Fin 3) O.E)ˣ).val
    let vE : Fin 3 → O.E := Am.mulVec (finv.mulVec e)
    have hvE_eq : (fun k => toQ O (vE k)) =
        (m : ℚ) • Tm.val.mulVec (fun l => toQ O ((finv.mulVec e) l)) := by
      have h1 : (fun k => toQ O (vE k)) = (matToQ O Am).mulVec (fun l => toQ O ((finv.mulVec e) l)) := by
        funext k
        simp only [vE, matToQ, RingHom.mapMatrix_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
          map_sum, map_mul]
      rw [h1, ← hAm, ratMat_smul_mulVec']
    have hGS_vE : (n : ℚ) • G.mulVec (fun k => toQ O (vE k)) =
        (m : ℚ) • (fun k => toQ O (w k).val) := by
      rw [hvE_eq, ratMat_mulVec_smul', Matrix.mulVec_mulVec]
      have hfinv_eq : (fun l => toQ O ((finv.mulVec e) l)) =
          fQ⁻¹.val.mulVec (fun l => toQ O (e l)) := by
        ext l; simp [finv, fQ, matToQ, Matrix.mulVec, dotProduct, map_sum, map_mul]
      have hGTm : G * Tm.val = Tn.val * fQ.val := by
        dsimp only [G, G_unit]
        simp only [Units.val_mul, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
      rw [hGTm, hfinv_eq, Matrix.mulVec_mulVec, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one,
        smul_comm (n : ℚ) (m : ℚ), he]
    have hvE_mem : ∀ k, toQ O (vE k) ∈ shortSubspace O i := by
      let pre := GS.symm ((m : ℚ) • toS3 w)
      have hpre_eq : (fun k => toQ O (vE k)) = (n : ℚ)⁻¹ • (fun k => (pre k).val) := by
        have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
        have h1 : G.mulVec (fun k => toQ O (vE k)) =
            G.mulVec ((n : ℚ)⁻¹ • (fun k => (pre k).val)) := by
          rw [ratMat_mulVec_smul']
          have hGpre : G.mulVec (fun k => (pre k).val) = (m : ℚ) • (fun k => toQ O (w k).val) := by
            ext k
            have h1 := congr_arg Subtype.val (congr_fun (GS.apply_symm_apply ((m : ℚ) • toS3 w)) k)
            exact h1
          rw [hGpre]
          apply smul_right_injective (Fin 3 → RatAlg O) hn_ne
          dsimp only
          rw [hGS_vE, smul_inv_smul₀ hn_ne]
        have h2 := congr_arg G_unit⁻¹.val.mulVec h1
        rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec,
          Matrix.one_mulVec] at h2
      intro k
      rw [congr_fun hpre_eq k]
      exact (shortSubspace O i).smul_mem _ (pre k).2
    let vO : Fin 3 → shortLattice O i := fun k => ⟨vE k, hvE_mem k⟩
    refine ⟨⟨vO, ⟨finv.mulVec e, hvE_eq.symm⟩⟩, ?_⟩
    ext k
    exact congr_fun hGS_vE k
  choose ψ_fun hψ_fun using hmap_Lm_to_Ln
  have htoS3_inj : Function.Injective toS3 := fun u v huv => by
    ext k; exact toQ_injective O (congr_arg Subtype.val (congr_fun huv k))
  have hψ_inj : Function.Injective ψ_fun := fun u v huv => by
    have h1 : (n : ℚ) • GS (toS3 u.val) = (n : ℚ) • GS (toS3 v.val) := by
      rw [hψ_fun u, hψ_fun v, huv]
    exact Subtype.ext (htoS3_inj (GS.injective
      (smul_right_injective _ (Nat.cast_ne_zero.mpr hn_pos.ne') h1)))
  have hψ_surj : Function.Surjective ψ_fun := fun w => by
    rcases hmap_Ln_to_Lm w with ⟨v, hv⟩
    refine ⟨v, ?_⟩
    have h1 : (m : ℚ) • toS3 (ψ_fun v).val = (m : ℚ) • toS3 w.val := by rw [← hψ_fun v, hv]
    exact Subtype.ext (htoS3_inj (smul_right_injective _ (Nat.cast_ne_zero.mpr hm_pos.ne') h1))
  let ψ : scaledLambda O i Tm.val m ≃ₗ[ℤ] scaledLambda O i Tn.val n :=
    LinearEquiv.ofBijective
      { toFun := ψ_fun
        map_add' := fun u v => by
          have h1 : (m : ℚ) • toS3 (ψ_fun (u + v)).val = (m : ℚ) • toS3 (ψ_fun u + ψ_fun v).val := by
            rw [← hψ_fun (u + v), AddSubgroup.coe_add, map_add, map_add, smul_add, hψ_fun u,
              hψ_fun v, ← smul_add, ← map_add]
            rfl
          exact Subtype.ext (htoS3_inj (smul_right_injective _ (Nat.cast_ne_zero.mpr hm_pos.ne') h1))
        map_smul' := fun c u => by
          have h1 : (m : ℚ) • toS3 (ψ_fun (c • u)).val = (m : ℚ) • toS3 (c • ψ_fun u).val := by
            rw [← hψ_fun (c • u)]
            have hc1 : toS3 (c • u).val = c • toS3 u.val := map_zsmul toS3 c u.val
            have hc2 : toS3 (c • ψ_fun u).val = c • toS3 (ψ_fun u).val := map_zsmul toS3 c (ψ_fun u).val
            rw [hc1, hc2, map_zsmul, smul_comm (n : ℚ) c, hψ_fun u, smul_comm (m : ℚ) c]
          exact Subtype.ext (htoS3_inj (smul_right_injective _ (Nat.cast_ne_zero.mpr hm_pos.ne') h1)) }
      ⟨hψ_inj, hψ_surj⟩
  have hEq : (n : ℚ) ^ (3 * i) * ((scaledLambda O i Tm.val m).index : ℚ) =
      (m : ℚ) ^ (3 * i) * ((scaledLambda O i Tn.val n).index : ℚ) :=
    index_eq_of_intertwined_ortho O i m n bO3 bS3 toS3 htoS3_basis GS hGS_det_abs
      (scaledLambda O i Tm.val m) (scaledLambda O i Tn.val n) bLm bLn ψ hψ_fun
  dsimp only [relCovolume]
  have hm_pow : (m : ℚ) ^ (3 * i) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hm_pos.ne')
  have hn_pow : (n : ℚ) ^ (3 * i) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hn_pos.ne')
  rw [div_eq_div_iff hm_pow hn_pow]
  linarith

/-! ## Part 4: Hadamard's Inequality, Primitivity, and Theorem 1.3 Lower Bound -/

/-- Elementary product monotonicity on `ℝ` for nonnegative factors. -/
private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hps : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hpg : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hpg hps (le_trans hfa hga)

/-- Hadamard's inequality for any positive definite real symmetric matrix: `det M ≤ ∏ i, M i i`. -/
private lemma hadamard_det_le_prod_diag :
    ∀ {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ), M.PosDef →
      M.det ≤ ∏ i : Fin r, M i i
  | 0, M, _ => by simp [Matrix.det_isEmpty]
  | r + 1, M, hM => by
    have hm0_pos : 0 < M 0 0 := by
      have h := hM.dotProduct_mulVec_pos (x := Pi.single 0 1)
        (by intro h0; have := congr_fun h0 0; simp at this)
      simp only [star_trivial, dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_one,
        mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at h
      exact h
    have hm0_ne : M 0 0 ≠ 0 := hm0_pos.ne'
    have hM_symm : ∀ a b, M a b = M b a := fun a b => by
      have := congr_fun (congr_fun hM.isHermitian.eq b) a
      simpa [Matrix.conjTranspose_apply] using this
    let v : Fin r → ℝ := fun j => M 0 j.succ
    let S : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun a b => M a.succ b.succ - v a * v b / M 0 0
    let L : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
      Matrix.of fun a b =>
        Fin.cases (Fin.cases 1 (fun b' => -v b' / M 0 0) b)
          (fun a' => Fin.cases 0 (fun b' => if a' = b' then 1 else 0) b) a
    let Li : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
      Matrix.of fun a b =>
        Fin.cases (Fin.cases 1 (fun b' => v b' / M 0 0) b)
          (fun a' => Fin.cases 0 (fun b' => if a' = b' then 1 else 0) b) a
    have hL_mul : L * Li = 1 := by
      ext a b
      refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
      · simp [L, Li, Matrix.mul_apply, Fin.sum_univ_succ]
      · simp only [L, Li, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.of_apply, Fin.cases_zero,
          Fin.cases_succ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, Matrix.one_apply, (Fin.succ_ne_zero b').symm]
        ring
      · simp [L, Li, Matrix.mul_apply, Fin.sum_univ_succ]
      · simp [L, Li, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
    have hLi_mul : Li * L = 1 := by
      ext a b
      refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
      · simp [L, Li, Matrix.mul_apply, Fin.sum_univ_succ]
      · simp only [L, Li, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.of_apply, Fin.cases_zero,
          Fin.cases_succ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, Matrix.one_apply, (Fin.succ_ne_zero b').symm]
        ring
      · simp [L, Li, Matrix.mul_apply, Fin.sum_univ_succ]
      · simp [L, Li, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
    have hL_det : L.det = 1 := by
      have htri : L.BlockTriangular id := by
        intro a b hab
        refine Fin.cases ?_ (fun a' => ?_) a hab
        · intro h0; exact absurd h0 (Fin.not_lt_zero b)
        · intro hlt
          refine Fin.cases (by simp [L]) (fun b' hlt' => ?_) b hlt
          simp only [L, Matrix.of_apply, Fin.cases_succ]
          have hne : a' ≠ b' := by intro h; subst h; exact lt_irrefl _ hlt'
          simp [hne]
      rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_succ]
      simp [L]
    let Dblock : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
      Matrix.of fun a b =>
        Fin.cases (Fin.cases (M 0 0) (fun _ => 0) b) (fun a' => Fin.cases 0 (fun b' => S a' b') b) a
    have hSchur : Lᵀ * M * L = Dblock := by
      ext a b
      refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
      · simp [L, Dblock, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]
      · simp only [L, Dblock, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ,
          Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul, mul_zero, add_zero,
          one_mul, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Finset.sum_const_zero]
        change M 0 0 * (-v b' / M 0 0) + v b' = 0
        field_simp [hm0_ne]; ring
      · simp only [L, Dblock, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ,
          Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul, mul_zero, add_zero,
          mul_one, ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Finset.sum_const_zero]
        rw [hM_symm a'.succ 0]
        change -v a' / M 0 0 * M 0 0 + v a' = 0
        field_simp [hm0_ne]; ring
      · simp only [L, Dblock, S, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ,
          Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul, mul_zero,
          ite_mul, one_mul, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hM_symm a'.succ 0]
        change (-v a' / M 0 0 * M 0 0 + v a') * (-v b' / M 0 0) +
          (-v a' / M 0 0 * v b' + M a'.succ b'.succ) = M a'.succ b'.succ - v a' * v b' / M 0 0
        field_simp [hm0_ne]; ring
    have hS_pos : S.PosDef := by
      have hD_pos : Dblock.PosDef := by
        rw [← hSchur]
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          hM.conjTranspose_mul_mul_same
            (Matrix.mulVec_injective_iff_isUnit.mpr (Units.isUnit ⟨L, Li, hL_mul, hLi_mul⟩))
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      constructor
      · ext a b
        simp only [S, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
        rw [hM_symm b.succ a.succ]; ring
      · intro w hw
        let w' : Fin (r + 1) → ℝ := Fin.cons 0 w
        have hw'_ne : w' ≠ 0 := by
          intro h0; apply hw; ext j; simpa [w'] using congr_fun h0 j.succ
        have hpos := hD_pos.dotProduct_mulVec_pos hw'_ne
        have heq : star w' ⬝ᵥ Dblock *ᵥ w' = star w ⬝ᵥ S *ᵥ w := by
          simp [w', Dblock, dotProduct, Matrix.mulVec, Fin.sum_univ_succ]
        rwa [← heq]
    have hM_det : M.det = M 0 0 * S.det := by
      have h1 : Dblock.det = M.det := by
        rw [← hSchur, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL_det, one_mul, mul_one]
      rw [← h1, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      have htail : ∑ j : Fin r,
          (-1 : ℝ) ^ (j.succ : ℕ) * Dblock 0 j.succ *
            (Dblock.submatrix Fin.succ j.succ.succAbove).det = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [Dblock]
      rw [htail, add_zero]
      simp only [Fin.val_zero, pow_zero, one_mul]
      have hsub : Dblock.submatrix Fin.succ (0 : Fin (r + 1)).succAbove = S := by
        ext a b; simp [Dblock, Fin.succAbove_zero]
      rw [hsub]
      simp [Dblock]
    have hS_diag_pos : ∀ j : Fin r, 0 < S j j := fun j => by
      have h := hS_pos.dotProduct_mulVec_pos (x := Pi.single j 1)
        (by intro h0; have := congr_fun h0 j; simp at this)
      simp only [star_trivial, dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_one,
        mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at h
      exact h
    have hS_le : ∏ j : Fin r, S j j ≤ ∏ j : Fin r, M j.succ j.succ := by
      refine prod_le_prod_real Finset.univ (fun j => S j j) (fun j => M j.succ j.succ)
        (fun j _ => (hS_diag_pos j).le) fun j _ => ?_
      dsimp only [S, Matrix.of_apply]
      have hnn : 0 ≤ v j * v j / M 0 0 := div_nonneg (mul_self_nonneg _) hm0_pos.le
      linarith
    rw [hM_det, Fin.prod_univ_succ]
    calc M 0 0 * S.det
        ≤ M 0 0 * ∏ j : Fin r, S j j :=
          mul_le_mul_of_nonneg_left (hadamard_det_le_prod_diag S hS_pos) hm0_pos.le
      _ ≤ M 0 0 * ∏ j : Fin r, M j.succ j.succ :=
          mul_le_mul_of_nonneg_left hS_le hm0_pos.le

/-- Existence of a primitive element `z : O.E` modulo `shortLattice O i` when `i < O.r`. -/
private lemma exists_primitiveMod {g : ℕ} (O : RosatiEndOrder g)
    {i : ℕ} (hir : i < O.r) (hdim : Module.finrank ℚ (shortSubspace O i) = i) :
    ∃ z : O.E, IsPrimitiveMod O i z := by
  have : Module.Free ℤ O.E := Module.Free.of_basis O.basis
  have : Module.Finite ℤ O.E := Module.Finite.of_basis O.basis
  let Lsub : Submodule ℤ O.E := (shortLattice O i).toIntSubmodule
  have : NoZeroSMulDivisors ℤ (O.E ⧸ Lsub) := by
    rw [noZeroSMulDivisors_iff]
    intro c q hcq
    rcases Submodule.Quotient.mk_surjective Lsub q with ⟨x, rfl⟩
    by_cases hc : c = 0
    · exact Or.inl hc
    · right
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hcq
      rw [Submodule.Quotient.mk_eq_zero]
      change toQ O x ∈ shortSubspace O i
      have hcx : toQ O (c • x) ∈ shortSubspace O i := hcq
      have hsm : (c : ℚ) • toQ O x = toQ O (c • x) := by
        rw [map_zsmul]
        change (c : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] x) = (c : ℤ) • ((1 : ℚ) ⊗ₜ[ℤ] x)
        rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul']; simp
      have hcQ : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
      have hinv := (shortSubspace O i).smul_mem (c : ℚ)⁻¹ (hsm ▸ hcx)
      rwa [inv_smul_smul₀ hcQ] at hinv
  have : Module.Finite ℤ (O.E ⧸ Lsub) := Module.Finite.of_surjective Lsub.mkQ (Submodule.mkQ_surjective Lsub)
  have : Module.Free ℤ (O.E ⧸ Lsub) := Module.free_of_finite_type_torsion_free'
  rcases exists_shortLattice_basis O hdim with ⟨bO, _, _⟩
  have hpos_rank : 0 < Module.finrank ℤ (O.E ⧸ Lsub) := by
    have hadd := LinearMap.finrank_range_add_finrank_ker Lsub.mkQ
    have hrange : LinearMap.range Lsub.mkQ = ⊤ := LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective Lsub)
    have hker : LinearMap.ker Lsub.mkQ = Lsub := Submodule.ker_mkQ Lsub
    rw [hrange, finrank_top, hker, Module.finrank_eq_card_basis O.basis, Fintype.card_fin] at hadd
    have hLrank : Module.finrank ℤ Lsub = i := by
      have : Module.finrank ℤ (shortLattice O i) = i :=
        (Module.finrank_eq_card_basis bO).trans (Fintype.card_fin i)
      exact this
    omega
  let bQ := Module.finBasis ℤ (O.E ⧸ Lsub)
  let q0 : O.E ⧸ Lsub := bQ ⟨0, hpos_rank⟩
  rcases Submodule.Quotient.mk_surjective Lsub q0 with ⟨z, hz⟩
  refine ⟨z, fun p hp o ho e heq => ?_⟩
  have hq : q0 = (p : ℤ) • Submodule.Quotient.mk e := by
    rw [← hz, heq, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul]
    have ho0 : (Submodule.Quotient.mk o : O.E ⧸ Lsub) = 0 :=
      (Submodule.Quotient.mk_eq_zero Lsub).mpr ho
    rw [ho0, zero_add]
  have hrepr := congr_arg (fun u => bQ.repr u ⟨0, hpos_rank⟩) hq
  simp only [q0, Module.Basis.repr_self, Finsupp.single_eq_same, map_zsmul, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul] at hrepr
  have hdvd : (p : ℤ) ∣ 1 := ⟨bQ.repr (Submodule.Quotient.mk e) ⟨0, hpos_rank⟩, hrepr⟩
  exact hp.ne_one (Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hdvd))

/-- Modular helper: `rosatiGram O` is positive definite over `ℝ` and has determinant `discriminant O`. -/
private lemma rosatiGram_posDef_and_det {g : ℕ} (O : RosatiEndOrder g) :
    ((rosatiGram O).map (Int.castRingHom ℝ)).PosDef ∧
    ((rosatiGram O).det : ℝ) = (discriminant O : ℝ) := by
  have hsymm : ((rosatiGram O).map (Int.castRingHom ℝ)).IsHermitian := by
    ext a b
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.map_apply, Int.coe_castRingHom,
      rosatiGram, Matrix.of_apply, O.trInt_eq]
    have h1 : O.star (O.star (O.basis b) * O.basis a) = O.star (O.basis a) * O.basis b := by
      rw [O.star_mul, O.star_star]
    rw [← h1, O.ρ_star, Matrix.trace_transpose]
  have hpsd : ((rosatiGram O).map (Int.castRingHom ℝ)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hsymm, fun w => ?_⟩
    let M : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ := ∑ k, w k • O.ρ (O.basis k)
    have hq : star w ⬝ᵥ (rosatiGram O).map (Int.castRingHom ℝ) *ᵥ w = Matrix.trace (Mᵀ * M) := by
      dsimp only [M]
      rw [Matrix.transpose_sum, Matrix.sum_mul, Matrix.trace_sum]
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.transpose_smul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
        smul_eq_mul, Matrix.map_apply, Int.coe_castRingHom, rosatiGram, Matrix.of_apply]
      dsimp only
      rw [O.trInt_eq, map_mul, O.ρ_star]
      ring
    rw [hq, Matrix.trace]
    refine Finset.sum_nonneg fun a _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun b _ => mul_self_nonneg _
  have hdetQ_ne : ((rosatiGram O).map (Int.castRingHom ℚ)).det ≠ 0 := by
    intro hdet0
    have hnotinj : ¬ Function.Injective ((rosatiGram O).map (Int.castRingHom ℚ)).mulVec := by
      intro hinj
      exact ((Matrix.isUnit_iff_isUnit_det _).mp
        (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero hdet0
    have hker : ∃ c : Fin O.r → ℚ, c ≠ 0 ∧ ((rosatiGram O).map (Int.castRingHom ℚ)) *ᵥ c = 0 := by
      by_contra hall; push Not at hall; apply hnotinj
      intro x y hxy; by_contra hne
      exact hall (x - y) (sub_ne_zero.mpr hne) (by rw [Matrix.mulVec_sub, hxy, sub_self])
    rcases hker with ⟨c, hc_ne, hc_zero⟩
    rcases exists_common_den_mul c with ⟨D, w, hD, hw_cast⟩
    have hw_ne : w ≠ 0 := by
      intro h0; apply hc_ne; ext k
      have hk := hw_cast k; rw [congr_fun h0 k] at hk
      simp only [Pi.zero_apply, Int.cast_zero] at hk
      exact (mul_eq_zero.mp hk).resolve_left (Nat.cast_ne_zero.mpr hD.ne')
    have hGw : rosatiGram O *ᵥ w = 0 := by
      ext k
      have h1 : (((rosatiGram O).map (Int.castRingHom ℚ)) *ᵥ (fun l => (w l : ℚ))) k = 0 := by
        have hfun : (fun l => (w l : ℚ)) = (D : ℚ) • c := funext fun l => (hw_cast l).symm
        rw [hfun, Matrix.mulVec_smul, hc_zero, smul_zero, Pi.zero_apply]
      have h2 : (((rosatiGram O *ᵥ w) k : ℤ) : ℚ) = 0 := by
        simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
        simpa [Matrix.mulVec, dotProduct] using h1
      exact Int.cast_injective h2
    let x : O.E := ∑ k, w k • O.basis k
    have hx_ne : x ≠ 0 := by
      intro h0; apply hw_ne; ext k
      have h1 := congr_arg (fun z => O.basis.repr z k) h0
      rw [map_zero, Finsupp.zero_apply] at h1
      dsimp only [x] at h1
      rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single k] at h1
      · rw [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self,
          Finsupp.single_eq_same, smul_eq_mul, mul_one] at h1
        exact h1
      · intro c _ hck
        rw [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne (Ne.symm hck), smul_zero]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hnorm0 : (rosatiNormSq O x : ℝ) = 0 := by
      have h1 : (rosatiNormSq O x : ℝ) = ((w ⬝ᵥ rosatiGram O *ᵥ w : ℤ) : ℝ) := by
        have hρx : O.ρ x = ∑ k, (w k : ℝ) • O.ρ (O.basis k) := by
          dsimp only [x]; rw [map_sum]
          refine Finset.sum_congr rfl fun k _ => by
            rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
        rw [rosatiNormSq, O.trInt_eq, map_mul, O.ρ_star, hρx, Matrix.transpose_sum, Matrix.sum_mul,
          Matrix.trace_sum]
        simp only [dotProduct, Matrix.mulVec, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.transpose_smul, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
          smul_eq_mul, rosatiGram, Matrix.of_apply, O.trInt_eq, map_mul, O.ρ_star]
        ring
      rw [h1, hGw, dotProduct_zero, Int.cast_zero]
    rw [rosatiNormSq_eq_sum_sq'] at hnorm0
    apply hx_ne; apply O.ρ_injective; ext a b
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a' _ =>
      Finset.sum_nonneg fun b' _ => sq_nonneg (O.ρ x a' b')).mp hnorm0 a (Finset.mem_univ a)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b' _ =>
      sq_nonneg (O.ρ x a b')).mp h1 b (Finset.mem_univ b)
    simpa using sq_eq_zero_iff.mp h2
  have hdetR_ne : ((rosatiGram O).map (Int.castRingHom ℝ)).det ≠ 0 := by
    have hcast : (((rosatiGram O).map (Int.castRingHom ℚ)).det : ℝ) =
        ((rosatiGram O).map (Int.castRingHom ℝ)).det := by
      have h1 := RingHom.map_det (Rat.castHom ℝ) ((rosatiGram O).map (Int.castRingHom ℚ))
      simpa [RingHom.mapMatrix_apply, Matrix.map_map, Function.comp_def, Rat.cast_intCast] using h1
    rw [← hcast]; exact Rat.cast_ne_zero.mpr hdetQ_ne
  have hposDef : ((rosatiGram O).map (Int.castRingHom ℝ)).PosDef := by
    rw [hpsd.isHermitian.posDef_iff_eigenvalues_pos]
    intro k
    have hge := hpsd.eigenvalues_nonneg k
    have hne : hpsd.isHermitian.eigenvalues k ≠ 0 := by
      intro h0; apply hdetR_ne
      rw [hpsd.isHermitian.det_eq_prod_eigenvalues]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [h0])
    exact lt_of_le_of_ne hge hne.symm
  refine ⟨hposDef, ?_⟩
  let S : Matrix (Fin O.r) (Fin O.r) ℤ := LinearMap.toMatrix O.basis O.basis O.starLinearMap
  have hS_sq : S * S = 1 := by
    rw [← LinearMap.toMatrix_mul]
    have hcomp : O.starLinearMap.comp O.starLinearMap = LinearMap.id := by
      ext x; exact O.star_star x
    change LinearMap.toMatrix O.basis O.basis (O.starLinearMap.comp O.starLinearMap) = 1
    rw [hcomp, LinearMap.toMatrix_id]
  have hS_det_sq : S.det * S.det = 1 := by rw [← Matrix.det_mul, hS_sq, Matrix.det_one]
  have hGram : rosatiGram O = Sᵀ * traceGram O := by
    ext a b
    simp only [rosatiGram, traceGram, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    have hstar_a : O.star (O.basis a) = ∑ k, S k a • O.basis k := by
      have h1 := (O.basis.sum_repr (O.star (O.basis a))).symm
      refine h1.trans (Finset.sum_congr rfl fun k _ => ?_)
      simp [S, LinearMap.toMatrix_apply, RosatiEndOrder.starLinearMap]
    have htr_eq : ((O.trInt (O.star (O.basis a) * O.basis b) : ℤ) : ℝ) =
        ((∑ k, S k a * O.trInt (O.basis k * O.basis b) : ℤ) : ℝ) := by
      rw [hstar_a, Finset.sum_mul, O.trInt_eq, map_sum, Matrix.trace_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_mul_assoc, map_zsmul, Matrix.trace_smul, zsmul_eq_mul, Int.cast_mul, O.trInt_eq]
    exact Int.cast_injective htr_eq
  have hdet_eq : (rosatiGram O).det = S.det * (traceGram O).det := by
    rw [hGram, Matrix.det_mul, Matrix.det_transpose]
  have hpos : (0 : ℝ) < ((rosatiGram O).det : ℝ) := by
    have h := hposDef.det_pos
    have h1 : ((rosatiGram O).det : ℝ) = ((rosatiGram O).map (Int.castRingHom ℝ)).det := by
      simpa [RingHom.mapMatrix_apply] using RingHom.map_det (Int.castRingHom ℝ) (rosatiGram O)
    rwa [h1]
  have hposZ : 0 < (rosatiGram O).det := by exact_mod_cast hpos
  have hZ : (rosatiGram O).det = (discriminant O : ℤ) := by
    dsimp only [discriminant]
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hS_det_sq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rw [h1] at hdet_eq <;> omega
  exact_mod_cast hZ

/-- Theorem 1.3 (lower bound), hypothesis-parametrized on `Finite (PolClass O)`,
`lemma_4_2_cm_formula`, and `lemma_4_3_valuation_growth`. -/
theorem theorem_1_3_lower_proved {g : ℕ} (hg : 0 < g) (O : RosatiEndOrder g)
    (hfin : Finite (PolClass O))
    (h42 : ∀ (i : ℕ), 1 ≤ i → i < O.r → Module.finrank ℚ (shortSubspace O i) = i →
      ∀ (z : O.E) (m : ℕ), 0 < m → Odd m →
      ∀ (W : Matrix (Fin 3) (Fin 3) ℤ) (k : ℤ),
      (m = 1 → W = 1) → W.det = 1 → (1 < m → Nat.Coprime k.natAbs m) →
      relCovolume O i (matTm O W z k m) m =
        ((congSubgroupRm O i z m).index : ℚ) / ((m : ℚ) ^ i))
    (h43 : ∀ (i : ℕ), 1 ≤ i → i < O.r → Module.finrank ℚ (shortSubspace O i) = i →
      (1 : O.E) ∈ shortLattice O i →
      ∀ (z : O.E), IsPrimitiveMod O i z →
      let c : ℕ → ℚ := fun m => ((congSubgroupRm O i z m).index : ℚ) / ((m : ℚ) ^ i)
      ∀ m n : ℕ, 0 < m → 0 < n → Odd m → Odd n → c m = c n → m = n) :
    discriminant O ≤
      (2 * g) ^ O.r * (4 * (productGenusCount O) ^ 2 - 1) ^ (O.r * (O.r - 1)) := by
  set U := productGenusCount O
  have hU_ge1 : 1 ≤ U := by
    have hprod_genus : InProductGenus O (productPolarization O) := by
      constructor
      · refine ⟨1, ?_⟩
        simp only [productPolarization, Units.val_one, map_one, mul_one]
        ext a b
        simp only [matStarQ, Matrix.of_apply, Matrix.one_apply]
        by_cases h : a = b
        · subst h; simp only [↓reduceIte]
          have h1 : (1 : RatAlg O) = toQ O 1 := (map_one (toQ O)).symm
          rw [h1, starQ_toQ, O.star_one]
        · simp [h, Ne.symm h]
      · intro p _
        refine ⟨1, ?_⟩
        simp only [productPolarization, Units.val_one, map_one, mul_one]
        ext a b
        simp only [matStarPadic, Matrix.of_apply, Matrix.one_apply]
        by_cases h : a = b
        · subst h; simp only [↓reduceIte]
          have h1 : (1 : PadicOrder O p) = toPadic O p 1 := (map_one (toPadic O p)).symm
          rw [h1, starPadic_toPadic, O.star_one]
        · simp [h, Ne.symm h]
    have : Finite { c : PolClass O // InProductGenusClass O c } := Subtype.finite
    have : Nonempty { c : PolClass O // InProductGenusClass O c } :=
      ⟨⟨⟦productPolarization O⟧, hprod_genus⟩⟩
    exact Nat.card_pos
  -- Step 1: Gap bound `bVal O (i + 1) ≤ (4 * U^2 - 1) * bVal O i`.
  have hgap_bound : ∀ i : ℕ, 1 ≤ i → i < O.r →
      bVal O (i + 1) ≤ (4 * (U : ℝ) ^ 2 - 1) * bVal O i := by
    intro i hi1 hir
    by_contra hnot
    push Not at hnot
    have hbi_ge : Real.sqrt (2 * g : ℝ) ≤ bVal O i := le_max_left _ _
    have hsqrt_pos : 0 < Real.sqrt (2 * g : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have h4U_ge3 : (3 : ℝ) ≤ 4 * (U : ℝ) ^ 2 - 1 := by
      have : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU_ge1
      nlinarith
    have hb_succ_eq : bVal O (i + 1) = succMin O (i + 1) := by
      unfold bVal
      exact max_eq_right (by
        by_contra hlt; push Not at hlt
        have : bVal O (i + 1) = Real.sqrt (2 * g : ℝ) := max_eq_left hlt.le
        nlinarith)
    have hbi_lt_succ : bVal O i < succMin O (i + 1) := by rw [← hb_succ_eq]; nlinarith
    have hdim : Module.finrank ℚ (shortSubspace O i) = i :=
      finrank_shortSubspace_eq O hir hbi_lt_succ
    have h1_mem : (1 : O.E) ∈ shortLattice O i :=
      Submodule.subset_span ⟨1, by rw [rosatiNorm_one]; exact hbi_ge, rfl⟩
    rcases exists_primitiveMod O hir hdim with ⟨z, hz⟩
    have hdata : ∀ j : Fin (U + 1),
        let m := 2 * j.1 + 1
        ∃ (W : Matrix (Fin 3) (Fin 3) ℤ) (k : ℤ)
          (Tm : (Matrix (Fin 3) (Fin 3) (RatAlg O))ˣ) (H : PrincipalPolarization O),
          (m = 1 → W = 1) ∧ W.det = 1 ∧ (1 < m → Nat.Coprime k.natAbs m) ∧
          Tm.val = matTm O W z k m ∧
          (∃ A : Matrix (Fin 3) (Fin 3) O.E, (m : ℚ) • Tm.val = matToQ O A) ∧
          (∃ Ainv : Matrix (Fin 3) (Fin 3) O.E, (m : ℚ) • Tm⁻¹.val = matToQ O Ainv) ∧
          matToQ O H.mat = matStarQ O Tm.val * Tm.val ∧
          InProductGenus O H := by
      intro j
      let m := 2 * j.1 + 1
      have hm_pos : 0 < m := by omega
      have hm_odd : Odd m := ⟨j.1, rfl⟩
      by_cases hm1 : m = 1
      · rcases prop_3_2_construct_Hm_proved O z m hm_pos hm_odd 1 1 1 0
          (fun _ => rfl) Matrix.det_one (fun h => by omega) (fun h => by omega)
          (fun h => by omega) (fun h => by omega) with
          ⟨Tm, H, hTm, hA, hAinv, hfac, _, hgen⟩
        exact ⟨1, 0, Tm, H, fun _ => rfl, Matrix.det_one, fun h => by omega, hTm, hA, hAinv, hfac, hgen⟩
      · have hm_gt1 : 1 < m := by omega
        rcases lemma_3_1_scalar_W_proved m hm_gt1 hm_odd with ⟨W, B, u, hWdet, hB, hu, hWJ⟩
        have hcop2B : IsCoprime (2 * B) ((m ^ 3 : ℕ) : ℤ) := by
          have hcop2 : IsCoprime (2 : ℤ) (m : ℤ) := (Nat.coprime_two_left.mpr hm_odd).isCoprime
          have hcopB' : IsCoprime B (m : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hB)
          have h3 : IsCoprime (2 * B) ((m : ℤ) ^ 3) := (hcop2.mul_left hcopB').pow_right
          simpa using h3
        rcases hcop2B with ⟨x0, y0, hxy⟩
        let k : ℤ := -u * x0
        have hk_dvd : ((m ^ 3 : ℕ) : ℤ) ∣ (2 * B * k + u) := by
          refine ⟨u * y0, ?_⟩
          dsimp only [k]; linear_combination -u * hxy
        have hk_cop : Nat.Coprime k.natAbs m := by
          have hcopu' : IsCoprime u (m : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hu)
          rcases hcopu' with ⟨ru, su, hru⟩
          rcases hk_dvd with ⟨qk, hqk⟩
          have hcopk : IsCoprime k (m : ℤ) := by
            refine ⟨-2 * B * ru, su + ru * (m : ℤ) ^ 2 * qk, ?_⟩
            push_cast at hqk
            linear_combination hru - ru * hqk
          exact Int.isCoprime_iff_nat_coprime.mp (by simpa using hcopk)
        rcases prop_3_2_construct_Hm_proved O z m hm_pos hm_odd W B u k
          (fun h => absurd h hm1) hWdet (fun _ => hB) (fun _ => hu) (fun _ => hWJ)
          (fun _ => hk_dvd) with ⟨Tm, H, hTm, hA, hAinv, hfac, _, hgen⟩
        exact ⟨W, k, Tm, H, fun h => absurd h hm1, hWdet, fun _ => hk_cop, hTm, hA, hAinv, hfac, hgen⟩
    choose W_of k_of Tm_of H_of hW1 hWdet hk_cop hTm_eq hA hAinv hfac hgen using hdata
    have : Fintype { c : PolClass O // InProductGenusClass O c } :=
      Fintype.ofFinite { c : PolClass O // InProductGenusClass O c }
    let φ : Fin (U + 1) → { c : PolClass O // InProductGenusClass O c } :=
      fun j => ⟨⟦H_of j⟧, hgen j⟩
    have hlt_card : Fintype.card { c : PolClass O // InProductGenusClass O c } <
        Fintype.card (Fin (U + 1)) := by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
      exact Nat.lt_succ_self U
    rcases Fintype.exists_ne_map_eq_of_card_lt φ hlt_card with ⟨j₁, j₂, hjne, hφeq⟩
    have hequiv : PolEquiv O (H_of j₁) (H_of j₂) :=
      Quotient.exact (congr_arg Subtype.val hφeq)
    let m₁ := 2 * j₁.1 + 1
    let m₂ := 2 * j₂.1 + 1
    have hm12_ne : m₁ ≠ m₂ := by intro h; apply hjne; exact Fin.ext (by omega)
    have hcov := lemma_4_1_gap_traps_proved hg O i hi1 hir hnot m₁ m₂
      (by omega) (by omega) ⟨j₁.1, rfl⟩ ⟨j₂.1, rfl⟩ (by omega) (by omega) hm12_ne
      (Tm_of j₁) (Tm_of j₂) (H_of j₁) (H_of j₂) (hfac j₁) (hfac j₂)
      (hA j₁) (hAinv j₁) (hA j₂) (hAinv j₂) hequiv
    rw [hTm_eq j₁, hTm_eq j₂,
      h42 i hi1 hir hdim z m₁ (by omega) ⟨j₁.1, rfl⟩ (W_of j₁) (k_of j₁) (hW1 j₁) (hWdet j₁) (hk_cop j₁),
      h42 i hi1 hir hdim z m₂ (by omega) ⟨j₂.1, rfl⟩ (W_of j₂) (k_of j₂) (hW1 j₂) (hWdet j₂) (hk_cop j₂)]
      at hcov
    exact hm12_ne (h43 i hi1 hir hdim h1_mem z hz m₁ m₂ (by omega) (by omega) ⟨j₁.1, rfl⟩ ⟨j₂.1, rfl⟩ hcov)
  -- Step 2: Induct from `bVal O 1 = √(2g)`.
  have hb_bound : ∀ k : ℕ, k < O.r →
      bVal O (k + 1) ≤ Real.sqrt (2 * g : ℝ) * (4 * (U : ℝ) ^ 2 - 1) ^ k := by
    intro k
    induction k with
    | zero => intro _; rw [zero_add, pow_zero, mul_one, bVal_one hg O]
    | succ k ih =>
      intro hk
      have hstep := hgap_bound (k + 1) (by omega) hk
      have hih := ih (by omega)
      have hpos : (0 : ℝ) ≤ 4 * (U : ℝ) ^ 2 - 1 := by
        have : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU_ge1
        nlinarith
      calc bVal O (k + 1 + 1)
          ≤ (4 * (U : ℝ) ^ 2 - 1) * bVal O (k + 1) := hstep
        _ ≤ (4 * (U : ℝ) ^ 2 - 1) * (Real.sqrt (2 * g : ℝ) * (4 * (U : ℝ) ^ 2 - 1) ^ k) :=
              mul_le_mul_of_nonneg_left hih hpos
        _ = Real.sqrt (2 * g : ℝ) * (4 * (U : ℝ) ^ 2 - 1) ^ (k + 1) := by rw [pow_succ]; ring
  -- Step 3: Build `O.r` `ℚ`-linearly independent vectors `v` with `‖v k‖ ≤ bVal O (k + 1)`.
  have hex_vecs : ∀ m : ℕ, m ≤ O.r →
      ∃ v : Fin m → O.E,
        LinearIndependent ℚ (fun j => toQ O (v j)) ∧
        ∀ j : Fin m, rosatiNorm O (v j) ≤ bVal O (j.1 + 1) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨Fin.elim0, linearIndependent_empty_type, fun j => Fin.elim0 j⟩
    | succ m ih =>
      intro hm
      rcases ih (by omega) with ⟨v, hv_li, hv_norm⟩
      rcases succMin_achieved O hm with ⟨w, hw_li, hw_norm⟩
      have hex_out : ∃ j : Fin (m + 1),
          toQ O (w j) ∉ Submodule.span ℚ (Set.range (fun l => toQ O (v l))) := by
        by_contra hall; push Not at hall
        have hsub : Submodule.span ℚ (Set.range (fun j => toQ O (w j))) ≤
            Submodule.span ℚ (Set.range (fun l => toQ O (v l))) := by
          rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact hall j
        have : FiniteDimensional ℚ (RatAlg O) := finiteDimensional_ratAlg O
        have h1 : Module.finrank ℚ (Submodule.span ℚ (Set.range (fun j => toQ O (w j)))) = m + 1 := by
          rw [finrank_span_eq_card hw_li, Fintype.card_fin]
        have h2 : Module.finrank ℚ (Submodule.span ℚ (Set.range (fun l => toQ O (v l)))) = m := by
          rw [finrank_span_eq_card hv_li, Fintype.card_fin]
        have hle := Submodule.finrank_mono hsub
        omega
      rcases hex_out with ⟨j0, hj0⟩
      let v' : Fin (m + 1) → O.E := Fin.snoc v (w j0)
      have hv'_li : LinearIndependent ℚ (fun l => toQ O (v' l)) := by
        have hfun : (fun l => toQ O (v' l)) = Fin.snoc (fun l => toQ O (v l)) (toQ O (w j0)) := by
          ext l; refine Fin.lastCases ?_ (fun l' => ?_) l <;> simp [v']
        rw [hfun]
        exact linearIndependent_finSnoc.mpr ⟨hv_li, hj0⟩
      refine ⟨v', hv'_li, fun l => ?_⟩
      refine Fin.lastCases ?_ (fun l' => ?_) l
      · simp only [v', Fin.snoc_last, Fin.val_last]
        exact le_trans (hw_norm j0) (le_max_right _ _)
      · simp only [v', Fin.snoc_castSucc, Fin.val_castSucc]
        exact hv_norm l'
  rcases hex_vecs O.r le_rfl with ⟨v, hv_li, hv_norm⟩
  -- Step 4: Hadamard's inequality on the Rosati Gram matrix of `v`!
  let P : Matrix (Fin O.r) (Fin O.r) ℤ := Matrix.of fun a b => O.basis.repr (v b) a
  have hP_det_ne : P.det ≠ 0 := by
    intro hdet0
    have hdetQ : (P.map (Int.castRingHom ℚ)).det = 0 := by
      have h1 := RingHom.map_det (Int.castRingHom ℚ) P
      simpa [RingHom.mapMatrix_apply, hdet0] using h1.symm
    have hnotinj : ¬ Function.Injective (P.map (Int.castRingHom ℚ)).mulVec := by
      intro hinj
      exact ((Matrix.isUnit_iff_isUnit_det _).mp
        (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero hdetQ
    have hker : ∃ c : Fin O.r → ℚ, c ≠ 0 ∧ (P.map (Int.castRingHom ℚ)) *ᵥ c = 0 := by
      by_contra hall; push Not at hall; apply hnotinj
      intro x y hxy; by_contra hne
      exact hall (x - y) (sub_ne_zero.mpr hne) (by rw [Matrix.mulVec_sub, hxy, sub_self])
    rcases hker with ⟨c, hc_ne, hc_zero⟩
    have hcomb : ∑ b : Fin O.r, c b • toQ O (v b) = 0 := by
      apply (ratCoordEquiv O).injective
      funext a
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        ratCoordEquiv_toQ, map_zero, Pi.zero_apply]
      have ha := congr_fun hc_zero a
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom, P,
        Matrix.of_apply, Pi.zero_apply] at ha
      rw [← ha]
      refine Finset.sum_congr rfl fun b _ => mul_comm _ _
    exact hc_ne (funext (Fintype.linearIndependent_iff.mp hv_li c hcomb))
  let Gv : Matrix (Fin O.r) (Fin O.r) ℝ :=
    Matrix.of fun a b => Matrix.trace ((O.ρ (v a))ᵀ * O.ρ (v b))
  have hGv_eq : Gv = (P.map (Int.castRingHom ℝ))ᵀ *
      (rosatiGram O).map (Int.castRingHom ℝ) * P.map (Int.castRingHom ℝ) := by
    ext a b
    have hva : O.ρ (v a) = ∑ k : Fin O.r, (P k a : ℝ) • O.ρ (O.basis k) := by
      have h1 : v a = ∑ k : Fin O.r, P k a • O.basis k := (O.basis.sum_repr (v a)).symm
      rw [h1, map_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [map_zsmul, Int.cast_smul_eq_zsmul]
    have hvb : O.ρ (v b) = ∑ l : Fin O.r, (P l b : ℝ) • O.ρ (O.basis l) := by
      have h1 : v b = ∑ l : Fin O.r, P l b • O.basis l := (O.basis.sum_repr (v b)).symm
      rw [h1, map_sum]
      refine Finset.sum_congr rfl fun l _ => by rw [map_zsmul, Int.cast_smul_eq_zsmul]
    dsimp only [Gv, Matrix.of_apply]
    rw [hva, hvb, Matrix.transpose_sum, Matrix.sum_mul, Matrix.trace_sum]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.transpose_smul, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, Int.coe_castRingHom,
      rosatiGram, Matrix.of_apply]
    dsimp only
    rw [O.trInt_eq, map_mul, O.ρ_star]
    ring
  rcases rosatiGram_posDef_and_det O with ⟨hrosGram_pos, hros_det_eq⟩
  have hGv_pos : Gv.PosDef := by
    rw [hGv_eq]
    have hP_unit : IsUnit (P.map (Int.castRingHom ℝ)) := by
      rw [Matrix.isUnit_iff_isUnit_det]
      have hdet : (P.map (Int.castRingHom ℝ)).det ≠ 0 := by
        have h1 := RingHom.map_det (Int.castRingHom ℝ) P
        rw [← show (Int.castRingHom ℝ).mapMatrix P = P.map (Int.castRingHom ℝ) from rfl, ← h1]
        exact Int.cast_ne_zero.mpr hP_det_ne
      exact isUnit_iff_ne_zero.mpr hdet
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hrosGram_pos.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr hP_unit)
  have hGv_det_ge : (discriminant O : ℝ) ≤ Gv.det := by
    have hPdet : (P.map (Int.castRingHom ℝ)).det = (P.det : ℝ) := by
      simpa [RingHom.mapMatrix_apply] using (RingHom.map_det (Int.castRingHom ℝ) P).symm
    have hRdet : ((rosatiGram O).map (Int.castRingHom ℝ)).det = (discriminant O : ℝ) := by
      rw [← hros_det_eq]
      simpa [RingHom.mapMatrix_apply] using (RingHom.map_det (Int.castRingHom ℝ) (rosatiGram O)).symm
    rw [hGv_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hPdet, hRdet]
    have hP_ge1 : (1 : ℝ) ≤ (P.det : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ P.det ^ 2 := by have := sq_pos_of_ne_zero hP_det_ne; omega
      exact_mod_cast this
    have hmul : (P.det : ℝ) * (discriminant O : ℝ) * (P.det : ℝ) =
        (P.det : ℝ) ^ 2 * (discriminant O : ℝ) := by ring
    rw [hmul]
    nlinarith [Nat.cast_nonneg (α := ℝ) (discriminant O)]
  have hGv_diag : ∀ k : Fin O.r, Gv k k ≤ (2 * g : ℝ) * ((4 * (U : ℝ) ^ 2 - 1) ^ k.1) ^ 2 := by
    intro k
    have hkk : Gv k k = (rosatiNorm O (v k)) ^ 2 := by
      rw [rosatiNorm_sq, rosatiNormSq, O.trInt_eq, map_mul, O.ρ_star]; rfl
    rw [hkk]
    have h1 : rosatiNorm O (v k) ≤ Real.sqrt (2 * g : ℝ) * (4 * (U : ℝ) ^ 2 - 1) ^ k.1 :=
      le_trans (hv_norm k) (hb_bound k.1 k.2)
    have h2 : (rosatiNorm O (v k)) ^ 2 ≤ (Real.sqrt (2 * g : ℝ) * (4 * (U : ℝ) ^ 2 - 1) ^ k.1) ^ 2 := by
      rw [sq, sq]
      exact mul_self_le_mul_self (Real.sqrt_nonneg _) h1
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (g : ℝ))] at h2
    exact h2
  have hHad := hadamard_det_le_prod_diag Gv hGv_pos
  have hprod_bound : ∏ k : Fin O.r, Gv k k ≤
      (2 * g : ℝ) ^ O.r * (4 * (U : ℝ) ^ 2 - 1) ^ (O.r * (O.r - 1)) := by
    have hdiag_nn : ∀ k : Fin O.r, 0 ≤ Gv k k := fun k => by
      have hkk : Gv k k = (rosatiNorm O (v k)) ^ 2 := by
        rw [rosatiNorm_sq, rosatiNormSq, O.trInt_eq, map_mul, O.ρ_star]; rfl
      rw [hkk]; exact sq_nonneg _
    calc ∏ k : Fin O.r, Gv k k
        ≤ ∏ k : Fin O.r, ((2 * g : ℝ) * ((4 * (U : ℝ) ^ 2 - 1) ^ k.1) ^ 2) :=
            prod_le_prod_real Finset.univ (fun k => Gv k k)
              (fun k => (2 * g : ℝ) * ((4 * (U : ℝ) ^ 2 - 1) ^ k.1) ^ 2)
              (fun k _ => hdiag_nn k) (fun k _ => hGv_diag k)
      _ = (∏ _k : Fin O.r, (2 * g : ℝ)) * ∏ k : Fin O.r, (4 * (U : ℝ) ^ 2 - 1) ^ (2 * k.1) := by
            rw [Finset.prod_mul_distrib]
            congr 1
            refine Finset.prod_congr rfl fun k _ => by rw [← pow_mul, mul_comm k.1 2]
      _ = (2 * g : ℝ) ^ O.r * (4 * (U : ℝ) ^ 2 - 1) ^ (∑ k : Fin O.r, 2 * k.1) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
      _ = (2 * g : ℝ) ^ O.r * (4 * (U : ℝ) ^ 2 - 1) ^ (O.r * (O.r - 1)) := by
            congr 2
            rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (f := fun k : ℕ => k) O.r, mul_comm,
              Finset.sum_range_id_mul_two]
  have hleR : (discriminant O : ℝ) ≤
      (2 * g : ℝ) ^ O.r * (4 * (U : ℝ) ^ 2 - 1) ^ (O.r * (O.r - 1)) :=
    le_trans hGv_det_ge (le_trans hHad hprod_bound)
  have hsubN : ((4 * U ^ 2 - 1 : ℕ) : ℝ) = 4 * (U : ℝ) ^ 2 - 1 := by
    have h4U : 1 ≤ 4 * U ^ 2 := by nlinarith
    rw [Nat.cast_sub h4U]; push_cast; rfl
  have hleR' : (discriminant O : ℝ) ≤
      (((2 * g) ^ O.r * (4 * U ^ 2 - 1) ^ (O.r * (O.r - 1)) : ℕ) : ℝ) := by
    push_cast; rw [hsubN]; exact hleR
  exact_mod_cast hleR'

end ColemanCube
