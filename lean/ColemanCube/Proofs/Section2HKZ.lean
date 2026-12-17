/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace.Real

@[expose] public section

/-!
# Section 2 — Euclidean HKZ Lattice Basis Reduction (Lemma 2.2 core)

Proves the pure Euclidean HKZ reduction theorem for any positive-definite real symmetric matrix
`G : Matrix (Fin n) (Fin n) ℝ` via unimodular completion of shortest primitive lattice vectors,
Schur-complement projection, and descending size reduction.
-/

open scoped Matrix

namespace ColemanCube

/-- Real quadratic form `vᵀ G v` evaluated on an integer vector `v : Fin n → ℤ`. -/
def intQuadForm {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℤ) : ℝ :=
  dotProduct (fun i => (v i : ℝ)) (G.mulVec (fun i => (v i : ℝ)))

/-- Real quadratic form `xᵀ G x` evaluated on a real vector `x : Fin n → ℝ`. -/
def realQuadForm {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  dotProduct x (G.mulVec x)

lemma realQuadForm_smul {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (x : Fin n → ℝ) :
    realQuadForm G (c • x) = c ^ 2 * realQuadForm G x := by
  simp only [realQuadForm, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- Helper: `(A *ᵥ e_k) ⬝ᵥ (M *ᵥ (A *ᵥ e_k)) = (Aᵀ * M * A) k k`. -/
private lemma quadForm_mulVec_single {n : ℕ} (M A : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    dotProduct (A.mulVec (Pi.single k 1)) (M.mulVec (A.mulVec (Pi.single k 1))) =
      (Aᵀ * M * A) k k := by
  have h1 : dotProduct (A.mulVec (Pi.single k 1)) (M.mulVec (A.mulVec (Pi.single k 1))) =
      dotProduct (Pi.single k (1 : ℝ)) ((Aᵀ * M * A).mulVec (Pi.single k 1)) := by
    calc
      dotProduct (A.mulVec (Pi.single k 1)) (M.mulVec (A.mulVec (Pi.single k 1)))
        = dotProduct ((Pi.single k (1 : ℝ)) ᵥ* Aᵀ) (M.mulVec (A.mulVec (Pi.single k 1))) := by
            rw [Matrix.vecMul_transpose]
      _ = dotProduct (Pi.single k (1 : ℝ)) (Aᵀ.mulVec (M.mulVec (A.mulVec (Pi.single k 1)))) := by
            rw [← Matrix.dotProduct_mulVec]
      _ = dotProduct (Pi.single k (1 : ℝ)) ((Aᵀ * M * A).mulVec (Pi.single k 1)) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [h1, Matrix.mulVec_single, single_dotProduct]
  simp [Matrix.col_apply]

/-- Helper: `∏_{i ∈ s} f i ≤ ∏_{i ∈ s} g i` for nonnegative real-valued functions. -/
private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hps : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hgs : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hgs hps (le_trans hfa hga)

/-- Helper: if `1 ≤ f j` for all `j ∈ s`, then `f i ≤ ∏_{j ∈ s} f j` for `i ∈ s`. -/
private lemma single_le_prod_of_one_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ j ∈ s, 1 ≤ f j) {i : ι} (hi : i ∈ s) :
    f i ≤ ∏ j ∈ s, f j := by
  classical
  rw [← Finset.mul_prod_erase s f hi]
  have h1 : 1 ≤ ∏ j ∈ s.erase i, f j := by
    have hprod_one : ∀ t : Finset ι, (∀ j ∈ t, 1 ≤ f j) → 1 ≤ ∏ j ∈ t, f j := by
      intro t ht
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t' ha iht =>
        rw [Finset.prod_insert ha]
        have hfa : 1 ≤ f a := ht a (Finset.mem_insert_self a t')
        have hpt : 1 ≤ ∏ j ∈ t', f j := iht fun j hj => ht j (Finset.mem_insert_of_mem hj)
        nlinarith
    exact hprod_one (s.erase i) fun j hj => hf j (Finset.mem_of_mem_erase hj)
  have hfi : 0 ≤ f i := le_trans zero_le_one (hf i hi)
  calc
    f i = f i * 1 := (mul_one _).symm
    _ ≤ f i * ∏ j ∈ s.erase i, f j := mul_le_mul_of_nonneg_left h1 hfi

/-- Coercivity of a positive-definite real matrix: `∃ c > 0, ∀ x, c * ‖x‖₂² ≤ xᵀ G x`. -/
lemma posDef_exists_coercive {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin n → ℝ, c * (∑ i : Fin n, (x i) ^ 2) ≤ realQuadForm G x := by
  cases n with
  | zero =>
    refine ⟨1, one_pos, fun x => ?_⟩
    simp [realQuadForm]
  | succ m =>
    let S : Set (Fin (m + 1) → ℝ) := { x | ∑ i : Fin (m + 1), (x i) ^ 2 = 1 }
    have hS_closed : IsClosed S := by
      have hcont : Continuous (fun x : Fin (m + 1) → ℝ => ∑ i : Fin (m + 1), (x i) ^ 2) :=
        continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
      exact isClosed_eq hcont continuous_const
    have hS_bdd : Bornology.IsBounded S := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun x hx => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have hle : (x i) ^ 2 ≤ ∑ j : Fin (m + 1), (x j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      rw [hx] at hle
      have habs : |x i| ≤ 1 := by nlinarith [sq_abs (x i), abs_nonneg (x i)]
      simpa [Real.norm_eq_abs] using habs
    have hS_compact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
    have hS_nonempty : S.Nonempty := by
      refine ⟨Pi.single 0 1, ?_⟩
      change ∑ i : Fin (m + 1), (Pi.single (M := fun _ => ℝ) (0 : Fin (m + 1)) 1 i) ^ 2 = 1
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro h; exact (h (Finset.mem_univ 0)).elim
    have hcontQ : Continuous (realQuadForm G) := by
      unfold realQuadForm dotProduct Matrix.mulVec
      refine continuous_finsetSum _ fun i _ => (continuous_apply i).mul ?_
      exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
    rcases hS_compact.exists_isMinOn hS_nonempty hcontQ.continuousOn with ⟨x₀, hx₀S, hx₀min⟩
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      have h1 : ∑ i : Fin (m + 1), (x₀ i) ^ 2 = 1 := hx₀S
      simp [h0] at h1
    have hc_pos : 0 < realQuadForm G x₀ := by
      have h := hG.dotProduct_mulVec_pos hx₀_ne
      simpa [realQuadForm, star_trivial] using h
    refine ⟨realQuadForm G x₀, hc_pos, fun x => ?_⟩
    by_cases hx : x = 0
    · subst hx; simp [realQuadForm]
    · have hnorm_pos : 0 < ∑ i : Fin (m + 1), (x i) ^ 2 := by
        have hex : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
        rcases hex with ⟨i, hi⟩
        exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
          (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))
      let r : ℝ := Real.sqrt (∑ i : Fin (m + 1), (x i) ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hnorm_pos
      have hr_sq : r ^ 2 = ∑ i : Fin (m + 1), (x i) ^ 2 := Real.sq_sqrt (le_of_lt hnorm_pos)
      let y : Fin (m + 1) → ℝ := r⁻¹ • x
      have hyS : y ∈ S := by
        change ∑ i : Fin (m + 1), (r⁻¹ * x i) ^ 2 = 1
        have h1 : ∑ i : Fin (m + 1), (r⁻¹ * x i) ^ 2 = (r⁻¹) ^ 2 * ∑ i, (x i) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [h1, ← hr_sq]
        field_simp [ne_of_gt hr_pos]
      have hmin : realQuadForm G x₀ ≤ realQuadForm G y := hx₀min hyS
      have hscale : realQuadForm G x = r ^ 2 * realQuadForm G y := by
        have hx_eq : x = r • y := by
          simp [y, smul_smul, mul_inv_cancel₀ (ne_of_gt hr_pos)]
        conv_lhs => rw [hx_eq]
        exact realQuadForm_smul G r y
      rw [hscale, ← hr_sq]
      exact mul_le_mul_of_nonneg_left hmin (sq_nonneg r) |> fun h => by linarith

/-- Every positive-definite real matrix on `ℝ^{m+1}` achieves a minimum nonzero value on `ℤ^{m+1}`. -/
lemma exists_shortest_nonzero_int_vec {m : ℕ}
    (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hG : G.PosDef) :
    ∃ v₀ : Fin (m + 1) → ℤ, v₀ ≠ 0 ∧
      ∀ v : Fin (m + 1) → ℤ, v ≠ 0 → intQuadForm G v₀ ≤ intQuadForm G v := by
  rcases posDef_exists_coercive G hG with ⟨c, hc_pos, hcoerc⟩
  let e₀ : Fin (m + 1) → ℤ := Pi.single 0 1
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have := congr_fun h 0
    simp [e₀] at this
  let M : ℝ := intQuadForm G e₀
  let B : ℤ := Int.ceil (M / c) + 1
  have hB_nonneg : 0 ≤ B := by
    have hM_nonneg : 0 ≤ M := by
      have := hcoerc (fun i => (e₀ i : ℝ))
      have hsum : 0 ≤ ∑ i : Fin (m + 1), ((e₀ i : ℝ)) ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      exact le_trans (mul_nonneg (le_of_lt hc_pos) hsum) this
    have hdiv : 0 ≤ M / c := div_nonneg hM_nonneg (le_of_lt hc_pos)
    have hceil : (0 : ℤ) ≤ Int.ceil (M / c) := Int.ceil_nonneg hdiv
    omega
  let box : Finset (Fin (m + 1) → ℤ) :=
    (Fintype.piFinset fun _ : Fin (m + 1) => Finset.Icc (-B) B).filter (· ≠ 0)
  have hmem_of_le : ∀ v : Fin (m + 1) → ℤ, v ≠ 0 → intQuadForm G v ≤ M → v ∈ box := by
    intro v hv_ne hv_le
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i => Finset.mem_Icc.mpr ?_, hv_ne⟩
    have h1 : c * ((v i : ℝ) ^ 2) ≤ M := by
      have hle : ((v i : ℝ) ^ 2) ≤ ∑ j : Fin (m + 1), ((v j : ℝ) ^ 2) :=
        Finset.single_le_sum (f := fun j : Fin (m + 1) => (v j : ℝ) ^ 2)
          (fun j _ => sq_nonneg (v j : ℝ)) (Finset.mem_univ i)
      exact le_trans (mul_le_mul_of_nonneg_left hle (le_of_lt hc_pos))
        (le_trans (hcoerc (fun j => (v j : ℝ))) hv_le)
    have hsq : (v i : ℝ) ^ 2 ≤ M / c := (le_div_iff₀' hc_pos).mpr h1
    have hlt_B : |(v i : ℝ)| ≤ (B : ℝ) := by
      have hceil : M / c ≤ (Int.ceil (M / c) : ℝ) := Int.le_ceil (M / c)
      have hB_real : (B : ℝ) = (Int.ceil (M / c) : ℝ) + 1 := by simp [B]
      have habs_sq : |(v i : ℝ)| ^ 2 ≤ (B : ℝ) - 1 := by
        rw [sq_abs]; linarith
      have hB_ge : (0 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_nonneg
      nlinarith [abs_nonneg (v i : ℝ)]
    have habs_int : |v i| ≤ B := by
      exact_mod_cast hlt_B
    exact abs_le.mp habs_int
  have hbox_ne : box.Nonempty := ⟨e₀, hmem_of_le e₀ he₀_ne le_rfl⟩
  rcases Finset.exists_min_image box (intQuadForm G) hbox_ne with ⟨v₀, hv₀_mem, hv₀_min⟩
  have hv₀_ne : v₀ ≠ 0 := (Finset.mem_filter.mp hv₀_mem).2
  refine ⟨v₀, hv₀_ne, fun v hv_ne => ?_⟩
  by_cases hle : intQuadForm G v ≤ M
  · exact hv₀_min v (hmem_of_le v hv_ne hle)
  · have hv₀_le_M : intQuadForm G v₀ ≤ M := hv₀_min e₀ (hmem_of_le e₀ he₀_ne le_rfl)
    linarith

/-- Any shortest nonzero lattice vector is primitive (no integer `d > 1` divides all entries). -/
lemma primitive_of_shortest {m : ℕ}
    (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hG : G.PosDef)
    (v₀ : Fin (m + 1) → ℤ) (hv₀_ne : v₀ ≠ 0)
    (hmin : ∀ v : Fin (m + 1) → ℤ, v ≠ 0 → intQuadForm G v₀ ≤ intQuadForm G v) :
    ∀ d : ℕ, 1 < d → ¬ (∀ i : Fin (m + 1), (d : ℤ) ∣ v₀ i) := by
  intro d hd hdvd
  let w : Fin (m + 1) → ℤ := fun i => v₀ i / (d : ℤ)
  have hw_eq : ∀ i, v₀ i = (d : ℤ) * w i := fun i => (Int.mul_ediv_cancel' (hdvd i)).symm
  have hw_ne : w ≠ 0 := by
    intro h0
    apply hv₀_ne
    ext i
    rw [hw_eq i, congr_fun h0 i]
    simp
  have hq : intQuadForm G v₀ = (d : ℝ) ^ 2 * intQuadForm G w := by
    have hvec : (fun i => (v₀ i : ℝ)) = (d : ℝ) • (fun i => (w i : ℝ)) := by
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, hw_eq i, Int.cast_mul, Int.cast_natCast]
    unfold intQuadForm
    rw [hvec]
    exact realQuadForm_smul G (d : ℝ) (fun i => (w i : ℝ))
  have hw_pos : 0 < intQuadForm G w := by
    have hneR : (fun i => (w i : ℝ)) ≠ 0 := by
      intro h0
      apply hw_ne
      ext i
      have hi : (w i : ℝ) = ((0 : ℤ) : ℝ) := by simpa using congr_fun h0 i
      exact Int.cast_injective hi
    simpa [intQuadForm, star_trivial] using hG.dotProduct_mulVec_pos hneR
  have hd_gt : (1 : ℝ) < (d : ℝ) ^ 2 := by
    have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    nlinarith
  have hle := hmin w hw_ne
  nlinarith

/-- Unimodular completion of a primitive nonzero integer vector `v ∈ ℤ^{n+1}` to a first column
of a matrix `U ∈ GL_{n+1}(ℤ)`. -/
lemma unimodular_complete_primitive : ∀ (n : ℕ) (v : Fin (n + 1) → ℤ),
    v ≠ 0 → (∀ d : ℕ, 1 < d → ¬ (∀ i, (d : ℤ) ∣ v i)) →
    ∃ U : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ, ∀ i : Fin (n + 1), U.val i 0 = v i := by
  intro n
  induction n with
  | zero =>
    intro v hv_ne hprim
    have hv0_ne : v 0 ≠ 0 := by
      intro h0; apply hv_ne; ext i; fin_cases i; exact h0
    have habs : (v 0).natAbs = 1 := by
      by_contra hne1
      have hpos : 0 < (v 0).natAbs := Int.natAbs_pos.mpr hv0_ne
      have hgt1 : 1 < (v 0).natAbs := by omega
      apply hprim (v 0).natAbs hgt1
      intro i; fin_cases i
      exact Int.natAbs_dvd_self
    have hv_sq : v 0 * v 0 = 1 := by
      rcases Int.natAbs_eq (v 0) with h1 | h1 <;> rw [habs] at h1 <;> simp [h1]
    let M : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ => v 0
    have hM2 : M * M = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [M, Matrix.mul_apply, Fin.sum_univ_one, hv_sq]
    exact ⟨⟨M, M, hM2, hM2⟩, fun i => by fin_cases i; rfl⟩
  | succ k ih =>
    intro v hv_ne hprim
    let v' : Fin (k + 1) → ℤ := fun i => v i.succ
    by_cases hv'0 : v' = 0
    · -- Tail is zero, so v 0 = ±1
      have hv0_ne : v 0 ≠ 0 := by
        intro h0
        apply hv_ne
        ext i
        refine Fin.cases h0 (fun j => congr_fun hv'0 j) i
      have habs : (v 0).natAbs = 1 := by
        by_contra hne1
        have hpos : 0 < (v 0).natAbs := Int.natAbs_pos.mpr hv0_ne
        have hgt1 : 1 < (v 0).natAbs := by omega
        apply hprim (v 0).natAbs hgt1
        intro i
        refine Fin.cases Int.natAbs_dvd_self (fun j => ?_) i
        have hj : v j.succ = 0 := congr_fun hv'0 j
        rw [hj]; exact dvd_zero _
      have hv_sq : v 0 * v 0 = 1 := by
        rcases Int.natAbs_eq (v 0) with h1 | h1 <;> rw [habs] at h1 <;> simp [h1]
      let M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ :=
        Matrix.diagonal (Fin.cons (v 0) (fun _ => (1 : ℤ)))
      have hM2 : M * M = 1 := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1
        ext i
        refine Fin.cases ?_ (fun j => by simp) i
        simp [hv_sq]
      refine ⟨⟨M, M, hM2, hM2⟩, fun i => ?_⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [M]
      · simp [M, Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero j)]
        exact (congr_fun hv'0 j).symm
    · -- Tail is nonzero: factor out g = gcd(v')
      let g : ℕ := Finset.univ.gcd (fun i : Fin (k + 1) => (v' i).natAbs)
      have hg_dvd : ∀ i : Fin (k + 1), (g : ℤ) ∣ v' i := fun i => by
        have h1 : g ∣ (v' i).natAbs := Finset.gcd_dvd (Finset.mem_univ i)
        exact Int.natCast_dvd.mpr h1
      have hg_pos : 0 < g := by
        have hex : ∃ i, v' i ≠ 0 := Function.ne_iff.mp hv'0
        rcases hex with ⟨i, hi⟩
        have h1 : g ∣ (v' i).natAbs := Finset.gcd_dvd (Finset.mem_univ i)
        have hne : (v' i).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hi
        exact Nat.pos_of_ne_zero (fun h0 => hne (by rw [h0] at h1; exact zero_dvd_iff.mp h1))
      let v'' : Fin (k + 1) → ℤ := fun i => v' i / (g : ℤ)
      have hv''_mul : ∀ i, (g : ℤ) * v'' i = v' i := fun i => Int.mul_ediv_cancel' (hg_dvd i)
      have hv''_ne : v'' ≠ 0 := by
        intro h0
        apply hv'0
        ext i
        have hi : v'' i = 0 := congr_fun h0 i
        rw [← hv''_mul i, hi, mul_zero]
        rfl
      have hv''_prim : ∀ d : ℕ, 1 < d → ¬ (∀ i, (d : ℤ) ∣ v'' i) := by
        intro d hd hdvd
        have hgd : g * d ∣ g := by
          apply Finset.dvd_gcd
          intro i _
          have h1 : ((g * d : ℕ) : ℤ) ∣ v' i := by
            rcases hdvd i with ⟨c, hc⟩
            refine ⟨c, ?_⟩
            rw [← hv''_mul i, hc]; push_cast; ring
          exact Int.natCast_dvd.mp h1
        have hle : g * d ≤ g := Nat.le_of_dvd hg_pos hgd
        nlinarith
      rcases ih v'' hv''_ne hv''_prim with ⟨U', hU'⟩
      -- gcd(v 0, g) = 1
      have hcop : Nat.Coprime (v 0).natAbs g := by
        by_contra hncop
        let d := Nat.gcd (v 0).natAbs g
        have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ hg_pos
        have hd_gt1 : 1 < d := by
          have hne1 : d ≠ 1 := hncop
          omega
        apply hprim d hd_gt1
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
        · exact dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) (hg_dvd j)
      -- Bézout: a * v 0 + b * g = 1
      let a : ℤ := Int.gcdA (v 0) (g : ℤ)
      let b : ℤ := Int.gcdB (v 0) (g : ℤ)
      have hbez : v 0 * a + (g : ℤ) * b = 1 := by
        have h := Int.gcd_eq_gcd_ab (v 0) (g : ℤ)
        have hgcd1 : Int.gcd (v 0) (g : ℤ) = 1 := by
          simpa [Int.gcd] using hcop
        rw [hgcd1] at h
        change (1 : ℤ) = v 0 * a + (g : ℤ) * b at h
        exact h.symm
      -- Build blockDiag(1, U') in GL_{k+2}(ℤ)
      let liftU' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ → Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ :=
        fun M => Matrix.of fun i j =>
          Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => M i' j') j) i
      have hlift_mul : ∀ M₁ M₂, liftU' M₁ * liftU' M₂ = liftU' (M₁ * M₂) := by
        intro M₁ M₂
        ext i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · simp [liftU', Matrix.mul_apply, Fin.sum_univ_succ]
        · simp [liftU', Matrix.mul_apply, Fin.sum_univ_succ]
        · simp [liftU', Matrix.mul_apply, Fin.sum_univ_succ]
        · simp [liftU', Matrix.mul_apply, Fin.sum_univ_succ]
      have hlift_one : liftU' 1 = 1 := by
        ext i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · simp [liftU']
        · simp [liftU', Matrix.one_apply_ne (Fin.succ_ne_zero j').symm]
        · simp [liftU', Matrix.one_apply_ne (Fin.succ_ne_zero i')]
        · simp [liftU', Matrix.one_apply]
      let U'_big : (Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ)ˣ :=
        ⟨liftU' U'.val, liftU' (U'⁻¹).val,
          by rw [hlift_mul, Units.mul_inv, hlift_one],
          by rw [hlift_mul, Units.inv_mul, hlift_one]⟩
      -- Build top-left 2×2 matrix A = ![![v 0, -b], ![g, a]] embedded in GL_{k+2}(ℤ)
      let embed2 : Matrix (Fin 2) (Fin 2) ℤ → Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ := fun M =>
        Matrix.of fun i j =>
          if hi : i.val < 2 then
            if hj : j.val < 2 then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
          else
            if i = j then 1 else 0
      have hembed_mul : ∀ M₁ M₂, embed2 M₁ * embed2 M₂ = embed2 (M₁ * M₂) := by
        intro M₁ M₂
        ext i j
        simp only [embed2, Matrix.mul_apply, Matrix.of_apply]
        by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
        · simp only [hi, hj, ↓reduceDIte]
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
          have hrest : ∑ x : Fin k,
              (if hx : x.succ.succ.val < 2 then M₁ ⟨i.val, hi⟩ ⟨x.succ.succ.val, hx⟩ else 0) *
              (if hx : x.succ.succ.val < 2 then M₂ ⟨x.succ.succ.val, hx⟩ ⟨j.val, hj⟩
                else if x.succ.succ = j then 1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun x _ => ?_
            have hge : ¬ (x.succ.succ.val < 2) := by simp only [Fin.val_succ]; omega
            rw [dite_eq_right_iff.mpr (fun h => (hge h).elim), zero_mul]
          rw [hrest, add_zero, Fin.sum_univ_two]
          simp only [Fin.val_zero, Fin.val_succ, zero_add, Nat.reduceLT, ↓reduceDIte]
          rfl
        · simp only [hi, hj, ↓reduceDIte]
          refine Finset.sum_eq_zero fun x _ => ?_
          by_cases hx : x.val < 2
          · simp [hx, hj]
          · simp [hx]
        · simp only [hi, hj, ↓reduceDIte]
          rw [Finset.sum_eq_single i]
          · have hne : ¬ (i.val < 2) := hi
            simp [hne, hj]
          · intro x _ hxi
            have hne : i ≠ x := Ne.symm hxi
            simp [hne]
          · intro h; exact (h (Finset.mem_univ i)).elim
        · simp only [hi, hj, ↓reduceDIte]
          rw [Finset.sum_eq_single i]
          · simp [hi]
          · intro x _ hxi
            have hne : i ≠ x := Ne.symm hxi
            simp [hne]
          · intro h; exact (h (Finset.mem_univ i)).elim
      have hembed_one : embed2 1 = 1 := by
        ext i j
        simp only [embed2, Matrix.of_apply, Matrix.one_apply]
        by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
        · simp only [hi, hj, ↓reduceDIte, Fin.ext_iff]
        · have hne : i ≠ j := fun h => hj (h ▸ hi)
          simp [hi, hj, hne]
        · have hne : i ≠ j := fun h => hi (h ▸ hj)
          simp [hi, hj, hne]
        · simp [hi, hj]
      let A2 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j =>
        match i.val, j.val with
        | 0, 0 => v 0
        | 0, 1 => -b
        | 1, 0 => (g : ℤ)
        | _, _ => a
      let A2inv : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j =>
        match i.val, j.val with
        | 0, 0 => a
        | 0, 1 => b
        | 1, 0 => -(g : ℤ)
        | _, _ => v 0
      have hA_mul : A2 * A2inv = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [A2, A2inv, Matrix.mul_apply, Fin.sum_univ_two]
        · linarith
        · ring
        · ring
        · linarith
      have hA_inv : A2inv * A2 = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [A2, A2inv, Matrix.mul_apply, Fin.sum_univ_two]
        · linarith
        · ring
        · ring
        · linarith
      let A_big : (Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ)ˣ :=
        ⟨embed2 A2, embed2 A2inv,
          by rw [hembed_mul, hA_mul, hembed_one],
          by rw [hembed_mul, hA_inv, hembed_one]⟩
      refine ⟨U'_big * A_big, fun i => ?_⟩
      change (liftU' U'.val * embed2 A2) i 0 = v i
      rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
      have hrest : ∑ x : Fin k, liftU' U'.val i x.succ.succ * embed2 A2 x.succ.succ 0 = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have h0 : embed2 A2 x.succ.succ 0 = 0 := by
          simp only [embed2, Matrix.of_apply]
          have hge : ¬ (x.succ.succ.val < 2) := by simp
          have hne : x.succ.succ ≠ (0 : Fin (k + 2)) := Fin.succ_ne_zero _
          simp [hge, hne]
        rw [h0, mul_zero]
      rw [hrest, add_zero]
      have hA00 : embed2 A2 0 0 = v 0 := by simp [embed2, A2]
      have hA10 : embed2 A2 (Fin.succ 0) 0 = (g : ℤ) := by simp [embed2, A2]
      rw [hA00, hA10]
      refine Fin.cases ?_ (fun i' => ?_) i
      · have h00 : liftU' U'.val 0 0 = 1 := rfl
        have h01 : liftU' U'.val 0 (Fin.succ 0) = 0 := rfl
        rw [h00, h01]; ring
      · simp only [liftU', Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, zero_mul, zero_add]
        rw [hU' i', mul_comm, hv''_mul i']

/-- Casting an integer matrix to a real matrix commutes with multiplication and transpose. -/
def intMatToReal {n : ℕ} : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) ℝ :=
  RingHom.mapMatrix (Int.castRingHom ℝ)

lemma intMatToReal_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    intMatToReal Mᵀ = (intMatToReal M)ᵀ := by
  ext i j; rfl

/-- Pure Euclidean HKZ / Cholesky-Gram-Schmidt reduction:
for any positive-definite real matrix `G ∈ Mat_n(ℝ)`, there exist `U ∈ GL_n(ℤ)`,
positive reals `h : Fin n → ℝ`, and an upper-unitriangular real matrix `R` with off-diagonal
entries `|R i j| ≤ 1/2` (`i < j`), such that `Uᵀ G U = Rᵀ diag(h) R` and
`(3/4) h_i ≤ h_{i+1}` for all `i + 1 < n`. -/
theorem hkz_cholesky_reduction : ∀ (n : ℕ) (G : Matrix (Fin n) (Fin n) ℝ), G.PosDef →
    ∃ (U : (Matrix (Fin n) (Fin n) ℤ)ˣ) (h : Fin n → ℝ) (R : Matrix (Fin n) (Fin n) ℝ),
      (∀ i, 0 < h i) ∧
      (∀ i, R i i = 1) ∧
      (∀ i j : Fin n, j < i → R i j = 0) ∧
      (∀ i j : Fin n, i < j → |R i j| ≤ 1 / 2) ∧
      (intMatToReal U.val)ᵀ * G * intMatToReal U.val = Rᵀ * Matrix.diagonal h * R ∧
      (∀ (i : Fin n) (hi : i.val + 1 < n), (3 / 4 : ℝ) * h i ≤ h ⟨i.val + 1, hi⟩) := by
  intro n
  induction n with
  | zero =>
    intro G _
    refine ⟨1, Fin.elim0, 1, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_, fun i => Fin.elim0 i⟩
    ext i; exact Fin.elim0 i
  | succ m ih =>
    intro G hG
    -- Step 1: shortest nonzero lattice vector v₀ ∈ ℤ^{m+1}, primitive, completed to U₀ ∈ GL_{m+1}(ℤ)
    rcases exists_shortest_nonzero_int_vec G hG with ⟨v₀, hv₀_ne, hv₀_min⟩
    have hv₀_prim := primitive_of_shortest G hG v₀ hv₀_ne hv₀_min
    rcases unimodular_complete_primitive m v₀ hv₀_ne hv₀_prim with ⟨U₀, hU₀⟩
    -- Transformed Gram matrix G₁ = U₀ᵀ G U₀
    let U₀R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := intMatToReal U₀.val
    let G₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := U₀Rᵀ * G * U₀R
    have hU₀R_inv : U₀R * intMatToReal (U₀⁻¹).val = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hU₀R_inj : Function.Injective U₀R.mulVec := by
      intro x y hxy
      let U₀invR : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
        intMatToReal (U₀⁻¹ : (Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)ˣ).val
      have hinv : U₀invR * U₀R = 1 := by
        change intMatToReal (U₀⁻¹ : (Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)ˣ).val *
          intMatToReal U₀.val = 1
        rw [← map_mul, Units.inv_mul, map_one]
      have h1 := congr_arg U₀invR.mulVec hxy
      simpa only [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] using h1
    have hG₁_pos : G₁.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ (fun x hx => ?_)
      · have hsym : Gᵀ = G := by
          simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hG.1
        show G₁ᴴ = G₁
        simp only [G₁, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
          Matrix.transpose_transpose, hsym, Matrix.mul_assoc]
      · have hUx : U₀R.mulVec x ≠ 0 := fun h0 => hx (hU₀R_inj (by rw [h0, Matrix.mulVec_zero]))
        have hval : dotProduct (star x) (G₁.mulVec x) =
            dotProduct (star (U₀R.mulVec x)) (G.mulVec (U₀R.mulVec x)) := by
          simp only [G₁, star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
            Matrix.vecMul_transpose]
        rw [hval]
        exact hG.dotProduct_mulVec_pos hUx
    have hG₁_sym : ∀ i j, G₁ i j = G₁ j i := fun i j => by
      have h := congr_fun (congr_fun hG₁_pos.1 j) i
      simpa [Matrix.conjTranspose] using h
    -- Minimality of h₀ = G₁ 0 0 over all nonzero integer vectors
    let h₀ : ℝ := G₁ 0 0
    have hh₀_pos : 0 < h₀ := by
      have hne0 : (Pi.single 0 (1 : ℝ) : Fin (m + 1) → ℝ) ≠ 0 := by
        intro h0; simpa using congr_fun h0 0
      have h := hG₁_pos.dotProduct_mulVec_pos hne0
      simpa [h₀, star_trivial, Matrix.mulVec_single, single_dotProduct, Matrix.col_apply] using h
    have hh₀_min : ∀ w : Fin (m + 1) → ℤ, w ≠ 0 → h₀ ≤ intQuadForm G₁ w := by
      intro w hw_ne
      let Uw : Fin (m + 1) → ℤ := U₀.val.mulVec w
      have hUw_ne : Uw ≠ 0 := by
        intro h0
        apply hw_ne
        have := congr_arg (U₀⁻¹).val.mulVec h0
        simpa [Uw, Matrix.mulVec_mulVec] using this
      have h1 : intQuadForm G₁ w = intQuadForm G Uw := by
        have hvec : (fun i => (Uw i : ℝ)) = U₀R.mulVec (fun i => (w i : ℝ)) := by
          ext i
          simp [Uw, U₀R, intMatToReal, Matrix.mulVec, dotProduct]
        unfold intQuadForm
        rw [hvec]
        simp only [G₁, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      have h2 : h₀ = intQuadForm G v₀ := by
        have hv : v₀ = U₀.val.mulVec (Pi.single 0 1) := by
          ext i; simp [Matrix.mulVec_single, hU₀ i]
        have h1' : intQuadForm G₁ (Pi.single 0 1) = intQuadForm G v₀ := by
          have hvec : (fun i => (v₀ i : ℝ)) =
              U₀R.mulVec (fun i => ((Pi.single (M := fun _ => ℤ) (0 : Fin (m + 1)) 1 i : ℤ) : ℝ)) := by
            ext i
            simp only [hv, U₀R, intMatToReal, Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply,
              Matrix.map_apply, Int.coe_castRingHom, Matrix.mulVec_single, MulOpposite.op_one,
              one_smul, Matrix.col_apply]
            rw [Finset.sum_eq_single 0]
            · simp
            · intro x _ hx; simp [Pi.single_eq_of_ne hx]
            · intro h; exact (h (Finset.mem_univ 0)).elim
          unfold intQuadForm
          rw [hvec]
          simp only [G₁, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        rw [← h1']
        have hsingle : (fun i => ((Pi.single (M := fun _ => ℤ) (0 : Fin (m + 1)) 1 i : ℤ) : ℝ)) =
            Pi.single 0 1 := by
          ext i; by_cases hi : i = 0 <;> simp [hi]
        simp [intQuadForm, hsingle, Matrix.mulVec_single, single_dotProduct, Matrix.col_apply, h₀]
      rw [h1, h2]
      exact hv₀_min Uw hUw_ne
    -- Step 2: Schur complement G_proj on Fin m
    let b : Fin m → ℝ := fun i => G₁ 0 i.succ
    let G_proj : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of fun i j => G₁ i.succ j.succ - b i * b j / h₀
    have hGproj_pos : G_proj.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ (fun y hy => ?_)
      · ext i j
        simp only [G_proj, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial,
          hG₁_sym j.succ i.succ]
        ring
      · let α : ℝ := -(dotProduct b y) / h₀
        let x : Fin (m + 1) → ℝ := Fin.cons α y
        have hx_ne : x ≠ 0 := by
          intro h0
          apply hy
          ext i
          have := congr_fun h0 i.succ
          simpa [x] using this
        have hquad : dotProduct (star y) (G_proj.mulVec y) =
            dotProduct (star x) (G₁.mulVec x) := by
          simp only [star_trivial, dotProduct, Matrix.mulVec, G_proj, Matrix.of_apply,
            Fin.sum_univ_succ, x, Fin.cons_zero, Fin.cons_succ]
          have hsym_b : ∀ i : Fin m, G₁ i.succ 0 = b i := fun i => hG₁_sym i.succ 0
          simp_rw [hsym_b]
          have hS : ∑ i : Fin m, y i * ∑ j : Fin m, (G₁ i.succ j.succ - b i * b j / h₀) * y j =
              (∑ i : Fin m, y i * ∑ j : Fin m, G₁ i.succ j.succ * y j) -
              (∑ i : Fin m, b i * y i) ^ 2 / h₀ := by
            have h1 : ∀ i : Fin m,
                ∑ j : Fin m, (G₁ i.succ j.succ - b i * b j / h₀) * y j =
                (∑ j : Fin m, G₁ i.succ j.succ * y j) - (b i / h₀) * ∑ j : Fin m, b j * y j := by
              intro i
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
            simp_rw [h1, mul_sub]
            rw [Finset.sum_sub_distrib]
            congr 1
            have h2 : ∑ i : Fin m, y i * (b i / h₀ * ∑ j : Fin m, b j * y j) =
                (∑ i : Fin m, b i * y i) * (∑ j : Fin m, b j * y j) / h₀ := by
              rw [Finset.sum_mul, Finset.sum_div]
              refine Finset.sum_congr rfl fun i _ => ?_
              ring
            rw [h2, sq]
          rw [hS]
          have hRHS : α * (G₁ 0 0 * α + ∑ j : Fin m, b j * y j) +
              ∑ i : Fin m, y i * (b i * α + ∑ j : Fin m, G₁ i.succ j.succ * y j) =
              (∑ i : Fin m, y i * ∑ j : Fin m, G₁ i.succ j.succ * y j) +
              h₀ * α ^ 2 + 2 * α * (∑ i : Fin m, b i * y i) := by
            have hsplit : ∑ i : Fin m, y i * (b i * α + ∑ j : Fin m, G₁ i.succ j.succ * y j) =
                α * (∑ i : Fin m, b i * y i) +
                ∑ i : Fin m, y i * ∑ j : Fin m, G₁ i.succ j.succ * y j := by
              simp_rw [mul_add]
              rw [Finset.sum_add_distrib, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun i _ => ?_
              ring
            rw [hsplit]
            change α * (h₀ * α + ∑ j : Fin m, b j * y j) + _ = _
            ring
          rw [hRHS]
          have hα : h₀ * α ^ 2 + 2 * α * (∑ i : Fin m, b i * y i) =
              -((∑ i : Fin m, b i * y i) ^ 2 / h₀) := by
            dsimp only [α, dotProduct]
            field_simp [ne_of_gt hh₀_pos]
            ring
          linarith
        rw [hquad]
        exact hG₁_pos.dotProduct_mulVec_pos hx_ne
    -- Step 3: Apply IH to G_proj
    rcases ih G_proj hGproj_pos with ⟨Utail, htail, Rtail, hhtail_pos, hRtail_diag, hRtail_low,
      hRtail_half, hGproj_eq, htail_hkz⟩
    -- Lift Utail to blockDiag(1, Utail) ∈ GL_{m+1}(ℤ)
    let liftTail : Matrix (Fin m) (Fin m) ℤ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := fun M =>
      Matrix.of fun i j =>
        Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => M i' j') j) i
    have hlift_mul : ∀ M₁ M₂, liftTail M₁ * liftTail M₂ = liftTail (M₁ * M₂) := by
      intro M₁ M₂
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
        simp [liftTail, Matrix.mul_apply, Fin.sum_univ_succ]
    have hlift_one : liftTail 1 = 1 := by
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [liftTail]
      · simp [liftTail, Matrix.one_apply_ne (Fin.succ_ne_zero j').symm]
      · simp [liftTail, Matrix.one_apply_ne (Fin.succ_ne_zero i')]
      · simp [liftTail, Matrix.one_apply]
    let U₁ : (Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)ˣ :=
      ⟨liftTail Utail.val, liftTail (Utail⁻¹).val,
        by rw [hlift_mul, Units.mul_inv, hlift_one],
        by rw [hlift_mul, Units.inv_mul, hlift_one]⟩
    -- Row 0 off-diagonal coefficients r_j = (Utailᵀ b)_j / h₀, size-reduced by q_j = round(r_j)
    let UtailR : Matrix (Fin m) (Fin m) ℝ := intMatToReal Utail.val
    let r : Fin m → ℝ := fun j => (dotProduct b (fun i => UtailR i j)) / h₀
    let q : Fin m → ℤ := fun j => round (r j)
    let r' : Fin m → ℝ := fun j => r j - (q j : ℝ)
    have hr'_half : ∀ j : Fin m, |r' j| ≤ 1 / 2 := fun j => abs_sub_round (r j)
    -- Unipotent size-reduction matrix S = [[1, -qᵀ], [0, I_m]] ∈ GL_{m+1}(ℤ)
    let makeS : (Fin m → ℤ) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := fun c =>
      Matrix.of fun i j =>
        Fin.cases (Fin.cases 1 (fun j' => c j') j)
          (fun i' => Fin.cases 0 (fun j' => if i' = j' then 1 else 0) j) i
    have hmakeS_mul : ∀ c₁ c₂, makeS c₁ * makeS c₂ = makeS (c₁ + c₂) := by
      intro c₁ c₂
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [makeS, Matrix.mul_apply, Fin.sum_univ_succ]
      · simp [makeS, Matrix.mul_apply, Fin.sum_univ_succ, add_comm]
      · simp [makeS, Matrix.mul_apply, Fin.sum_univ_succ]
      · simp [makeS, Matrix.mul_apply, Fin.sum_univ_succ]
    have hmakeS_zero : makeS 0 = 1 := by
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [makeS]
      · simp [makeS, Matrix.one_apply_ne (Fin.succ_ne_zero j').symm]
      · simp [makeS, Matrix.one_apply_ne (Fin.succ_ne_zero i')]
      · simp [makeS, Matrix.one_apply]
    let S : (Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)ˣ :=
      ⟨makeS (-q), makeS q,
        by rw [hmakeS_mul, neg_add_cancel, hmakeS_zero],
        by rw [hmakeS_mul, add_neg_cancel, hmakeS_zero]⟩
    -- Assemble final U = U₀ * U₁ * S, h = Fin.cons h₀ htail, R = [[1, r'ᵀ], [0, Rtail]]
    let U : (Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)ˣ := U₀ * U₁ * S
    let h : Fin (m + 1) → ℝ := Fin.cons h₀ htail
    let R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.of fun i j =>
        Fin.cases (Fin.cases 1 r' j) (fun i' => Fin.cases 0 (fun j' => Rtail i' j') j) i
    -- Prove the factorization (U₁ * S)ᵀ G₁ (U₁ * S) = Rᵀ diag(h) R
    have hfact_G1 :
        (intMatToReal (U₁ * S).val)ᵀ * G₁ * intMatToReal (U₁ * S).val =
          Rᵀ * Matrix.diagonal h * R := by
      -- First compute G₂ = U₁ᵀ G₁ U₁
      let G₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
        (intMatToReal U₁.val)ᵀ * G₁ * intMatToReal U₁.val
      have hG₂_00 : G₂ 0 0 = h₀ := by
        simp [G₂, U₁, liftTail, intMatToReal, Matrix.mul_apply, Fin.sum_univ_succ, h₀]
      have hG₂_0s : ∀ j : Fin m, G₂ 0 j.succ = h₀ * r j := by
        intro j
        have h1 : G₂ 0 j.succ = dotProduct b (fun i => UtailR i j) := by
          simp [G₂, U₁, liftTail, intMatToReal, UtailR, Matrix.mul_apply, Fin.sum_univ_succ,
            dotProduct, b]
        rw [h1]
        dsimp only [r]
        field_simp [ne_of_gt hh₀_pos]
      have hG₂_s0 : ∀ i : Fin m, G₂ i.succ 0 = h₀ * r i := by
        intro i
        have h1 : G₂ i.succ 0 = dotProduct b (fun l => UtailR l i) := by
          simp only [G₂, U₁, liftTail, intMatToReal, UtailR, Matrix.mul_apply,
            Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_succ, Fin.cases_zero,
            Fin.cases_succ, RingHom.mapMatrix_apply, Matrix.map_apply, map_one, map_zero,
            mul_zero, zero_mul, add_zero, zero_add, mul_one, Finset.sum_const_zero, dotProduct]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hG₁_sym l.succ 0, mul_comm]
        rw [h1]
        dsimp only [r]
        field_simp [ne_of_gt hh₀_pos]
      have hG₂_ss : ∀ i j : Fin m,
          G₂ i.succ j.succ = (Rtailᵀ * Matrix.diagonal htail * Rtail) i j + h₀ * r i * r j := by
        intro i j
        have h1 : G₂ i.succ j.succ =
            (UtailRᵀ * (Matrix.of fun (a c : Fin m) => G₁ a.succ c.succ) * UtailR) i j := by
          simp only [G₂, U₁, liftTail, intMatToReal, UtailR, Matrix.mul_apply,
            Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_succ, Fin.cases_zero,
            Fin.cases_succ, RingHom.mapMatrix_apply, Matrix.map_apply, map_zero,
            mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero]
        have h2 : (UtailRᵀ * (Matrix.of fun (a c : Fin m) => G₁ a.succ c.succ) * UtailR) i j =
            (UtailRᵀ * G_proj * UtailR) i j + h₀ * r i * r j := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, G_proj, Matrix.of_apply]
          have h3 : ∑ l : Fin m, (∑ a : Fin m, UtailR a i * (G₁ a.succ l.succ - b a * b l / h₀)) * UtailR l j =
              (∑ l : Fin m, (∑ a : Fin m, UtailR a i * G₁ a.succ l.succ) * UtailR l j) -
              (∑ a : Fin m, b a * UtailR a i) * (∑ l : Fin m, b l * UtailR l j) / h₀ := by
            have hinner : ∀ l : Fin m,
                ∑ a : Fin m, UtailR a i * (G₁ a.succ l.succ - b a * b l / h₀) =
                (∑ a : Fin m, UtailR a i * G₁ a.succ l.succ) -
                (b l / h₀) * ∑ a : Fin m, b a * UtailR a i := by
              intro l
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun a _ => ?_
              ring
            simp_rw [hinner, sub_mul]
            rw [Finset.sum_sub_distrib]
            congr 1
            rw [Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun l _ => ?_
            ring
          rw [h3]
          have hprod : (∑ a : Fin m, b a * UtailR a i) * (∑ l : Fin m, b l * UtailR l j) / h₀ =
              h₀ * r i * r j := by
            dsimp only [r, dotProduct]
            field_simp [ne_of_gt hh₀_pos]
          linarith
        rw [h1, h2, hGproj_eq]
      -- Now multiply G₂ by S on both sides
      have hUS : (intMatToReal (U₁ * S).val)ᵀ * G₁ * intMatToReal (U₁ * S).val =
          (intMatToReal S.val)ᵀ * G₂ * intMatToReal S.val := by
        simp only [Units.val_mul, map_mul, Matrix.transpose_mul, G₂, Matrix.mul_assoc]
      rw [hUS]
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · -- (0, 0)
        simp [S, makeS, intMatToReal, R, h, Matrix.mul_apply, Fin.sum_univ_succ, hG₂_00]
      · -- (0, j'+1)
        simp only [S, makeS, intMatToReal, R, h, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, Matrix.diagonal_apply, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
          Fin.cons_zero, Fin.cons_succ, RingHom.mapMatrix_apply, Matrix.map_apply,
          Int.coe_castRingHom, Pi.neg_apply, Int.cast_one, Int.cast_zero, Int.cast_neg,
          mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, Finset.sum_const_zero,
          ↓reduceIte, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]
        rw [Finset.sum_eq_single j']
        · simp only [↓reduceIte, Int.cast_one, mul_one, hG₂_00, hG₂_0s j']
          dsimp only [r']; ring
        · intro x _ hx; simp [hx]
        · intro hx; exact (hx (Finset.mem_univ j')).elim
      · -- (i'+1, 0)
        simp only [S, makeS, intMatToReal, R, h, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, Matrix.diagonal_apply, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
          Fin.cons_zero, Fin.cons_succ, RingHom.mapMatrix_apply, Matrix.map_apply,
          Int.coe_castRingHom, Pi.neg_apply, Int.cast_one, Int.cast_zero, Int.cast_neg,
          mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, Finset.sum_const_zero,
          ↓reduceIte, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]
        rw [Finset.sum_eq_single i']
        · simp only [↓reduceIte, Int.cast_one, one_mul, hG₂_00, hG₂_s0 i']
          dsimp only [r']; ring
        · intro x _ hx; simp [hx]
        · intro hx; exact (hx (Finset.mem_univ i')).elim
      · -- (i'+1, j'+1)
        simp only [S, makeS, intMatToReal, R, h, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, Matrix.diagonal_apply, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
          Fin.cons_zero, Fin.cons_succ, RingHom.mapMatrix_apply, Matrix.map_apply,
          Int.coe_castRingHom, Pi.neg_apply, apply_ite Int.cast, Int.cast_one, Int.cast_zero,
          Int.cast_neg, mul_zero, add_zero, zero_add, Finset.sum_const_zero, ↓reduceIte,
          Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]
        have hL1 : ∑ x : Fin m, (if x = i' then (1 : ℝ) else 0) * G₂ x.succ 0 = G₂ i'.succ 0 := by
          rw [Finset.sum_eq_single i']
          · simp
          · intro x _ hx; simp [hx]
          · intro hx; exact (hx (Finset.mem_univ i')).elim
        have hL2 : ∑ x : Fin m, (-(q i' : ℝ) * G₂ 0 x.succ +
            ∑ y : Fin m, (if y = i' then (1 : ℝ) else 0) * G₂ y.succ x.succ) *
            (if x = j' then (1 : ℝ) else 0) =
            -(q i' : ℝ) * G₂ 0 j'.succ + G₂ i'.succ j'.succ := by
          rw [Finset.sum_eq_single j']
          · simp only [↓reduceIte, mul_one]
            congr 1
            rw [Finset.sum_eq_single i']
            · simp
            · intro y _ hy; simp [hy]
            · intro hy; exact (hy (Finset.mem_univ i')).elim
          · intro x _ hx; simp [hx]
          · intro hx; exact (hx (Finset.mem_univ j')).elim
        rw [hL1, hL2, hG₂_00, hG₂_0s j', hG₂_s0 i', hG₂_ss i' j']
        have hRtail_entry : (Rtailᵀ * Matrix.diagonal htail * Rtail) i' j' =
            ∑ x : Fin m, (∑ y : Fin m, Rtail y i' * (if y = x then htail y else 0)) * Rtail x j' := by
          simp [Matrix.mul_apply, Matrix.diagonal_apply]
        rw [hRtail_entry]
        have hRsum : ∑ x : Fin m,
            (∑ y : Fin m, Rtail y i' * (if y.succ = x.succ then htail y else 0)) * Rtail x j' =
            ∑ x : Fin m,
            (∑ y : Fin m, Rtail y i' * (if y = x then htail y else 0)) * Rtail x j' := by
          refine Finset.sum_congr rfl fun x _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun y _ => ?_
          simp [Fin.succ_inj]
        rw [hRsum]
        dsimp only [r']
        ring
    -- Full factorization Uᵀ G U = Rᵀ diag(h) R
    have hfact_full :
        (intMatToReal U.val)ᵀ * G * intMatToReal U.val = Rᵀ * Matrix.diagonal h * R := by
      have hU : (intMatToReal U.val)ᵀ * G * intMatToReal U.val =
          (intMatToReal (U₁ * S).val)ᵀ * G₁ * intMatToReal (U₁ * S).val := by
        simp only [U, Units.val_mul, map_mul, Matrix.transpose_mul, G₁, U₀R, Matrix.mul_assoc]
      rw [hU, hfact_G1]
    -- Verify all 6 HKZ properties!
    refine ⟨U, h, R, ?_, ?_, ?_, ?_, hfact_full, ?_⟩
    · intro i; exact Fin.cases hh₀_pos hhtail_pos i
    · intro i; refine Fin.cases (by simp [R]) (fun i' => by simp [R, hRtail_diag i']) i
    · intro i j hji
      refine Fin.cases (fun h => by exfalso; exact Fin.not_lt_zero j h) (fun i' h => ?_) i hji
      refine Fin.cases (by simp [R]) (fun j' h' => ?_) j h
      exact hRtail_low i' j' (Fin.succ_lt_succ_iff.mp h')
    · intro i j hij
      refine Fin.cases (fun h => ?_) (fun i' h => ?_) i hij
      · refine Fin.cases (fun h0 => by exfalso; exact lt_irrefl _ h0) (fun j' _ => hr'_half j') j h
      · refine Fin.cases (fun h0 => by exfalso; exact Fin.not_lt_zero _ h0) (fun j' h' => ?_) j h
        exact hRtail_half i' j' (Fin.succ_lt_succ_iff.mp h')
    · -- Lovász/HKZ condition: (3/4) h_i ≤ h_{i+1}
      intro i
      refine Fin.cases ?_ (fun i' => ?_) i
      · intro hi0
        have hm_pos : 0 < m := by
          have : (0 : Fin (m + 1)).val + 1 < m + 1 := hi0
          simp only [Fin.val_zero] at this; omega
        let idx0 : Fin m := ⟨0, hm_pos⟩
        let e1 : Fin (m + 1) → ℤ := Pi.single (Fin.succ idx0) 1
        let w : Fin (m + 1) → ℤ := (U₁ * S).val.mulVec e1
        have hw_ne : w ≠ 0 := by
          intro h0
          have h1 := congr_arg ((U₁ * S)⁻¹).val.mulVec h0
          simp only [w, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec,
            Matrix.mulVec_zero] at h1
          have := congr_fun h1 (Fin.succ idx0)
          simp [e1] at this
        have hmin_w : h₀ ≤ intQuadForm G₁ w := hh₀_min w hw_ne
        have hval_w : intQuadForm G₁ w = h₀ * (r' idx0) ^ 2 + htail idx0 := by
          have hvec : (fun k => (w k : ℝ)) =
              (intMatToReal (U₁ * S).val).mulVec (Pi.single (Fin.succ idx0) (1 : ℝ)) := by
            ext k
            have he1R : ∀ j, ((e1 j : ℤ) : ℝ) = Pi.single (M := fun _ => ℝ) (Fin.succ idx0) 1 j := fun j => by
              by_cases hj : j = Fin.succ idx0 <;> simp [e1, hj]
            simp [w, intMatToReal, Matrix.mulVec, dotProduct, he1R]
          have hq : intQuadForm G₁ w = (Rᵀ * Matrix.diagonal h * R) (Fin.succ idx0) (Fin.succ idx0) := by
            unfold intQuadForm
            rw [hvec, quadForm_mulVec_single, hfact_G1]
          rw [hq]
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
            Fin.sum_univ_succ, R, h, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
            Fin.cons_zero, Fin.cons_succ, ↓reduceIte, Fin.succ_ne_zero,
            Ne.symm (Fin.succ_ne_zero _), mul_zero, zero_mul, add_zero, zero_add,
            Finset.sum_const_zero]
          have htail_sum : ∑ x : Fin m,
              (∑ y : Fin m, Rtail y idx0 * (if y.succ = x.succ then htail y else 0)) * Rtail x idx0 =
              htail idx0 := by
            rw [Finset.sum_eq_single idx0]
            · rw [Finset.sum_eq_single idx0]
              · simp [hRtail_diag idx0]
              · intro y _ hy; simp [Fin.succ_inj, hy]
              · intro hy; exact (hy (Finset.mem_univ idx0)).elim
            · intro x _ hx
              have hx_gt : idx0 < x := by
                change idx0.val < x.val
                have hne : x.val ≠ 0 := fun h0 => hx (Fin.ext h0)
                dsimp only [idx0]; omega
              have h0 : Rtail x idx0 = 0 := hRtail_low x idx0 hx_gt
              rw [h0, mul_zero]
            · intro hx; exact (hx (Finset.mem_univ idx0)).elim
          rw [htail_sum]
          ring
        have hr_sq : (r' idx0) ^ 2 ≤ 1 / 4 := by
          have habs := hr'_half idx0
          have h1 : |r' idx0| ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith [abs_nonneg (r' idx0)]
          rw [sq_abs] at h1
          linarith
        have hidx_eq : (⟨(0 : Fin (m + 1)).val + 1, hi0⟩ : Fin (m + 1)) = Fin.succ idx0 := by
          ext; simp [idx0]
        rw [hidx_eq]
        change (3 / 4 : ℝ) * h₀ ≤ htail idx0
        nlinarith
      · intro hi'
        have hi'' : i'.val + 1 < m := by
          have : i'.succ.val + 1 < m + 1 := hi'
          simp only [Fin.val_succ] at this; omega
        have hidx_eq : (⟨i'.succ.val + 1, hi'⟩ : Fin (m + 1)) = Fin.succ ⟨i'.val + 1, hi''⟩ := by
          ext; simp
        rw [hidx_eq]
        exact htail_hkz i' hi''

/-- Corollary of HKZ reduction: for any positive-definite real matrix `G ∈ Mat_n(ℝ)` whose
diagonal entries after unimodular reduction are integers (hence `≥ 1`), there exists `U ∈ GL_n(ℤ)`
such that every diagonal entry of `Uᵀ G U` is at most `2^{2 n^2} det(G)`. -/
theorem hkz_short_basis_bound {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef)
    (hint : ∀ v : Fin n → ℤ, v ≠ 0 → (1 : ℝ) ≤ intQuadForm G v) :
    ∃ U : (Matrix (Fin n) (Fin n) ℤ)ˣ,
      ∀ i : Fin n, ((intMatToReal U.val)ᵀ * G * intMatToReal U.val) i i ≤
        (2 : ℝ) ^ (2 * n ^ 2) * G.det := by
  rcases hkz_cholesky_reduction n G hG with
    ⟨U, h, R, hh_pos, hR_diag, hR_low, hR_half, hfact, hhkz⟩
  -- 1. h_j ≤ (4/3)^(i - j) * h_i for j ≤ i
  have hh_ratio : ∀ (j i : Fin n), j.val ≤ i.val →
      h j ≤ ((4 : ℝ) / 3) ^ (i.val - j.val) * h i := by
    intro j i hji
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hji
    induction d generalizing i with
    | zero =>
      have hij : i = j := Fin.ext (by omega)
      subst hij; simp
    | succ k ih =>
      have hk_lt : j.val + k < n := by omega
      let i' : Fin n := ⟨j.val + k, hk_lt⟩
      have hi'_val : i'.val = j.val + k := rfl
      have h1 : h j ≤ ((4 : ℝ) / 3) ^ (i'.val - j.val) * h i' := ih i' (by omega) (by omega)
      have h2 : (3 / 4 : ℝ) * h i' ≤ h ⟨i'.val + 1, by omega⟩ := hhkz i' (by omega)
      have hi_eq : (⟨i'.val + 1, by omega⟩ : Fin n) = i := by
        apply Fin.ext
        change i'.val + 1 = i.val
        omega
      rw [hi_eq] at h2
      have h3 : h i' ≤ (4 / 3 : ℝ) * h i := by linarith
      have hexp : i.val - j.val = (i'.val - j.val) + 1 := by omega
      rw [hexp, pow_succ]
      have hpow_nn : (0 : ℝ) ≤ ((4 : ℝ) / 3) ^ (i'.val - j.val) := by positivity
      calc
        h j ≤ ((4 : ℝ) / 3) ^ (i'.val - j.val) * h i' := h1
        _ ≤ ((4 : ℝ) / 3) ^ (i'.val - j.val) * ((4 / 3 : ℝ) * h i) :=
              mul_le_mul_of_nonneg_left h3 hpow_nn
        _ = ((4 : ℝ) / 3) ^ (i'.val - j.val) * (4 / 3 : ℝ) * h i := by ring
  -- 2. Diagonal entry bound: G' i i ≤ (4/3)^i * h_i
  let G' : Matrix (Fin n) (Fin n) ℝ := (intMatToReal U.val)ᵀ * G * intMatToReal U.val
  have hdiag_le : ∀ i : Fin n, G' i i ≤ ((4 : ℝ) / 3) ^ i.val * h i := by
    intro i
    have hG'ii : G' i i = ∑ j : Fin n, (R j i) ^ 2 * h j := by
      change ((intMatToReal U.val)ᵀ * G * intMatToReal U.val) i i = _
      rw [hfact]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · simp; ring
      · intro k _ hk; simp [hk]
      · intro hk; exact (hk (Finset.mem_univ j)).elim
    rw [hG'ii]
    have hsplit : ∑ j : Fin n, (R j i) ^ 2 * h j =
        h i + ∑ j ∈ Finset.univ.filter (· < i), (R j i) ^ 2 * h j := by
      have hsub : ∑ j : Fin n, (R j i) ^ 2 * h j =
          ∑ j ∈ Finset.univ.filter (· ≤ i), (R j i) ^ 2 * h j := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot => ?_
        have hgt : i < j := not_le.mp (fun hle => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩))
        rw [hR_low j i hgt]; ring
      rw [hsub]
      have hfil : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, le_iff_eq_or_lt]
      rw [hfil, Finset.sum_insert (by simp), hR_diag i, one_pow, one_mul]
    rw [hsplit]
    have hsum_le : ∑ j ∈ Finset.univ.filter (· < i), (R j i) ^ 2 * h j ≤
        (1 / 4 : ℝ) * (∑ j ∈ Finset.univ.filter (· < i), ((4 : ℝ) / 3) ^ (i.val - j.val)) * h i := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      have hlt : j < i := (Finset.mem_filter.mp hj).2
      have hr2 : (R j i) ^ 2 ≤ 1 / 4 := by
        have habs := hR_half j i hlt
        have h1 : |R j i| ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith [abs_nonneg (R j i)]
        rw [sq_abs] at h1; linarith
      have hr_ratio := hh_ratio j i (le_of_lt hlt)
      calc
        (R j i) ^ 2 * h j ≤ (1 / 4 : ℝ) * h j :=
              mul_le_mul_of_nonneg_right hr2 (le_of_lt (hh_pos j))
        _ ≤ (1 / 4 : ℝ) * (((4 : ℝ) / 3) ^ (i.val - j.val) * h i) :=
              mul_le_mul_of_nonneg_left hr_ratio (by norm_num)
        _ = (1 / 4 : ℝ) * ((4 : ℝ) / 3) ^ (i.val - j.val) * h i := by ring
    -- Geometric sum identity: 1 + (1/4) * ∑_{k=1}^{i} (4/3)^k = (4/3)^i
    have hgeom : 1 + (1 / 4 : ℝ) * ∑ j ∈ Finset.univ.filter (· < i), ((4 : ℝ) / 3) ^ (i.val - j.val) =
        ((4 : ℝ) / 3) ^ i.val := by
      have hreindex : ∑ j ∈ Finset.univ.filter (· < i), ((4 : ℝ) / 3) ^ (i.val - j.val) =
          ∑ k ∈ Finset.range i.val, ((4 : ℝ) / 3) ^ (k + 1) := by
        refine Finset.sum_bij (fun j hj => i.val - 1 - j.val) ?_ ?_ ?_ ?_
        · intro j hj
          have hlt : j.val < i.val := (Finset.mem_filter.mp hj).2
          exact Finset.mem_range.mpr (by omega)
        · intro j₁ hj₁ j₂ hj₂ heq
          have h1 : j₁.val < i.val := (Finset.mem_filter.mp hj₁).2
          have h2 : j₂.val < i.val := (Finset.mem_filter.mp hj₂).2
          exact Fin.ext (by omega)
        · intro k hk
          have hklt : k < i.val := Finset.mem_range.mp hk
          refine ⟨⟨i.val - 1 - k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · show i.val - 1 - k < i.val; omega
          · show i.val - 1 - (i.val - 1 - k) = k; omega
        · intro j hj
          have hlt : j.val < i.val := (Finset.mem_filter.mp hj).2
          congr 1; omega
      rw [hreindex]
      clear hreindex
      induction i.val with
      | zero => simp
      | succ t iht =>
        rw [Finset.sum_range_succ, mul_add]
        have h1 : 1 + (1 / 4 : ℝ) * ∑ x ∈ Finset.range t, ((4 : ℝ) / 3) ^ (x + 1) = ((4 : ℝ) / 3) ^ t := iht
        rw [← add_assoc, h1, pow_succ]
        ring
    calc
      h i + ∑ j ∈ Finset.univ.filter (· < i), (R j i) ^ 2 * h j
        ≤ h i + (1 / 4 : ℝ) * (∑ j ∈ Finset.univ.filter (· < i), ((4 : ℝ) / 3) ^ (i.val - j.val)) * h i := by
            linarith
      _ = (1 + (1 / 4 : ℝ) * ∑ j ∈ Finset.univ.filter (· < i), ((4 : ℝ) / 3) ^ (i.val - j.val)) * h i := by
            ring
      _ = ((4 : ℝ) / 3) ^ i.val * h i := by rw [hgeom]
  -- 3. Determinant identity: det G = ∏ h_i
  have hdet_eq : ∏ i : Fin n, h i = G.det := by
    have hdetU : (intMatToReal U.val).det ^ 2 = 1 := by
      have h1 : U.val.det * (U⁻¹).val.det = 1 := by
        rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
      have hpm : U.val.det = 1 ∨ U.val.det = -1 :=
        Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨(U⁻¹).val.det, h1⟩)
      have hcast : (intMatToReal U.val).det = (U.val.det : ℝ) := by
        simpa [intMatToReal] using ((Int.castRingHom ℝ).map_det U.val).symm
      rw [hcast]
      rcases hpm with h1 | h1 <;> simp [h1]
    have hdetR : R.det = 1 := by
      have htri : R.BlockTriangular id := fun i j hji => hR_low i j hji
      rw [Matrix.det_of_isUpperTriangular htri]
      exact Finset.prod_eq_one fun i _ => hR_diag i
    have hdetG' : G'.det = G.det := by
      simp only [G', Matrix.det_mul, Matrix.det_transpose]
      calc
        (intMatToReal U.val).det * G.det * (intMatToReal U.val).det
          = (intMatToReal U.val).det ^ 2 * G.det := by ring
        _ = G.det := by rw [hdetU, one_mul]
    rw [← hdetG']
    have hdetG'_eq : G'.det = (Rᵀ * Matrix.diagonal h * R).det := congr_arg Matrix.det hfact
    rw [hdetG'_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetR, Matrix.det_diagonal]
    ring
  -- 4. Product bound and individual diagonal bound using G' j j ≥ 1
  have hG'_ge_one : ∀ j : Fin n, (1 : ℝ) ≤ G' j j := by
    intro j
    let col : Fin n → ℤ := U.val.mulVec (Pi.single j 1)
    have hcol_ne : col ≠ 0 := by
      intro h0
      have h1 := congr_arg (U⁻¹).val.mulVec h0
      simp only [col, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      have := congr_fun h1 j
      simp at this
    have hq : G' j j = intQuadForm G col := by
      have hvec : (fun k => (col k : ℝ)) = (intMatToReal U.val).mulVec (Pi.single j (1 : ℝ)) := by
        ext k
        simp [col, intMatToReal, Matrix.mulVec_single]
      unfold intQuadForm
      rw [hvec, quadForm_mulVec_single]
    rw [hq]
    exact hint col hcol_ne
  refine ⟨U, fun i => ?_⟩
  have hle_prod : G' i i ≤ ∏ j : Fin n, G' j j :=
    single_le_prod_of_one_le Finset.univ (fun j : Fin n => G' j j)
      (fun j _ => hG'_ge_one j) (Finset.mem_univ i)
  have hprod_le : ∏ j : Fin n, G' j j ≤ (2 : ℝ) ^ (2 * n ^ 2) * G.det := by
    have h1 : ∏ j : Fin n, G' j j ≤ ∏ j : Fin n, (((4 : ℝ) / 3) ^ j.val * h j) :=
      finset_prod_le_prod_nonneg Finset.univ (fun j => G' j j)
        (fun j => ((4 : ℝ) / 3) ^ j.val * h j)
        (fun j _ => le_trans zero_le_one (hG'_ge_one j)) fun j _ => hdiag_le j
    rw [Finset.prod_mul_distrib, hdet_eq] at h1
    have hpow_le : ∏ j : Fin n, ((4 : ℝ) / 3) ^ j.val ≤ (2 : ℝ) ^ (2 * n ^ 2) := by
      have hle2 : ∀ j : Fin n, ((4 : ℝ) / 3) ^ j.val ≤ (2 : ℝ) ^ (2 * n) := by
        intro j
        calc
          ((4 : ℝ) / 3) ^ j.val ≤ (2 : ℝ) ^ j.val :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) _
          _ ≤ (2 : ℝ) ^ (2 * n) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
      calc
        ∏ j : Fin n, ((4 : ℝ) / 3) ^ j.val ≤ ∏ _j : Fin n, (2 : ℝ) ^ (2 * n) :=
          finset_prod_le_prod_nonneg Finset.univ (fun j => ((4 : ℝ) / 3) ^ j.val)
            (fun _ => (2 : ℝ) ^ (2 * n)) (fun j _ => by positivity) fun j _ => hle2 j
        _ = ((2 : ℝ) ^ (2 * n)) ^ n := by simp
        _ = (2 : ℝ) ^ (2 * n ^ 2) := by rw [← pow_mul]; congr 1; ring
    have hdet_pos : 0 ≤ G.det := by
      rw [← hdet_eq]
      exact Finset.prod_nonneg fun j _ => le_of_lt (hh_pos j)
    exact le_trans h1 (mul_le_mul_of_nonneg_right hpow_le hdet_pos)
  exact le_trans hle_prod hprod_le

end ColemanCube
