/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ColemanCube.Defs.SuccessiveMinima
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

/-!
# Section 4 (Part 2) — Explicit Index Formula (Lemma 4.2) and `p`-adic Valuation Growth (Lemma 4.3)

Proves:
- `lemma_4_2_cm_formula_proved`: `c_m = [O_i^2 : R_m] / m^i` for every odd `m ≥ 1`.
- `lemma_4_3_valuation_growth_proved`: strict `p`-adic valuation growth of `c_{p^e}`,
  coprime multiplicativity `c_{m n} = c_m c_n`, and injectivity `c_m = c_n → m = n` for odd `m, n ≥ 1`.
-/

open scoped TensorProduct Matrix

namespace ColemanCube

/-! ## Helper lemmas on free `ℤ`-modules, indices, and saturation -/

/-- `toQ O : O.E →+* ℚ ⊗_ℤ O.E` is injective because `O.E` is a free `ℤ`-module. -/
private lemma toQ_injective_sec4 {g : ℕ} (O : RosatiEndOrder g) : Function.Injective (toQ O) := by
  intro x y hxy
  apply O.basis.repr.injective
  ext k
  let f : ℚ →ₗ[ℤ] O.E →ₗ[ℤ] ℚ :=
    { toFun := fun q =>
        { toFun := fun e => q * (O.basis.repr e k : ℚ)
          map_add' := fun e₁ e₂ => by
            rw [map_add, Finsupp.add_apply, Int.cast_add, mul_add]
          map_smul' := fun n e => by
            change q * ((O.basis.repr (n • e) k : ℤ) : ℚ) = n • (q * (O.basis.repr e k : ℚ))
            rw [LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, Int.cast_mul, zsmul_eq_mul]
            ring }
      map_add' := fun q₁ q₂ => by ext e; simp [add_mul]
      map_smul' := fun n q => by
        ext e
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        rw [zsmul_eq_mul, zsmul_eq_mul]
        ring }
  let φ : RatAlg O →ₗ[ℤ] ℚ := TensorProduct.lift f
  have hφ : ∀ e : O.E, φ (toQ O e) = (O.basis.repr e k : ℚ) := by
    intro e
    change TensorProduct.lift f ((1 : ℚ) ⊗ₜ[ℤ] e) = _
    rw [TensorProduct.lift.tmul]
    change (1 : ℚ) * (O.basis.repr e k : ℚ) = _
    exact one_mul _
  have h1 := congr_arg φ hxy
  rw [hφ, hφ] at h1
  exact Int.cast_injective h1

/-- Saturation of `shortLattice O i` inside `O.E`: if `n • x ∈ O_i` (`n > 0`), then `x ∈ O_i`. -/
lemma shortLattice_saturated {g : ℕ} (O : RosatiEndOrder g) (i : ℕ)
    {n : ℕ} (hn : 0 < n) {x : O.E} (hx : (n : ℤ) • x ∈ shortLattice O i) :
    x ∈ shortLattice O i := by
  change toQ O x ∈ shortSubspace O i
  have hx' : toQ O ((n : ℤ) • x) ∈ shortSubspace O i := hx
  have hsmul : toQ O ((n : ℤ) • x) = (n : ℚ) • toQ O x := by
    change (1 : ℚ) ⊗ₜ[ℤ] ((n : ℤ) • x) = (n : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] x)
    rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', zsmul_eq_mul, mul_one]
    simp [TensorProduct.smul_tmul']
  rw [hsmul] at hx'
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  have h2 := (shortSubspace O i).smul_mem (n : ℚ)⁻¹ hx'
  rwa [inv_smul_smul₀ hnQ] at h2

/-- `O.E` is torsion-free (`n • x = 0` with `n > 0` implies `x = 0`). -/
lemma order_zsmul_injective {g : ℕ} (O : RosatiEndOrder g) {n : ℕ} (hn : 0 < n) :
    Function.Injective (fun x : O.E => (n : ℤ) • x) := by
  intro x y hxy
  apply O.basis.repr.injective
  ext k
  have h1 := congr_arg (fun e => O.basis.repr e k) hxy
  rw [LinearEquiv.map_smul, LinearEquiv.map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
    smul_eq_mul, smul_eq_mul] at h1
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (ne_of_gt hn)) h1

/-- `O.E ⧸ shortLattice O i` is torsion-free (`n • w = 0` with `n > 0` implies `w = 0`). -/
lemma quot_shortLattice_zsmul_injective {g : ℕ} (O : RosatiEndOrder g) (i : ℕ)
    {n : ℕ} (hn : 0 < n) :
    Function.Injective (fun w : O.E ⧸ shortLattice O i => (n : ℤ) • w) := by
  intro w₁ w₂ h
  induction w₁ using QuotientAddGroup.induction_on with
  | H x₁ =>
    induction w₂ using QuotientAddGroup.induction_on with
    | H x₂ =>
      change (x₁ : O.E ⧸ shortLattice O i) = (x₂ : O.E ⧸ shortLattice O i)
      rw [QuotientAddGroup.eq]
      have hsub : (n : ℤ) • (-x₁ + x₂) ∈ shortLattice O i := by
        have h0 : QuotientAddGroup.mk' (shortLattice O i) ((n : ℤ) • (-x₁ + x₂)) = 0 := by
          rw [map_zsmul, map_add, map_neg, zsmul_add, zsmul_neg]
          have h' : (n : ℤ) • QuotientAddGroup.mk' (shortLattice O i) x₁ =
              (n : ℤ) • QuotientAddGroup.mk' (shortLattice O i) x₂ := h
          rw [h', neg_add_cancel]
        exact (QuotientAddGroup.eq_zero_iff _).mp h0
      exact shortLattice_saturated O i hn hsub

/-- Every element of `RatAlg O = ℚ ⊗_ℤ O.E` becomes integral (`∈ range (toQ O)`) after
multiplying by a positive natural number. -/
lemma ratAlg_exists_den {g : ℕ} (O : RosatiEndOrder g) (y : RatAlg O) :
    ∃ (d : ℕ) (x : O.E), 0 < d ∧ (d : ℚ) • y = toQ O x := by
  induction y using TensorProduct.inductionOn with
  | tmul q a =>
    refine ⟨q.den, q.num • a, q.pos, ?_⟩
    have hq : (q.den : ℚ) * q = (q.num : ℚ) := Rat.mul_den_eq_num q |> fun h => by
      rw [mul_comm]; exact h
    change (q.den : ℚ) • (q ⊗ₜ[ℤ] a) = (1 : ℚ) ⊗ₜ[ℤ] (q.num • a)
    rw [TensorProduct.smul_tmul', smul_eq_mul, hq, ← TensorProduct.smul_tmul, zsmul_eq_mul, mul_one]
  | add y₁ y₂ hy₁ hy₂ =>
    rcases hy₁ with ⟨d₁, x₁, hd₁, h₁⟩
    rcases hy₂ with ⟨d₂, x₂, hd₂, h₂⟩
    refine ⟨d₁ * d₂, (d₂ : ℤ) • x₁ + (d₁ : ℤ) • x₂, Nat.mul_pos hd₁ hd₂, ?_⟩
    have hcast : ∀ (n : ℕ) (x : O.E), toQ O ((n : ℤ) • x) = (n : ℚ) • toQ O x := by
      intro n x
      change (1 : ℚ) ⊗ₜ[ℤ] ((n : ℤ) • x) = (n : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] x)
      rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', zsmul_eq_mul, mul_one, smul_eq_mul,
        mul_one, Int.cast_natCast]
    rw [map_add, hcast, hcast, ← h₁, ← h₂, Nat.cast_mul, smul_add]
    simp only [smul_smul, mul_comm (d₁ : ℚ) (d₂ : ℚ)]

/-- If `Module.finrank ℚ (shortSubspace O i) = i`, then `shortLattice O i` is a free `ℤ`-module
of rank `i` (i.e., admits a `ℤ`-basis indexed by `Fin i`). -/
lemma shortLattice_exists_basis {g : ℕ} (O : RosatiEndOrder g) (i : ℕ)
    (hdim : Module.finrank ℚ (shortSubspace O i) = i) :
    Nonempty (Module.Basis (Fin i) ℤ (shortLattice O i)) := by
  have : Module.Free ℤ O.E := Module.Free.of_basis O.basis
  have : Module.Finite ℤ O.E := Module.Finite.of_basis O.basis
  let Ssub : Submodule ℤ O.E := (shortLattice O i).toIntSubmodule
  have : Module.Free ℤ Ssub := inferInstance
  have : Module.Finite ℤ Ssub := inferInstance
  let k : ℕ := Module.finrank ℤ Ssub
  let bS : Module.Basis (Fin k) ℤ Ssub :=
    (Module.Free.chooseBasis ℤ Ssub).reindex
      (Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_chooseBasisIndex]))
  -- Show k = i by exhibiting a ℚ-basis of shortSubspace O i indexed by Fin k
  let v : Fin k → shortSubspace O i := fun j => ⟨toQ O (bS j).val, (bS j).property⟩
  have hv_indep : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let D : ℕ := ∏ j : Fin k, (c j).den
    have hD_pos : 0 < D := Finset.prod_pos fun j _ => (c j).pos
    let w : Fin k → ℤ := fun j => (c j).num * ((D / (c j).den : ℕ) : ℤ)
    have hw_cast : ∀ j : Fin k, (w j : ℚ) = (D : ℚ) * c j := by
      intro j
      have hdvd : (c j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      have hden_ne : ((c j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (c j).pos)
      have hmul : ((D / (c j).den : ℕ) : ℚ) * ((c j).den : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hq : ((c j).num : ℚ) / ((c j).den : ℚ) = c j := Rat.num_div_den (c j)
      calc
        (w j : ℚ) = ((c j).num : ℚ) * ((D / (c j).den : ℕ) : ℚ) := by
              simp only [w, Int.cast_mul, Int.cast_natCast]
        _ = ((c j).num : ℚ) * ((D / (c j).den : ℕ) : ℚ) * ((c j).den : ℚ) / ((c j).den : ℚ) := by
              rw [mul_div_cancel_right₀ _ hden_ne]
        _ = (D : ℚ) * (((c j).num : ℚ) / ((c j).den : ℚ)) := by rw [← hmul]; ring
        _ = (D : ℚ) * c j := by rw [hq]
    have hsum0 : toQ O (∑ j : Fin k, w j • (bS j).val) = 0 := by
      have h1 : (D : ℚ) • (∑ j : Fin k, c j • toQ O (bS j).val) = 0 := by
        have hc' : ∑ j : Fin k, c j • toQ O (bS j).val = 0 := by
          have := congr_arg Subtype.val hc
          simpa [v] using this
        rw [hc', smul_zero]
      rw [Finset.smul_sum] at h1
      rw [map_sum]
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, ← hw_cast j]
      change (1 : ℚ) ⊗ₜ[ℤ] (w j • (bS j).val) = (w j : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] (bS j).val)
      rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', zsmul_eq_mul, mul_one, smul_eq_mul,
        mul_one]
    have hE0 : ∑ j : Fin k, w j • bS j = 0 := by
      apply Subtype.ext
      have h : ∑ j : Fin k, w j • (bS j).val = 0 :=
        toQ_injective_sec4 O (hsum0.trans (map_zero (toQ O)).symm)
      simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] using h
    intro j
    have hwj : w j = 0 := by
      have h1 := congr_arg (fun x => bS.repr x j) hE0
      simp only [map_sum, map_zsmul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
        Pi.smul_apply, Module.Basis.repr_self, smul_eq_mul, map_zero, Finsupp.zero_apply] at h1
      rw [Finset.sum_eq_single j] at h1
      · simpa using h1
      · intro l _ hl; simp [Finsupp.single_eq_of_ne hl.symm]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    have hDj : (D : ℚ) * c j = 0 := by rw [← hw_cast j, hwj, Int.cast_zero]
    exact (mul_eq_zero.mp hDj).resolve_left (Nat.cast_ne_zero.mpr (ne_of_gt hD_pos))
  have hv_span : ⊤ ≤ Submodule.span ℚ (Set.range v) := by
    intro y _
    rcases ratAlg_exists_den O y.val with ⟨d, x, hd_pos, hdx⟩
    have hx_mem : x ∈ Ssub := by
      change toQ O x ∈ shortSubspace O i
      rw [← hdx]
      exact (shortSubspace O i).smul_mem (d : ℚ) y.property
    have hx_repr : (⟨x, hx_mem⟩ : Ssub) = ∑ j : Fin k, bS.repr ⟨x, hx_mem⟩ j • bS j :=
      (bS.sum_repr ⟨x, hx_mem⟩).symm
    have hy_eq : y = ∑ j : Fin k, ((bS.repr ⟨x, hx_mem⟩ j : ℚ) / (d : ℚ)) • v j := by
      apply Subtype.ext
      have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd_pos)
      have hx_val : x = ∑ j : Fin k, bS.repr ⟨x, hx_mem⟩ j • (bS j).val := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using congr_arg Subtype.val hx_repr
      have hdx' : (d : ℚ) • y.val = ∑ j : Fin k, (bS.repr ⟨x, hx_mem⟩ j : ℚ) • toQ O (bS j).val := by
        rw [hdx]
        conv_lhs => rw [hx_val]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change (1 : ℚ) ⊗ₜ[ℤ] (bS.repr ⟨x, hx_mem⟩ j • (bS j).val) =
          (bS.repr ⟨x, hx_mem⟩ j : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] (bS j).val)
        rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', zsmul_eq_mul, mul_one, smul_eq_mul,
          mul_one]
      have hinv := congr_arg (fun z => (d : ℚ)⁻¹ • z) hdx'
      rw [inv_smul_smul₀ hd_ne, Finset.smul_sum] at hinv
      rw [hinv]
      simp only [Submodule.coe_sum, SetLike.val_smul, v]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, div_eq_inv_mul]
    rw [hy_eq]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let bQ : Module.Basis (Fin k) ℚ (shortSubspace O i) := Module.Basis.mk hv_indep hv_span
  have hk_eq : k = i := by
    rw [← hdim, Module.finrank_eq_card_basis bQ, Fintype.card_fin]
  exact ⟨bS.reindex (finCongr hk_eq)⟩

/-- For a free `ℤ`-module `M` with basis of size `d` and `m > 0`, the subgroup `m • M` has
index `m ^ d`. -/
lemma index_zsmul_free {M : Type*} [AddCommGroup M] [Module ℤ M] {d : ℕ}
    (b : Module.Basis (Fin d) ℤ M) {m : ℕ} (hm : 0 < m) :
    (AddMonoidHom.range (zsmulAddGroupHom (m : ℤ) : M →+ M)).index = m ^ d := by
  let H : AddSubgroup M := AddMonoidHom.range (zsmulAddGroupHom (m : ℤ) : M →+ M)
  let φ : M →+ (Fin d → ZMod m) :=
    { toFun := fun x j => (b.repr x j : ZMod m)
      map_zero' := by ext j; simp
      map_add' := fun x y => by ext j; simp }
  have hker : φ.ker = H := by
    ext x
    simp only [AddMonoidHom.mem_ker, H, AddMonoidHom.mem_range, zsmulAddGroupHom_apply]
    constructor
    · intro hx
      have hdvd : ∀ j : Fin d, (m : ℤ) ∣ b.repr x j := fun j =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp (congr_fun hx j)
      refine ⟨b.equivFun.symm (fun j => Classical.choose (hdvd j)), ?_⟩
      apply b.repr.injective
      ext j
      change b.repr ((m : ℤ) • b.equivFun.symm (fun l => Classical.choose (hdvd l))) j = b.repr x j
      rw [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hj : b.repr (b.equivFun.symm (fun l => Classical.choose (hdvd l))) j =
          Classical.choose (hdvd j) :=
        congr_fun (b.equivFun.apply_symm_apply _) j
      rw [hj]
      exact (Classical.choose_spec (hdvd j)).symm
    · rintro ⟨y, rfl⟩
      ext j
      change ((b.repr ((m : ℤ) • y) j : ℤ) : ZMod m) = 0
      rw [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast,
        ZMod.natCast_self, zero_mul]
  have hsurj : Function.Surjective φ := by
    intro f
    refine ⟨b.equivFun.symm (fun j => ((f j).val : ℤ)), ?_⟩
    ext j
    have hj : b.repr (b.equivFun.symm (fun l => ((f l).val : ℤ))) j = ((f j).val : ℤ) :=
      congr_fun (b.equivFun.apply_symm_apply _) j
    simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hj, Int.cast_natCast]
    have : NeZero m := ⟨Nat.ne_of_gt hm⟩
    exact ZMod.natCast_zmod_val (f j)
  have heq : (M ⧸ H) ≃+ (Fin d → ZMod m) :=
    (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  rw [AddSubgroup.index, Nat.card_congr heq.toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, ZMod.card]

/-- Index multiplication along a surjective additive group homomorphism `π : G →+ Q`:
for any subgroup `H ≤ G`, `[G : H] = [Q : H.map π] * [π.ker : H.comap π.ker.subtype]`. -/
lemma addSubgroup_index_eq_map_mul_ker {G Q : Type*} [AddCommGroup G] [AddCommGroup Q]
    (π : G →+ Q) (hsurj : Function.Surjective π) (H : AddSubgroup G) :
    H.index = (H.map π).index * (H.comap π.ker.subtype).index := by
  let K : AddSubgroup G := H ⊔ π.ker
  have hHK : H ≤ K := le_sup_left
  have htower : H.index = K.index * (H.addSubgroupOf K).index := by
    have h := AddSubgroup.relIndex_mul_index hHK
    rw [AddSubgroup.relIndex] at h
    exact h.symm |> fun h' => by rw [mul_comm]; exact h'
  -- Step 1: K.index = (H.map π).index via G ⧸ K ≃+ Q ⧸ (H.map π)
  have hK_eq : K = (H.map π).comap π := by
    ext x
    simp only [K, AddSubgroup.mem_sup, AddSubgroup.mem_comap, AddSubgroup.mem_map,
      AddMonoidHom.mem_ker]
    constructor
    · rintro ⟨h, hh, k, hk, rfl⟩
      exact ⟨h, hh, by rw [map_add, hk, add_zero]⟩
    · rintro ⟨h, hh, hπ⟩
      refine ⟨h, hh, x - h, ?_, add_sub_cancel h x⟩
      rw [map_sub, hπ, sub_self]
  have hidx1 : K.index = (H.map π).index := by
    rw [hK_eq]
    exact AddSubgroup.index_comap_of_surjective (H.map π) hsurj
  -- Step 2: (H.addSubgroupOf K).index = (H.comap π.ker.subtype).index via second isomorphism theorem
  have hidx2 : (H.addSubgroupOf K).index = (H.comap π.ker.subtype).index := by
    have heq : (K ⧸ H.addSubgroupOf K) ≃+ (π.ker ⧸ H.comap π.ker.subtype) := by
      let ι : π.ker →+ K ⧸ H.addSubgroupOf K :=
        (QuotientAddGroup.mk' (H.addSubgroupOf K)).comp
          (AddSubgroup.inclusion (le_sup_right : π.ker ≤ K))
      have hι_surj : Function.Surjective ι := by
        intro q
        induction q using QuotientAddGroup.induction_on with
        | H x =>
          rcases AddSubgroup.mem_sup.mp x.property with ⟨h, hh, k, hk, hhk⟩
          refine ⟨⟨k, hk⟩, ?_⟩
          have hkK : k ∈ K := (le_sup_right : π.ker ≤ K) hk
          change ((⟨k, hkK⟩ : K) : K ⧸ H.addSubgroupOf K) = (x : K ⧸ H.addSubgroupOf K)
          rw [QuotientAddGroup.eq]
          change -k + x.val ∈ H
          have : -k + x.val = h := by rw [← hhk]; abel
          rw [this]; exact hh
      have hι_ker : ι.ker = H.comap π.ker.subtype := by
        ext ⟨k, hk⟩
        simp only [ι, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddSubgroup.coe_inclusion,
          QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
          AddSubgroup.mem_comap, AddSubgroup.coe_subtype]
      exact ((QuotientAddGroup.quotientAddEquivOfEq hι_ker.symm).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective ι hι_surj)).symm
    rw [AddSubgroup.index, AddSubgroup.index, Nat.card_congr heq.toEquiv]
  rw [htower, hidx1, hidx2]

/-! ## Lemma 4.2 — Explicit index formula `c_m = [O_i^2 : R_m] / m^i` -/

theorem lemma_4_2_cm_formula_proved {g : ℕ} (_hg : 0 < g) (O : RosatiEndOrder g)
    (i : ℕ) (_hi1 : 1 ≤ i) (_hir : i < O.r)
    (hdim : Module.finrank ℚ (shortSubspace O i) = i)
    (z : O.E) (m : ℕ) (hm : 0 < m) (_hodd : Odd m)
    (W : Matrix (Fin 3) (Fin 3) ℤ) (k : ℤ)
    (hW1 : m = 1 → W = 1)
    (hWdet : W.det = 1)
    (hk : 1 < m → Nat.Coprime k.natAbs m) :
    relCovolume O i (matTm O W z k m) m =
      ((congSubgroupRm O i z m).index : ℚ) / ((m : ℚ) ^ i) := by
  by_cases hm1 : m = 1
  · -- Base case m = 1: T₁ = I, scaledLambda = ⊤, R₁ = ⊤, both sides equal 1
    subst hm1
    have hTm1 : matTm O W z k 1 = 1 := if_pos rfl
    have hL1 : scaledLambda O i 1 1 = ⊤ := by
      ext v
      simp only [scaledLambda, AddSubgroup.mem_mk, Set.mem_setOf_eq, AddSubgroup.mem_top, iff_true]
      refine ⟨fun j => (v j).val, ?_⟩
      simp
    have hR1 : congSubgroupRm O i z 1 = ⊤ := by
      ext ⟨x, y⟩
      simp only [congSubgroupRm, AddSubgroup.mem_mk, Set.mem_setOf_eq, AddSubgroup.mem_top, iff_true]
      exact ⟨⟨y.val - z * x.val, by simp⟩,
        ⟨QuotientAddGroup.mk' (shortLattice O i) ((2 : ℤ) • (O.star z * y.val) - O.star z * z * x.val),
          by simp⟩⟩
    rw [relCovolume, hTm1, hL1, hR1, AddSubgroup.index_top, AddSubgroup.index_top]
    simp
  · -- Case m > 1
    have hm_gt1 : 1 < m := by omega
    have hcop_k : Nat.Coprime k.natAbs m := hk hm_gt1
    have hTm : matTm O W z k m = matToQ O (matIntToE O W * matV O z k) * matRatToQ O (matDm m) :=
      if_neg hm1
    let T0 : Matrix (Fin 3) (Fin 3) (RatAlg O) :=
      matToQ O (matV O z k) * matRatToQ O (matDm m)
    -- Step 1: Left multiplication by W⁻¹ ∈ SL_3(ℤ) preserves index:
    -- (scaledLambda O i (matTm ...) m).index = (scaledLambda O i T0 m).index
    let Winv : Matrix (Fin 3) (Fin 3) ℤ := W.adjugate
    have hWW : W * Winv = 1 := by
      rw [Matrix.mul_adjugate, hWdet, one_smul]
    have hWinvW : Winv * W = 1 := by
      rw [Matrix.adjugate_mul, hWdet, one_smul]
    let actW : (Fin 3 → shortLattice O i) ≃+ (Fin 3 → shortLattice O i) :=
      { toFun := fun v j =>
          ⟨∑ l : Fin 3, W j l • (v l).val,
            AddSubgroup.sum_mem _ fun l _ => AddSubgroup.zsmul_mem _ (v l).property _⟩
        invFun := fun v j =>
          ⟨∑ l : Fin 3, Winv j l • (v l).val,
            AddSubgroup.sum_mem _ fun l _ => AddSubgroup.zsmul_mem _ (v l).property _⟩
        map_add' := fun u v => by
          ext j
          simp only [Pi.add_apply, AddSubgroup.coe_add, zsmul_add, Finset.sum_add_distrib]
        left_inv := fun v => by
          ext j
          change ∑ l : Fin 3, Winv j l • (∑ s : Fin 3, W l s • (v s).val) = (v j).val
          simp_rw [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          have hsum : ∀ s : Fin 3, ∑ l : Fin 3, (Winv j l * W l s) • (v s).val =
              ((Winv * W) j s) • (v s).val := fun s => by
            rw [Matrix.mul_apply, Finset.sum_smul]
          simp_rw [hsum, hWinvW]
          rw [Finset.sum_eq_single j]
          · simp
          · intro s _ hs; simp [Matrix.one_apply_ne (Ne.symm hs)]
          · intro hj; exact (hj (Finset.mem_univ j)).elim
        right_inv := fun v => by
          ext j
          change ∑ l : Fin 3, W j l • (∑ s : Fin 3, Winv l s • (v s).val) = (v j).val
          simp_rw [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          have hsum : ∀ s : Fin 3, ∑ l : Fin 3, (W j l * Winv l s) • (v s).val =
              ((W * Winv) j s) • (v s).val := fun s => by
            rw [Matrix.mul_apply, Finset.sum_smul]
          simp_rw [hsum, hWW]
          rw [Finset.sum_eq_single j]
          · simp
          · intro s _ hs; simp [Matrix.one_apply_ne (Ne.symm hs)]
          · intro hj; exact (hj (Finset.mem_univ j)).elim }
    have hactW_map : (scaledLambda O i T0 m).map actW.toAddMonoidHom =
        scaledLambda O i (matTm O W z k m) m := by
      have hWQ : ∀ v : Fin 3 → shortLattice O i,
          (fun j => toQ O (actW v j).val) =
          (matToQ O (matIntToE O W)).mulVec (fun j => toQ O (v j).val) := by
        intro v; ext j
        simp only [actW, AddEquiv.coe_mk, Equiv.coe_fn_mk, map_sum, map_zsmul,
          Matrix.mulVec, dotProduct, matToQ, matIntToE, RingHom.mapMatrix_apply, Matrix.map_apply,
          Int.coe_castRingHom]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_intCast, zsmul_eq_mul]
      ext u
      simp only [AddSubgroup.mem_map, AddEquiv.toAddMonoidHom_eq_coe, AddEquiv.coe_toAddMonoidHom]
      constructor
      · rintro ⟨v, ⟨e, he⟩, rfl⟩
        refine ⟨e, ?_⟩
        change (m : ℚ) • ((matTm O W z k m).mulVec (fun j => toQ O (e j))) =
          fun j => toQ O (actW v j).val
        rw [hTm, map_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul, he,
          ← hWQ v]
      · rintro ⟨e, he⟩
        refine ⟨actW.symm u, ⟨e, ?_⟩, actW.apply_symm_apply u⟩
        have h1 : (fun j => toQ O (actW (actW.symm u) j).val) = (fun j => toQ O (u j).val) := by
          rw [actW.apply_symm_apply]
        rw [hWQ] at h1
        change (m : ℚ) • ((matTm O W z k m).mulVec (fun j => toQ O (e j))) =
          fun j => toQ O (u j).val at he
        rw [hTm, map_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul] at he
        have hWinvQ : matToQ O (matIntToE O Winv) * matToQ O (matIntToE O W) = 1 := by
          rw [← map_mul, ← map_mul, hWinvW, map_one, map_one]
        have h2 := congr_arg (matToQ O (matIntToE O Winv)).mulVec (he.trans h1.symm)
        simpa only [Matrix.mulVec_mulVec, hWinvQ, Matrix.one_mulVec] using h2
    have hidx_W : (scaledLambda O i (matTm O W z k m) m).index = (scaledLambda O i T0 m).index := by
      rw [← hactW_map]
      exact AddSubgroup.index_map_equiv (scaledLambda O i T0 m) actW
    -- Step 2: Explicit characterization of scaledLambda O i T0 m
    let V := matV O z k
    let Vinv : Matrix (Fin 3) (Fin 3) O.E :=
      ![![1, 0, 0], ![-z, 1, 0], ![k • (O.star z * z), -(2 * k) • O.star z, 1]]
    have hVVinv : V * Vinv = 1 := by
      ext a b
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases a <;> fin_cases b <;>
        (simp [V, Vinv, matV, zsmul_eq_mul]; try noncomm_ring)
    have hVinvV : Vinv * V = 1 := by
      ext a b
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases a <;> fin_cases b <;>
        (simp [V, Vinv, matV, zsmul_eq_mul]; try noncomm_ring)
    have hmQ_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
    have hmem_T0 : ∀ v : Fin 3 → shortLattice O i,
        v ∈ scaledLambda O i T0 m ↔
          (∃ e₁ : O.E, (v 1).val - z * (v 0).val = (m : ℤ) • e₁) ∧
          (∃ e₂ : O.E, (v 2).val - k • ((2 : ℤ) • (O.star z * (v 1).val) - O.star z * z * (v 0).val) =
            ((m ^ 2 : ℕ) : ℤ) • e₂) := by
      intro v
      have htoQ_smul : ∀ (n : ℕ) (x : O.E), toQ O ((n : ℤ) • x) = (n : ℚ) • toQ O x := by
        intro n x
        change (1 : ℚ) ⊗ₜ[ℤ] ((n : ℤ) • x) = (n : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] x)
        rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', zsmul_eq_mul, mul_one,
          smul_eq_mul, mul_one, Int.cast_natCast]
      have htoQ_mul_rat : ∀ (q : ℚ) (x : O.E),
          Algebra.TensorProduct.includeLeftRingHom q * toQ O x = q • toQ O x := by
        intro q x
        change (q ⊗ₜ[ℤ] (1 : O.E)) * ((1 : ℚ) ⊗ₜ[ℤ] x) = q • ((1 : ℚ) ⊗ₜ[ℤ] x)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, TensorProduct.smul_tmul',
          smul_eq_mul, mul_one]
      have hdm_mul : ∀ (e : Fin 3 → O.E),
          (m : ℚ) • ((matRatToQ O (matDm m)).mulVec (fun j => toQ O (e j))) =
          ![toQ O (e 0), (m : ℚ) • toQ O (e 1), ((m ^ 2 : ℕ) : ℚ) • toQ O (e 2)] := by
        intro e; ext j
        have hrow : ((matRatToQ O (matDm m)).mulVec (fun l => toQ O (e l))) j =
            Algebra.TensorProduct.includeLeftRingHom (![(m : ℚ)⁻¹, 1, (m : ℚ)] j) * toQ O (e j) := by
          simp only [Matrix.mulVec, dotProduct, matRatToQ, matDm, RingHom.mapMatrix_apply,
            Matrix.map_apply, Matrix.diagonal_apply]
          rw [Finset.sum_eq_single j]
          · simp
          · intro l _ hl; simp [hl.symm]
          · intro hj; exact (hj (Finset.mem_univ j)).elim
        simp only [Pi.smul_apply, hrow, htoQ_mul_rat]
        fin_cases j
        · simp [smul_smul, mul_inv_cancel₀ hmQ_ne]
        · simp
        · simp [smul_smul, Nat.cast_pow, sq]
      -- Vinv *ᵥ v entries in O.E
      have hVinv_v0 : (Vinv.mulVec (fun j => (v j).val)) 0 = (v 0).val := by
        simp [Vinv, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have hVinv_v1 : (Vinv.mulVec (fun j => (v j).val)) 1 = (v 1).val - z * (v 0).val := by
        simp [Vinv, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg, add_comm]
      have hVinv_v2 : (Vinv.mulVec (fun j => (v j).val)) 2 =
          (v 2).val - k • ((2 : ℤ) • (O.star z * (v 1).val) - O.star z * z * (v 0).val) := by
        simp [Vinv, Matrix.mulVec, dotProduct, Fin.sum_univ_three, zsmul_eq_mul]
        noncomm_ring
      have htoQ_Vinv : (matToQ O Vinv).mulVec (fun j => toQ O (v j).val) =
          fun j => toQ O ((Vinv.mulVec (fun l => (v l).val)) j) := by
        ext j
        simp [matToQ, Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_add, map_mul]
      constructor
      · rintro ⟨e, he⟩
        have hstep : (m : ℚ) • ((matRatToQ O (matDm m)).mulVec (fun j => toQ O (e j))) =
            (matToQ O Vinv).mulVec (fun j => toQ O (v j).val) := by
          have h1 := congr_arg (matToQ O Vinv).mulVec he
          simp only [T0, Matrix.mulVec_smul, Matrix.mulVec_mulVec] at h1
          have hV1 : matToQ O Vinv * matToQ O V = 1 := by
            rw [← map_mul, hVinvV, map_one]
          rw [← Matrix.mul_assoc, hV1, Matrix.one_mul] at h1
          exact h1
        rw [hdm_mul, htoQ_Vinv] at hstep
        constructor
        · refine ⟨e 1, ?_⟩
          apply toQ_injective_sec4 O
          have h1 := congr_fun hstep 1
          change (m : ℚ) • toQ O (e 1) = toQ O ((Vinv.mulVec (fun l => (v l).val)) 1) at h1
          rw [← hVinv_v1, ← h1, htoQ_smul]
        · refine ⟨e 2, ?_⟩
          apply toQ_injective_sec4 O
          have h2 := congr_fun hstep 2
          change ((m ^ 2 : ℕ) : ℚ) • toQ O (e 2) = toQ O ((Vinv.mulVec (fun l => (v l).val)) 2) at h2
          rw [← hVinv_v2, ← h2, htoQ_smul]
      · rintro ⟨⟨e₁, he₁⟩, ⟨e₂, he₂⟩⟩
        let e : Fin 3 → O.E := ![(v 0).val, e₁, e₂]
        refine ⟨e, ?_⟩
        have hstep : (m : ℚ) • ((matRatToQ O (matDm m)).mulVec (fun j => toQ O (e j))) =
            (matToQ O Vinv).mulVec (fun j => toQ O (v j).val) := by
          rw [hdm_mul, htoQ_Vinv]
          ext j; fin_cases j
          · change toQ O (v 0).val = toQ O ((Vinv.mulVec (fun l => (v l).val)) 0)
            rw [hVinv_v0]
          · change (m : ℚ) • toQ O e₁ = toQ O ((Vinv.mulVec (fun l => (v l).val)) 1)
            rw [hVinv_v1, he₁, htoQ_smul]
          · change ((m ^ 2 : ℕ) : ℚ) • toQ O e₂ = toQ O ((Vinv.mulVec (fun l => (v l).val)) 2)
            rw [hVinv_v2, he₂, htoQ_smul]
        have h1 := congr_arg (matToQ O V).mulVec hstep
        simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec] at h1
        have hV2 : matToQ O V * matToQ O Vinv = 1 := by
          rw [← map_mul, hVVinv, map_one]
        rw [hV2, Matrix.one_mulVec] at h1
        simpa only [T0, Matrix.mulVec_mulVec] using h1
    -- Step 3: Project π₁₂ : O_i^3 →+ O_i^2, compute map = R_m and ker ∩ Λ̃ = m^2 O_i
    let π₁₂ : (Fin 3 → shortLattice O i) →+ (shortLattice O i × shortLattice O i) :=
      { toFun := fun v => (v 0, v 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hπ_surj : Function.Surjective π₁₂ := fun ⟨x, y⟩ =>
      ⟨![x, y, 0], rfl⟩
    have hmap_eq : (scaledLambda O i T0 m).map π₁₂ = congSubgroupRm O i z m := by
      -- Since gcd(|k|, m) = 1, k is invertible mod m^2
      have hcop_m2 : Nat.Coprime k.natAbs (m ^ 2) := hcop_k.pow_right 2
      have hbez : ∃ a b : ℤ, k * a + ((m ^ 2 : ℕ) : ℤ) * b = 1 := by
        have h := Int.gcd_eq_gcd_ab k ((m ^ 2 : ℕ) : ℤ)
        have hgcd1 : Int.gcd k ((m ^ 2 : ℕ) : ℤ) = 1 := by
          simpa [Int.gcd] using hcop_m2
        rw [hgcd1] at h
        exact ⟨Int.gcdA k ((m ^ 2 : ℕ) : ℤ), Int.gcdB k ((m ^ 2 : ℕ) : ℤ), h.symm⟩
      rcases hbez with ⟨kInv, kB, hkBez⟩
      ext ⟨x, y⟩
      simp only [AddSubgroup.mem_map, congSubgroupRm, AddSubgroup.mem_mk, Set.mem_setOf_eq]
      constructor
      · rintro ⟨v, hv, hπv⟩
        have hv0 : v 0 = x := congr_arg Prod.fst hπv
        have hv1 : v 1 = y := congr_arg Prod.snd hπv
        rcases (hmem_T0 v).mp hv with ⟨⟨e₁, he₁⟩, ⟨e₂, he₂⟩⟩
        rw [hv0, hv1] at he₁ he₂
        refine ⟨⟨e₁, he₁⟩, ?_⟩
        -- q_O(k • t) = -q_O(m^2 • e₂) ∈ m^2 (E / O_i), multiply by kInv
        let t : O.E := (2 : ℤ) • (O.star z * y.val) - O.star z * z * x.val
        have hkt : k • t = (v 2).val - ((m ^ 2 : ℕ) : ℤ) • e₂ := by
          have : (v 2).val - k • t = ((m ^ 2 : ℕ) : ℤ) • e₂ := he₂
          exact eq_sub_of_add_eq (eq_add_of_sub_eq' this).symm
        refine ⟨QuotientAddGroup.mk' (shortLattice O i) (kB • t - kInv • e₂), ?_⟩
        have h1 : t = kInv • (v 2).val + ((m ^ 2 : ℕ) : ℤ) • (kB • t - kInv • e₂) := by
          have hscale : (k * kInv + ((m ^ 2 : ℕ) : ℤ) * kB) • t = t := by
            rw [hkBez, one_zsmul]
          calc
            t = (k * kInv + ((m ^ 2 : ℕ) : ℤ) * kB) • t := hscale.symm
            _ = kInv • (k • t) + ((m ^ 2 : ℕ) : ℤ) • (kB • t) := by
                  rw [add_zsmul, mul_comm k kInv, mul_zsmul, mul_zsmul]
            _ = kInv • ((v 2).val - ((m ^ 2 : ℕ) : ℤ) • e₂) + ((m ^ 2 : ℕ) : ℤ) • (kB • t) := by
                  rw [hkt]
            _ = kInv • (v 2).val + ((m ^ 2 : ℕ) : ℤ) • (kB • t - kInv • e₂) := by
                  simp only [zsmul_sub, ← mul_zsmul, mul_comm kInv ((m ^ 2 : ℕ) : ℤ)]
                  abel
        conv_lhs => rw [show (2 : ℤ) • (O.star z * y.val) - O.star z * z * x.val = t from rfl, h1]
        rw [map_add, map_zsmul, map_zsmul]
        have hv2_zero : QuotientAddGroup.mk' (shortLattice O i) (v 2).val = 0 :=
          (QuotientAddGroup.eq_zero_iff _).mpr (v 2).property
        rw [hv2_zero, smul_zero, zero_add]
      · rintro ⟨⟨e₁, he₁⟩, ⟨w, hw⟩⟩
        induction w using QuotientAddGroup.induction_on with
        | H u =>
          let t : O.E := (2 : ℤ) • (O.star z * y.val) - O.star z * z * x.val
          have hmemO : t - ((m ^ 2 : ℕ) : ℤ) • u ∈ shortLattice O i := by
            have h0 : QuotientAddGroup.mk' (shortLattice O i) (t - ((m ^ 2 : ℕ) : ℤ) • u) = 0 := by
              rw [map_sub, map_zsmul]
              exact sub_eq_zero.mpr hw
            exact (QuotientAddGroup.eq_zero_iff _).mp h0
          let h : shortLattice O i := ⟨k • (t - ((m ^ 2 : ℕ) : ℤ) • u),
            AddSubgroup.zsmul_mem _ hmemO k⟩
          refine ⟨![x, y, h], (hmem_T0 ![x, y, h]).mpr ?_, rfl⟩
          refine ⟨⟨e₁, he₁⟩, ⟨-(k • u), ?_⟩⟩
          change k • (t - ((m ^ 2 : ℕ) : ℤ) • u) - k • t = ((m ^ 2 : ℕ) : ℤ) • (-(k • u))
          rw [zsmul_sub, sub_sub_cancel_left, zsmul_neg, ← mul_zsmul, mul_comm k, mul_zsmul]
    -- Compute (scaledLambda O i T0 m).comap π₁₂.ker.subtype index = m^(2*i)
    rcases shortLattice_exists_basis O i hdim with ⟨bO⟩
    have hker_idx : ((scaledLambda O i T0 m).comap π₁₂.ker.subtype).index = m ^ (2 * i) := by
      let eKer : shortLattice O i ≃+ π₁₂.ker :=
        { toFun := fun h => ⟨![0, 0, h], rfl⟩
          invFun := fun v => v.val 2
          map_add' := fun h₁ h₂ => by
            ext j; fin_cases j <;> simp
          left_inv := fun _ => rfl
          right_inv := fun ⟨v, hv⟩ => by
            apply Subtype.ext; ext j
            have hv0 : v 0 = 0 := congr_arg Prod.fst hv
            have hv1 : v 1 = 0 := congr_arg Prod.snd hv
            fin_cases j
            · exact congr_arg Subtype.val hv0.symm
            · exact congr_arg Subtype.val hv1.symm
            · rfl }
      have hcomap_eq : ((scaledLambda O i T0 m).comap π₁₂.ker.subtype).comap eKer.toAddMonoidHom =
          AddMonoidHom.range (zsmulAddGroupHom ((m ^ 2 : ℕ) : ℤ) : shortLattice O i →+ shortLattice O i) := by
        ext h
        have heKer : (eKer h).val = ![0, 0, h] := rfl
        change (eKer h).val ∈ scaledLambda O i T0 m ↔
          h ∈ AddMonoidHom.range (zsmulAddGroupHom ((m ^ 2 : ℕ) : ℤ) : shortLattice O i →+ shortLattice O i)
        rw [heKer, hmem_T0, AddMonoidHom.mem_range]
        constructor
        · rintro ⟨_, ⟨e₂, he₂⟩⟩
          have he₂' : h.val = ((m ^ 2 : ℕ) : ℤ) • e₂ := by
            simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons, ZeroMemClass.coe_zero,
              mul_zero, smul_zero, sub_zero] using he₂
          have he₂_mem : e₂ ∈ shortLattice O i :=
            shortLattice_saturated O i (pow_pos hm 2) (he₂' ▸ h.property)
          exact ⟨⟨e₂, he₂_mem⟩, Subtype.ext he₂'.symm⟩
        · rintro ⟨h', hh'⟩
          refine ⟨⟨0, by simp⟩, ⟨h'.val, ?_⟩⟩
          have hval : h.val = ((m ^ 2 : ℕ) : ℤ) • h'.val := by
            have := congr_arg Subtype.val hh'.symm
            simpa only [zsmulAddGroupHom_apply, AddSubgroup.coe_zsmul] using this
          simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons, ZeroMemClass.coe_zero,
            mul_zero, smul_zero, sub_zero] using hval
      have h1 : ((scaledLambda O i T0 m).comap π₁₂.ker.subtype).index =
          (((scaledLambda O i T0 m).comap π₁₂.ker.subtype).comap eKer.toAddMonoidHom).index :=
        (AddSubgroup.index_comap_of_surjective _ eKer.surjective).symm
      rw [h1, hcomap_eq, index_zsmul_free bO (pow_pos hm 2), ← pow_mul]
    -- Combine via index tower and divide by m^(3i)
    have htotal : (scaledLambda O i (matTm O W z k m) m).index =
        (congSubgroupRm O i z m).index * m ^ (2 * i) := by
      rw [hidx_W, addSubgroup_index_eq_map_mul_ker π₁₂ hπ_surj, hmap_eq, hker_idx]
    rw [relCovolume, htotal, Nat.cast_mul, Nat.cast_pow]
    have hpow3 : (m : ℚ) ^ (3 * i) = (m : ℚ) ^ i * (m : ℚ) ^ (2 * i) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow3]
    have hm2i_ne : (m : ℚ) ^ (2 * i) ≠ 0 := pow_ne_zero _ hmQ_ne
    rw [mul_div_mul_right _ _ hm2i_ne]

/-! ## Lemma 4.3 — Strict `p`-adic valuation growth and multiplicativity -/

/-- For any odd `m ≥ 1`, `m^2 • O_i^2 ≤ R_m`. -/
private lemma zsmul_sq_le_congSubgroupRm {g : ℕ} (O : RosatiEndOrder g) (i : ℕ) (z : O.E) (m : ℕ) :
    AddMonoidHom.range (zsmulAddGroupHom ((m ^ 2 : ℕ) : ℤ) :
      (shortLattice O i × shortLattice O i) →+ (shortLattice O i × shortLattice O i)) ≤
    congSubgroupRm O i z m := by
  rintro ⟨x, y⟩ ⟨⟨x₀, y₀⟩, hxy⟩
  have hx : x.val = ((m ^ 2 : ℕ) : ℤ) • x₀.val := by
    simpa using congr_arg (fun p : shortLattice O i × shortLattice O i => p.1.val) hxy.symm
  have hy : y.val = ((m ^ 2 : ℕ) : ℤ) • y₀.val := by
    simpa using congr_arg (fun p : shortLattice O i × shortLattice O i => p.2.val) hxy.symm
  refine ⟨⟨(m : ℤ) • (y₀.val - z * x₀.val), ?_⟩,
    ⟨QuotientAddGroup.mk' (shortLattice O i) ((2 : ℤ) • (O.star z * y₀.val) - O.star z * z * x₀.val), ?_⟩⟩
  · rw [hx, hy, mul_smul_comm, ← zsmul_sub, ← mul_zsmul, Nat.cast_pow, sq]
  · rw [hx, hy, mul_smul_comm, mul_smul_comm, ← mul_zsmul, mul_comm (2 : ℤ), mul_zsmul, ← zsmul_sub,
      map_zsmul]

/-- For `m > 0`, `[O_i^2 : R_m]` divides `m ^ (4 * i)` (in particular is nonzero). -/
private lemma congSubgroupRm_index_dvd {g : ℕ} (O : RosatiEndOrder g) (i : ℕ)
    (hdim : Module.finrank ℚ (shortSubspace O i) = i) (z : O.E) {m : ℕ} (hm : 0 < m) :
    (congSubgroupRm O i z m).index ∣ m ^ (4 * i) := by
  rcases shortLattice_exists_basis O i hdim with ⟨bO⟩
  let bO2 : Module.Basis (Fin (2 * i)) ℤ (shortLattice O i × shortLattice O i) :=
    (bO.prod bO).reindex (finSumFinEquiv.trans (finCongr (by omega)))
  have hle := zsmul_sq_le_congSubgroupRm O i z m
  have hdvd := AddSubgroup.index_dvd_of_le hle
  rw [index_zsmul_free bO2 (pow_pos hm 2), ← pow_mul] at hdvd
  have hexp : 2 * (2 * i) = 4 * i := by ring
  rwa [hexp] at hdvd

/-- Coprime index multiplicativity: if `[G : A]` and `[G : B]` are coprime and positive,
then `[G : A ⊓ B] = [G : A] * [G : B]`. -/
private lemma addSubgroup_index_inf_of_coprime {G : Type*} [AddCommGroup G]
    (A B : AddSubgroup G) (hcop : Nat.Coprime A.index B.index)
    (hA : A.index ≠ 0) (hB : B.index ≠ 0) :
    (A ⊓ B).index = A.index * B.index := by
  have hle : (A ⊓ B).index ≤ A.index * B.index := AddSubgroup.index_inf_le
  have hdvdA : A.index ∣ (A ⊓ B).index := AddSubgroup.index_dvd_of_le inf_le_left
  have hdvdB : B.index ∣ (A ⊓ B).index := AddSubgroup.index_dvd_of_le inf_le_right
  have hdvd : A.index * B.index ∣ (A ⊓ B).index := hcop.mul_dvd_of_dvd_of_dvd hdvdA hdvdB
  have hpos : 0 < (A ⊓ B).index := by
    have hne : (A ⊓ B).index ≠ 0 := by
      intro h0
      have hinf := AddSubgroup.index_ne_zero_iff_finite.mp hA
      have hinfB := AddSubgroup.index_ne_zero_iff_finite.mp hB
      let f : G ⧸ (A ⊓ B) → (G ⧸ A) × (G ⧸ B) :=
        QuotientAddGroup.lift (A ⊓ B)
          ((QuotientAddGroup.mk' A).prod (QuotientAddGroup.mk' B)) (by
            rintro x ⟨hxA, hxB⟩
            apply Prod.ext
            · exact (QuotientAddGroup.eq_zero_iff _).mpr hxA
            · exact (QuotientAddGroup.eq_zero_iff _).mpr hxB)
      have hf_inj : Function.Injective f := by
        intro q₁ q₂ hq
        induction q₁ using QuotientAddGroup.induction_on with
        | H x₁ =>
          induction q₂ using QuotientAddGroup.induction_on with
          | H x₂ =>
            change (x₁ : G ⧸ (A ⊓ B)) = (x₂ : G ⧸ (A ⊓ B))
            rw [QuotientAddGroup.eq]
            have h1 : (x₁ : G ⧸ A) = (x₂ : G ⧸ A) := congr_arg Prod.fst hq
            have h2 : (x₁ : G ⧸ B) = (x₂ : G ⧸ B) := congr_arg Prod.snd hq
            exact ⟨QuotientAddGroup.eq.mp h1, QuotientAddGroup.eq.mp h2⟩
      have : Finite (G ⧸ (A ⊓ B)) := Finite.of_injective f hf_inj
      exact (AddSubgroup.index_ne_zero_iff_finite.mpr this) h0
    exact Nat.pos_of_ne_zero hne
  exact Nat.le_antisymm hle (Nat.le_of_dvd hpos hdvd)

/-- Lemma 4.3 (Strict `p`-adic growth and multiplicativity). -/
theorem lemma_4_3_valuation_growth_proved {g : ℕ} (O : RosatiEndOrder g)
    (i : ℕ) (_hi1 : 1 ≤ i) (_hir : i < O.r)
    (hdim : Module.finrank ℚ (shortSubspace O i) = i)
    (h1 : (1 : O.E) ∈ shortLattice O i)
    (z : O.E) (hz : IsPrimitiveMod O i z) :
    let c : ℕ → ℚ := fun m => ((congSubgroupRm O i z m).index : ℚ) / ((m : ℚ) ^ i)
    (∀ (p : ℕ), p.Prime → p ≠ 2 →
      padicValRat p (c 1) = 0 ∧
      ∀ e : ℕ, padicValRat p (c (p ^ e)) < padicValRat p (c (p ^ (e + 1)))) ∧
    (∀ m n : ℕ, 0 < m → 0 < n → Odd m → Odd n → Nat.Coprime m n →
      c (m * n) = c m * c n) ∧
    (∀ m n : ℕ, 0 < m → 0 < n → Odd m → Odd n → c m = c n → m = n) := by
  intro c
  rcases shortLattice_exists_basis O i hdim with ⟨bO⟩
  -- Part 1: Strict p-adic growth for odd prime p
  have hPart1 : ∀ (p : ℕ), p.Prime → p ≠ 2 →
      padicValRat p (c 1) = 0 ∧
      ∀ e : ℕ, padicValRat p (c (p ^ e)) < padicValRat p (c (p ^ (e + 1))) := by
    intro p hp _hp2
    haveI : Fact p.Prime := ⟨hp⟩
    have hR1 : congSubgroupRm O i z 1 = ⊤ := by
      ext ⟨x, y⟩
      simp only [congSubgroupRm, AddSubgroup.mem_mk, Set.mem_setOf_eq, AddSubgroup.mem_top, iff_true]
      exact ⟨⟨y.val - z * x.val, by simp⟩,
        ⟨QuotientAddGroup.mk' (shortLattice O i) ((2 : ℤ) • (O.star z * y.val) - O.star z * z * x.val),
          by simp⟩⟩
    have hc1 : c 1 = 1 := by simp [c, hR1, AddSubgroup.index_top]
    refine ⟨by rw [hc1, padicValRat.one], fun e => ?_⟩
    -- Define L₀ = (ℤ · 1) × O_i ⊆ O_i × O_i (free of rank i + 1)
    let oneO : shortLattice O i := ⟨1, h1⟩
    let φL0 : (ℤ × shortLattice O i) →+ (shortLattice O i × shortLattice O i) :=
      { toFun := fun p => (p.1 • oneO, p.2)
        map_zero' := by simp
        map_add' := fun a b => by ext <;> simp [add_zsmul] }
    have hφL0_inj : Function.Injective φL0 := by
      intro ⟨a₁, y₁⟩ ⟨a₂, y₂⟩ hEq
      have ha : a₁ • (1 : O.E) = a₂ • (1 : O.E) :=
        congr_arg (fun p : shortLattice O i × shortLattice O i => p.1.val) hEq
      have hy : y₁ = y₂ := congr_arg Prod.snd hEq
      have ha_eq : a₁ = a₂ := by
        have h1 : (a₁ - a₂) • (1 : O.E) = 0 := by rw [sub_zsmul, ha, add_neg_cancel]
        by_contra hne
        have hpos : 0 < (a₁ - a₂).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
        have hmul0 : ((a₁ - a₂).natAbs : ℤ) • (1 : O.E) = 0 := by
          rcases Int.natAbs_eq (a₁ - a₂) with h | h
          · rw [← h]; exact h1
          · have h2 : -((a₁ - a₂) • (1 : O.E)) = 0 := by rw [h1, neg_zero]
            have h3 : (-(a₁ - a₂)) • (1 : O.E) = 0 := by rw [neg_zsmul]; exact h2
            have h4 : (((a₁ - a₂).natAbs : ℤ)) = -(a₁ - a₂) := by omega
            rwa [h4]
        have h10 : (1 : O.E) = 0 := order_zsmul_injective O hpos (by simpa using hmul0)
        have hne10 : (1 : O.E) ≠ 0 := by
          intro h0
          have htriv : ∀ x : O.E, x = 0 := fun x => by rw [← one_mul x, h0, zero_mul]
          have hb0 := O.basis.ne_zero ⟨0, O.hr_pos⟩
          exact hb0 (htriv _)
        exact hne10 h10
      exact Prod.ext ha_eq hy
    -- Pull R(e) and R(e+1) back to ℤ × O_i via φL0
    let Re : AddSubgroup (shortLattice O i × shortLattice O i) := congSubgroupRm O i z (p ^ e)
    let Re1 : AddSubgroup (shortLattice O i × shortLattice O i) := congSubgroupRm O i z (p ^ (e + 1))
    have hRe1_le_Re : Re1 ≤ Re := by
      rintro ⟨x, y⟩ ⟨⟨e₁, he₁⟩, ⟨w, hw⟩⟩
      refine ⟨⟨(p : ℤ) • e₁, ?_⟩, ⟨((p ^ 2 : ℕ) : ℤ) • w, ?_⟩⟩
      · rw [he₁, ← mul_zsmul, pow_succ, Nat.cast_mul]
      · rw [hw, ← mul_zsmul]
        congr 1
        have hexp : (p ^ (e + 1)) ^ 2 = (p ^ e) ^ 2 * p ^ 2 := by rw [pow_succ]; ring
        rw [hexp, Nat.cast_mul]
    let He : AddSubgroup (ℤ × shortLattice O i) := Re.comap φL0
    let He1 : AddSubgroup (ℤ × shortLattice O i) := Re1.comap φL0
    have hHe1_le_pHe : He1 ≤ (AddMonoidHom.range (zsmulAddGroupHom (p : ℤ) : He →+ He)).map He.subtype := by
      rintro ⟨a, y⟩ ⟨⟨e₁, he₁⟩, ⟨w, hw⟩⟩
      -- Step A: y - a • z ∈ p^(e+1) E ⊆ p E ⇒ p ∣ a and p ∣ y in O_i
      have hmodp : ∃ e₀ : O.E, y.val - z * (a • (1 : O.E)) = (p : ℤ) • e₀ := by
        refine ⟨((p ^ e : ℕ) : ℤ) • e₁, ?_⟩
        rw [← mul_zsmul, mul_comm (p : ℤ), ← Nat.cast_mul, ← pow_succ]
        exact he₁
      rcases hmodp with ⟨e₀, he₀⟩
      have hpa : (p : ℤ) ∣ a := by
        by_contra hndvd
        have hcop_a : Nat.Coprime a.natAbs p :=
          ((hp.coprime_iff_not_dvd).mpr (fun hd => hndvd (Int.natCast_dvd.mpr hd))).symm
        have hbez : ∃ u v : ℤ, a * u + (p : ℤ) * v = 1 := by
          have h := Int.gcd_eq_gcd_ab a (p : ℤ)
          have hgcd1 : Int.gcd a (p : ℤ) = 1 := by simpa [Int.gcd] using hcop_a
          rw [hgcd1] at h
          exact ⟨Int.gcdA a (p : ℤ), Int.gcdB a (p : ℤ), h.symm⟩
        rcases hbez with ⟨u, v, huv⟩
        have haz : y.val - a • z = (p : ℤ) • e₀ := by
          simpa only [mul_smul_comm, mul_one] using he₀
        have hz_eq : z = u • y.val + (p : ℤ) • (v • z - u • e₀) := by
          have h1 : (a * u + (p : ℤ) * v) • z = z := by rw [huv, one_zsmul]
          calc
            z = (a * u + (p : ℤ) * v) • z := h1.symm
            _ = u • (a • z) + (p : ℤ) • (v • z) := by
                  rw [add_zsmul, mul_comm a u, mul_zsmul, mul_zsmul]
            _ = u • (y.val - (p : ℤ) • e₀) + (p : ℤ) • (v • z) := by
                  have : a • z = y.val - (p : ℤ) • e₀ := eq_sub_of_add_eq (eq_add_of_sub_eq' haz).symm
                  rw [this]
            _ = u • y.val + (p : ℤ) • (v • z - u • e₀) := by
                  simp only [zsmul_sub, ← mul_zsmul, mul_comm u (p : ℤ)]; abel
        exact hz p hp (u • y.val) (AddSubgroup.zsmul_mem _ y.property u) (v • z - u • e₀) hz_eq
      rcases hpa with ⟨a', rfl⟩
      have hy_div : ∃ y' : O.E, y.val = (p : ℤ) • y' := by
        refine ⟨a' • z + e₀, ?_⟩
        have haz : y.val - ((p : ℤ) * a') • z = (p : ℤ) • e₀ := by
          simpa only [mul_smul_comm, mul_one] using he₀
        rw [zsmul_add, ← mul_zsmul]
        exact eq_add_of_sub_eq' haz
      rcases hy_div with ⟨y', hy'⟩
      have hy'_mem : y' ∈ shortLattice O i :=
        shortLattice_saturated O i hp.pos (hy' ▸ y.property)
      let y'O : shortLattice O i := ⟨y', hy'_mem⟩
      -- Step B: Divide both congruences of R(e+1) by p to show (a', y'O) ∈ He
      have hmem_He : (a', y'O) ∈ He := by
        constructor
        · refine ⟨e₁, ?_⟩
          apply order_zsmul_injective O hp.pos
          change (p : ℤ) • (y' - z * (a' • (1 : O.E))) = (p : ℤ) • (((p ^ e : ℕ) : ℤ) • e₁)
          have hL : (p : ℤ) • (y' - z * (a' • (1 : O.E))) = y.val - z * (((p : ℤ) * a') • (1 : O.E)) := by
            rw [zsmul_sub, ← hy', mul_smul_comm, mul_smul_comm, ← mul_zsmul]
          have hR : (p : ℤ) • (((p ^ e : ℕ) : ℤ) • e₁) = ((p ^ (e + 1) : ℕ) : ℤ) • e₁ := by
            rw [← mul_zsmul, mul_comm (p : ℤ), ← Nat.cast_mul, ← pow_succ]
          rw [hL, hR]
          exact he₁
        · refine ⟨(p : ℤ) • w, ?_⟩
          apply quot_shortLattice_zsmul_injective O i hp.pos
          change (p : ℤ) • QuotientAddGroup.mk' (shortLattice O i)
              ((2 : ℤ) • (O.star z * y') - O.star z * z * (a' • (1 : O.E))) =
              (p : ℤ) • ((((p ^ e) ^ 2 : ℕ) : ℤ) • ((p : ℤ) • w))
          have hL : (p : ℤ) • QuotientAddGroup.mk' (shortLattice O i)
              ((2 : ℤ) • (O.star z * y') - O.star z * z * (a' • (1 : O.E))) =
              QuotientAddGroup.mk' (shortLattice O i)
              ((2 : ℤ) • (O.star z * y.val) - O.star z * z * (((p : ℤ) * a') • (1 : O.E))) := by
            rw [← map_zsmul]
            congr 1
            rw [zsmul_sub, ← mul_zsmul, mul_comm (p : ℤ) 2, mul_zsmul, ← mul_smul_comm, ← hy',
              mul_smul_comm, mul_smul_comm, ← mul_zsmul]
          have hR : (p : ℤ) • ((((p ^ e) ^ 2 : ℕ) : ℤ) • ((p : ℤ) • w)) =
              ((((p ^ (e + 1)) ^ 2 : ℕ) : ℤ) • w) := by
            rw [← mul_zsmul, ← mul_zsmul]
            congr 1
            have hexp : (p ^ (e + 1)) ^ 2 = p * ((p ^ e) ^ 2 * p) := by
              rw [pow_succ]; ring
            rw [hexp]
            push_cast
            ring
          rw [hL, hR]
          exact hw
      refine ⟨(p : ℤ) • ⟨(a', y'O), hmem_He⟩, ⟨⟨(a', y'O), hmem_He⟩, rfl⟩, ?_⟩
      change (p : ℤ) • (a', y'O) = ((p : ℤ) * a', y)
      apply Prod.ext
      · simp
      · apply Subtype.ext; exact hy'.symm
    -- Compute [He : p • He] = p ^ (i + 1) since He is a finite-index subgroup of ℤ × O_i (rank i + 1)
    have hHe_rank : Nonempty (Module.Basis (Fin (i + 1)) ℤ He) := by
      let bL0 : Module.Basis (Fin (i + 1)) ℤ (ℤ × shortLattice O i) :=
        ((Module.Basis.singleton (Fin 1) ℤ).prod bO).reindex
          (finSumFinEquiv.trans (finCongr (by omega)))
      have : Module.Free ℤ (ℤ × shortLattice O i) := Module.Free.of_basis bL0
      have : Module.Finite ℤ (ℤ × shortLattice O i) := Module.Finite.of_basis bL0
      let HeSub : Submodule ℤ (ℤ × shortLattice O i) := He.toIntSubmodule
      have : Module.Free ℤ HeSub := inferInstance
      have : Module.Finite ℤ HeSub := inferInstance
      -- Since p^(2e) • (ℤ × O_i) ≤ He, finrank ℤ HeSub = finrank ℤ (ℤ × O_i) = i + 1
      have hfin_eq : Module.finrank ℤ HeSub = i + 1 := by
        have hle1 : Module.finrank ℤ HeSub ≤ i + 1 := by
          have := Submodule.finrank_le HeSub
          rwa [Module.finrank_eq_card_basis bL0, Fintype.card_fin] at this
        have hle2 : i + 1 ≤ Module.finrank ℤ HeSub := by
          have hp2e_le : ∀ x : ℤ × shortLattice O i, (((p ^ e) ^ 2 : ℕ) : ℤ) • x ∈ He := by
            intro x
            have hmem := zsmul_sq_le_congSubgroupRm O i z (p ^ e) ⟨φL0 x, rfl⟩
            change φL0 ((((p ^ e) ^ 2 : ℕ) : ℤ) • x) ∈ Re
            rwa [map_zsmul]
          let inj : (ℤ × shortLattice O i) →ₗ[ℤ] HeSub :=
            { toFun := fun x => ⟨(((p ^ e) ^ 2 : ℕ) : ℤ) • x, hp2e_le x⟩
              map_add' := fun x y => by ext <;> simp [zsmul_add]
              map_smul' := fun c x => by
                apply Subtype.ext
                apply Prod.ext
                · change (((p ^ e) ^ 2 : ℕ) : ℤ) * (c * x.1) = c * ((((p ^ e) ^ 2 : ℕ) : ℤ) * x.1)
                  ring
                · apply Subtype.ext
                  change ((((p ^ e) ^ 2 : ℕ) : ℤ) • (c • x.2.val)) =
                    (c • ((((p ^ e) ^ 2 : ℕ) : ℤ) • x.2.val))
                  rw [← mul_zsmul, mul_comm, mul_zsmul] }
          have hinj : Function.Injective inj := by
            intro ⟨a₁, y₁⟩ ⟨a₂, y₂⟩ hEq
            have ha := congr_arg (fun p : HeSub => p.val.1) hEq
            have hy := congr_arg (fun p : HeSub => p.val.2.val) hEq
            have hpos : 0 < (p ^ e) ^ 2 := pow_pos (pow_pos hp.pos e) 2
            have ha' : a₁ = a₂ :=
              mul_left_cancel₀ (Int.natCast_ne_zero.mpr (ne_of_gt hpos)) (by simpa [inj] using ha)
            have hy' : y₁ = y₂ := Subtype.ext (order_zsmul_injective O hpos (by simpa [inj] using hy))
            exact Prod.ext ha' hy'
          have h := LinearMap.finrank_le_finrank_of_injective hinj
          rwa [Module.finrank_eq_card_basis bL0, Fintype.card_fin] at h
        omega
      let bHe : Module.Basis (Fin (i + 1)) ℤ HeSub :=
        (Module.Free.chooseBasis ℤ HeSub).reindex
          (Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_chooseBasisIndex, hfin_eq]))
      exact ⟨bHe⟩
    rcases hHe_rank with ⟨bHe⟩
    -- [Re : Re1] ≥ [He : He1] ≥ [He : p • He] = p ^ (i + 1)
    have hHe_ge : p ^ (i + 1) ≤ (He1.addSubgroupOf He).index := by
      have hpHe_idx : (AddMonoidHom.range (zsmulAddGroupHom (p : ℤ) : He →+ He)).index =
          p ^ (i + 1) := index_zsmul_free bHe hp.pos
      have hsub_le : He1.addSubgroupOf He ≤ AddMonoidHom.range (zsmulAddGroupHom (p : ℤ) : He →+ He) := by
        intro x hx
        have hx' := hHe1_le_pHe hx
        rcases hx' with ⟨y, hy, hyx⟩
        have : y = x := Subtype.ext hyx
        rwa [← this]
      have hdvd : (AddMonoidHom.range (zsmulAddGroupHom (p : ℤ) : He →+ He)).index ∣
          (He1.addSubgroupOf He).index := AddSubgroup.index_dvd_of_le hsub_le
      have hpos : 0 < (He1.addSubgroupOf He).index := by
        have hRe1_fin : Re1.index ≠ 0 := by
          have hd := congSubgroupRm_index_dvd O i hdim z (pow_pos hp.pos (e + 1))
          exact fun h0 => by
            rw [h0, zero_dvd_iff] at hd
            exact (pow_ne_zero _ (pow_ne_zero _ hp.ne_zero)) hd
        have : Finite ((shortLattice O i × shortLattice O i) ⧸ Re1) :=
          AddSubgroup.index_ne_zero_iff_finite.mp hRe1_fin
        let incl : He ⧸ He1.addSubgroupOf He → (shortLattice O i × shortLattice O i) ⧸ Re1 :=
          QuotientAddGroup.lift (He1.addSubgroupOf He)
            ((QuotientAddGroup.mk' Re1).comp (φL0.comp He.subtype)) (fun x hx =>
              (QuotientAddGroup.eq_zero_iff _).mpr hx)
        have hincl_inj : Function.Injective incl := by
          intro q₁ q₂ hq
          induction q₁ using QuotientAddGroup.induction_on with
          | H x₁ =>
            induction q₂ using QuotientAddGroup.induction_on with
            | H x₂ =>
              change (x₁ : He ⧸ He1.addSubgroupOf He) = (x₂ : He ⧸ He1.addSubgroupOf He)
              rw [QuotientAddGroup.eq]
              have hq' : (φL0 x₁.val : (shortLattice O i × shortLattice O i) ⧸ Re1) =
                  (φL0 x₂.val : (shortLattice O i × shortLattice O i) ⧸ Re1) := hq
              have hmem := QuotientAddGroup.eq.mp hq'
              change φL0 (-x₁.val + x₂.val) ∈ Re1
              rw [map_add, map_neg]
              exact hmem
        have : Finite (He ⧸ He1.addSubgroupOf He) := Finite.of_injective incl hincl_inj
        exact Nat.pos_of_ne_zero (AddSubgroup.index_ne_zero_iff_finite.mpr this)
      rw [← hpHe_idx]
      exact Nat.le_of_dvd hpos hdvd
    have hRe_ge : p ^ (i + 1) ≤ (Re1.addSubgroupOf Re).index := by
      let ι : He ⧸ He1.addSubgroupOf He → Re ⧸ Re1.addSubgroupOf Re :=
        QuotientAddGroup.lift (He1.addSubgroupOf He)
          ((QuotientAddGroup.mk' (Re1.addSubgroupOf Re)).comp
            { toFun := fun x => ⟨φL0 x.val, x.property⟩
              map_zero' := Subtype.ext (map_zero φL0)
              map_add' := fun a b => Subtype.ext (map_add φL0 a.val b.val) })
          (fun x hx => (QuotientAddGroup.eq_zero_iff _).mpr hx)
      have hι_inj : Function.Injective ι := by
        intro q₁ q₂ hq
        induction q₁ using QuotientAddGroup.induction_on with
        | H x₁ =>
          induction q₂ using QuotientAddGroup.induction_on with
          | H x₂ =>
            change (x₁ : He ⧸ He1.addSubgroupOf He) = (x₂ : He ⧸ He1.addSubgroupOf He)
            rw [QuotientAddGroup.eq]
            have hq' : ((⟨φL0 x₁.val, x₁.property⟩ : Re) : Re ⧸ Re1.addSubgroupOf Re) =
                ((⟨φL0 x₂.val, x₂.property⟩ : Re) : Re ⧸ Re1.addSubgroupOf Re) := hq
            have hmem := QuotientAddGroup.eq.mp hq'
            change φL0 (-x₁.val + x₂.val) ∈ Re1
            rw [map_add, map_neg]
            exact hmem
      have hRe1_fin : Re1.index ≠ 0 := by
        have hd := congSubgroupRm_index_dvd O i hdim z (pow_pos hp.pos (e + 1))
        exact fun h0 => by
          rw [h0, zero_dvd_iff] at hd
          exact (pow_ne_zero _ (pow_ne_zero _ hp.ne_zero)) hd
      have hsub_fin : (Re1.addSubgroupOf Re).index ≠ 0 := by
        have hmul := AddSubgroup.relIndex_mul_index hRe1_le_Re
        rw [AddSubgroup.relIndex] at hmul
        intro h0; rw [h0, zero_mul] at hmul; exact hRe1_fin hmul.symm
      have : Finite (Re ⧸ Re1.addSubgroupOf Re) := AddSubgroup.index_ne_zero_iff_finite.mp hsub_fin
      exact le_trans hHe_ge (Nat.card_le_card_of_injective ι hι_inj)
    have hmul_idx : (Re1.addSubgroupOf Re).index * Re.index = Re1.index := by
      have h := AddSubgroup.relIndex_mul_index hRe1_le_Re
      rwa [AddSubgroup.relIndex] at h
    have hdvd_Re : Re.index ∣ p ^ (e * (4 * i)) := by
      have h := congSubgroupRm_index_dvd O i hdim z (pow_pos hp.pos e)
      rwa [← pow_mul] at h
    have hdvd_Re1 : Re1.index ∣ p ^ ((e + 1) * (4 * i)) := by
      have h := congSubgroupRm_index_dvd O i hdim z (pow_pos hp.pos (e + 1))
      rwa [← pow_mul] at h
    rcases (Nat.dvd_prime_pow hp).mp hdvd_Re with ⟨a, _, ha_eq⟩
    rcases (Nat.dvd_prime_pow hp).mp hdvd_Re1 with ⟨b, _, hb_eq⟩
    have hstep_dvd : (Re1.addSubgroupOf Re).index ∣ p ^ b := by
      rw [← hb_eq]; exact ⟨Re.index, hmul_idx.symm⟩
    rcases (Nat.dvd_prime_pow hp).mp hstep_dvd with ⟨s, _, hs_eq⟩
    have hs_ge : i + 1 ≤ s := by
      rw [hs_eq] at hRe_ge
      exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hRe_ge
    have hab : s + a = b := by
      have hpow : p ^ (s + a) = p ^ b := by
        rw [pow_add, ← hs_eq, ← ha_eq, hmul_idx, hb_eq]
      exact Nat.pow_right_injective hp.two_le hpow
    have hval_pe : ∀ (k r : ℕ), (congSubgroupRm O i z (p ^ k)).index = p ^ r →
        padicValRat p (c (p ^ k)) = (r : ℤ) - ((k * i : ℕ) : ℤ) := by
      intro k r hr
      have hnum : (congSubgroupRm O i z (p ^ k)).index = p ^ r := hr
      have hcq : c (p ^ k) = ((p ^ r : ℕ) : ℚ) / ((p ^ (k * i) : ℕ) : ℚ) := by
        simp only [c, hnum, Nat.cast_pow, pow_mul]
      rw [hcq, padicValRat.div (Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero))
        (Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)),
        padicValRat.of_nat, padicValRat.of_nat,
        padicValNat.prime_pow r, padicValNat.prime_pow (k * i)]
    rw [hval_pe e a ha_eq, hval_pe (e + 1) b hb_eq]
    have hexp : ((e + 1) * i : ℕ) = e * i + i := by ring
    omega
  -- Part 2: Coprime multiplicativity c(m * n) = c(m) * c(n)
  have hPart2 : ∀ m n : ℕ, 0 < m → 0 < n → Odd m → Odd n → Nat.Coprime m n →
      c (m * n) = c m * c n := by
    intro m n hm hn _ _ hcop
    have hcop2 : Nat.Coprime (m ^ 2) (n ^ 2) := (hcop.pow_left 2).pow_right 2
    -- R_{mn} = R_m ⊓ R_n
    have hRmn : congSubgroupRm O i z (m * n) = congSubgroupRm O i z m ⊓ congSubgroupRm O i z n := by
      ext ⟨x, y⟩
      simp only [congSubgroupRm, AddSubgroup.mem_mk, Set.mem_setOf_eq, AddSubgroup.mem_inf]
      constructor
      · rintro ⟨⟨e, he⟩, ⟨w, hw⟩⟩
        refine ⟨⟨⟨(n : ℤ) • e, ?_⟩, ⟨((n ^ 2 : ℕ) : ℤ) • w, ?_⟩⟩,
                ⟨⟨(m : ℤ) • e, ?_⟩, ⟨((m ^ 2 : ℕ) : ℤ) • w, ?_⟩⟩⟩
        · rw [he, ← mul_zsmul, Nat.cast_mul]
        · rw [hw, ← mul_zsmul, mul_pow, Nat.cast_mul]
        · rw [he, ← mul_zsmul, mul_comm (n : ℤ), Nat.cast_mul]
        · rw [hw, ← mul_zsmul, mul_comm ((n ^ 2 : ℕ) : ℤ), mul_pow, Nat.cast_mul]
      · rintro ⟨⟨⟨em, hem⟩, ⟨wm, hwm⟩⟩, ⟨⟨en, hen⟩, ⟨wn, hwn⟩⟩⟩
        dsimp only at hem hen hwm hwn
        have hbez1 : ∃ u v : ℤ, (m : ℤ) * u + (n : ℤ) * v = 1 := by
          have h := Int.gcd_eq_gcd_ab (m : ℤ) (n : ℤ)
          have hgcd1 : Int.gcd (m : ℤ) (n : ℤ) = 1 := by simpa [Int.gcd] using hcop
          rw [hgcd1] at h
          exact ⟨Int.gcdA (m : ℤ) (n : ℤ), Int.gcdB (m : ℤ) (n : ℤ), h.symm⟩
        have hbez2 : ∃ u v : ℤ, ((m ^ 2 : ℕ) : ℤ) * u + ((n ^ 2 : ℕ) : ℤ) * v = 1 := by
          have h := Int.gcd_eq_gcd_ab ((m ^ 2 : ℕ) : ℤ) ((n ^ 2 : ℕ) : ℤ)
          have hgcd1 : Int.gcd ((m ^ 2 : ℕ) : ℤ) ((n ^ 2 : ℕ) : ℤ) = 1 := by
            simpa [Int.gcd] using hcop2
          rw [hgcd1] at h
          exact ⟨Int.gcdA _ _, Int.gcdB _ _, h.symm⟩
        rcases hbez1 with ⟨u₁, v₁, huv₁⟩
        rcases hbez2 with ⟨u₂, v₂, huv₂⟩
        constructor
        · refine ⟨u₁ • en + v₁ • em, ?_⟩
          have h1 : ((m : ℤ) * u₁ + (n : ℤ) * v₁) • (y.val - z * x.val) = y.val - z * x.val := by
            rw [huv₁, one_zsmul]
          calc
            y.val - z * x.val = ((m : ℤ) * u₁) • (y.val - z * x.val) +
                ((n : ℤ) * v₁) • (y.val - z * x.val) := by rw [← add_zsmul, h1]
            _ = ((m : ℤ) * u₁) • ((n : ℤ) • en) + ((n : ℤ) * v₁) • ((m : ℤ) • em) := by
                  rw [← hen, ← hem]
            _ = ((m * n : ℕ) : ℤ) • (u₁ • en + v₁ • em) := by
                  rw [zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, Nat.cast_mul]
                  congr 1 <;> congr 1 <;> ring
        · refine ⟨u₂ • wn + v₂ • wm, ?_⟩
          let t := QuotientAddGroup.mk' (shortLattice O i)
            ((2 : ℤ) • (O.star z * y.val) - O.star z * z * x.val)
          have h1 : (((m ^ 2 : ℕ) : ℤ) * u₂ + ((n ^ 2 : ℕ) : ℤ) * v₂) • t = t := by
            rw [huv₂, one_zsmul]
          calc
            t = (((m ^ 2 : ℕ) : ℤ) * u₂) • t + (((n ^ 2 : ℕ) : ℤ) * v₂) • t := by
                  rw [← add_zsmul, h1]
            _ = (((m ^ 2 : ℕ) : ℤ) * u₂) • (((n ^ 2 : ℕ) : ℤ) • wn) +
                (((n ^ 2 : ℕ) : ℤ) * v₂) • (((m ^ 2 : ℕ) : ℤ) • wm) := by
                  congr 1
                  · exact congr_arg _ hwn
                  · exact congr_arg _ hwm
            _ = (((m * n) ^ 2 : ℕ) : ℤ) • (u₂ • wn + v₂ • wm) := by
                  rw [zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, mul_pow,
                    Nat.cast_mul]
                  congr 1 <;> congr 1 <;> ring
    have hdvd_m := congSubgroupRm_index_dvd O i hdim z hm
    have hdvd_n := congSubgroupRm_index_dvd O i hdim z hn
    have hcop_idx : Nat.Coprime (congSubgroupRm O i z m).index (congSubgroupRm O i z n).index :=
      ((hcop.pow_left (4 * i)).pow_right (4 * i)).coprime_dvd_left hdvd_m |>.coprime_dvd_right hdvd_n
    have hm_ne : (congSubgroupRm O i z m).index ≠ 0 := fun h0 => by
      rw [h0, zero_dvd_iff] at hdvd_m; exact pow_ne_zero _ (ne_of_gt hm) hdvd_m
    have hn_ne : (congSubgroupRm O i z n).index ≠ 0 := fun h0 => by
      rw [h0, zero_dvd_iff] at hdvd_n; exact pow_ne_zero _ (ne_of_gt hn) hdvd_n
    have hidx_mul : (congSubgroupRm O i z (m * n)).index =
        (congSubgroupRm O i z m).index * (congSubgroupRm O i z n).index := by
      rw [hRmn]
      exact addSubgroup_index_inf_of_coprime _ _ hcop_idx hm_ne hn_ne
    simp only [c, hidx_mul, Nat.cast_mul, mul_pow]
    rw [mul_div_mul_comm]
  -- Part 3: Injectivity c m = c n → m = n for odd m, n ≥ 1
  have hPart3 : ∀ m n : ℕ, 0 < m → 0 < n → Odd m → Odd n → c m = c n → m = n := by
    intro m n hm hn hmodd hnodd hcmn
    apply Nat.eq_of_factorization_eq (ne_of_gt hm) (ne_of_gt hn)
    intro p
    by_cases hp : p.Prime
    · by_cases hp2 : p = 2
      · subst hp2
        have hm2 : ¬ (2 ∣ m) := by rcases hmodd with ⟨k, rfl⟩; omega
        have hn2 : ¬ (2 ∣ n) := by rcases hnodd with ⟨k, rfl⟩; omega
        rw [Nat.factorization_eq_zero_of_not_dvd hm2, Nat.factorization_eq_zero_of_not_dvd hn2]
      · haveI : Fact p.Prime := ⟨hp⟩
        -- For any odd k > 0, padicValRat p (c k) = padicValRat p (c (p ^ (k.factorization p)))
        have hval_eq : ∀ k : ℕ, 0 < k → Odd k →
            padicValRat p (c k) = padicValRat p (c (p ^ (k.factorization p))) := by
          intro k hk hkodd
          let e := k.factorization p
          have hpe_dvd : p ^ e ∣ k := Nat.ordProj_dvd k p
          let k' := k / p ^ e
          have hk_eq : k = p ^ e * k' := (Nat.mul_div_cancel' hpe_dvd).symm
          have hk'_pos : 0 < k' := Nat.div_pos (Nat.le_of_dvd hk hpe_dvd) (pow_pos hp.pos e)
          have hndvd : ¬ (p ∣ k') := by
            intro hpk'
            have hpe1 : p ^ (e + 1) ∣ k := by
              rcases hpk' with ⟨t, ht⟩
              refine ⟨t, ?_⟩
              rw [hk_eq, ht, pow_succ]; ring
            have hle := (hp.pow_dvd_iff_le_factorization (ne_of_gt hk)).mp hpe1
            omega
          have hcop_pk' : Nat.Coprime (p ^ e) k' :=
            (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
          have hp_odd : Odd p := hp.odd_of_ne_two hp2
          have hpe_odd : Odd (p ^ e) := hp_odd.pow
          have hk'_odd : Odd k' := by
            rcases Nat.even_or_odd k' with ⟨t, ht⟩ | hodd
            · exfalso
              have heven : Even k := ⟨p ^ e * t, by rw [hk_eq, ht]; ring⟩
              exact (Nat.not_even_iff_odd.mpr hkodd) heven
            · exact hodd
          have hcmul := hPart2 (p ^ e) k' (pow_pos hp.pos e) hk'_pos hpe_odd hk'_odd hcop_pk'
          rw [← hk_eq] at hcmul
          -- Show c(p^e) ≠ 0, c(k') ≠ 0, and padicValRat p (c k') = 0
          have hc_ne0 : ∀ r : ℕ, 0 < r → c r ≠ 0 := by
            intro r hr
            have hd := congSubgroupRm_index_dvd O i hdim z hr
            have hidx_ne : (congSubgroupRm O i z r).index ≠ 0 := fun h0 => by
              rw [h0, zero_dvd_iff] at hd; exact pow_ne_zero _ (ne_of_gt hr) hd
            exact div_ne_zero (Nat.cast_ne_zero.mpr hidx_ne)
              (pow_ne_zero _ (Nat.cast_ne_zero.mpr (ne_of_gt hr)))
          have hval_k' : padicValRat p (c k') = 0 := by
            have hd := congSubgroupRm_index_dvd O i hdim z hk'_pos
            have hndvd_idx : ¬ (p ∣ (congSubgroupRm O i z k').index) := fun hpd =>
              hndvd (hp.dvd_of_dvd_pow (dvd_trans hpd hd))
            have hidx_ne : (congSubgroupRm O i z k').index ≠ 0 := fun h0 => by
              rw [h0, zero_dvd_iff] at hd; exact pow_ne_zero _ (ne_of_gt hk'_pos) hd
            rw [show c k' = ((congSubgroupRm O i z k').index : ℚ) / ((k' ^ i : ℕ) : ℚ) by
              simp [c]]
            rw [padicValRat.div (Nat.cast_ne_zero.mpr hidx_ne)
              (Nat.cast_ne_zero.mpr (pow_ne_zero _ (ne_of_gt hk'_pos)))]
            rw [padicValRat.of_nat, padicValRat.of_nat,
              padicValNat.eq_zero_of_not_dvd hndvd_idx,
              padicValNat.eq_zero_of_not_dvd (fun hpd => hndvd (hp.dvd_of_dvd_pow hpd))]
            simp
          rw [hcmul, padicValRat.mul (hc_ne0 _ (pow_pos hp.pos e)) (hc_ne0 _ hk'_pos), hval_k',
            add_zero]
        have hstrict : StrictMono (fun e => padicValRat p (c (p ^ e))) :=
          strictMono_nat_of_lt_succ (hPart1 p hp hp2).2
        apply hstrict.injective
        change padicValRat p (c (p ^ m.factorization p)) = padicValRat p (c (p ^ n.factorization p))
        rw [← hval_eq m hm hmodd, ← hval_eq n hn hnodd, hcmn]
    · rw [Nat.factorization_eq_zero_of_not_prime m hp, Nat.factorization_eq_zero_of_not_prime n hp]
  exact ⟨hPart1, hPart2, hPart3⟩

end ColemanCube
