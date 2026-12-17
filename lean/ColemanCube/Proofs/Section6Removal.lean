/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ColemanCube.Defs.ArithmeticGeom
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

/-!
# Section 6 — Orthogonal Trace Splitting and Proof of Theorem 1.2

Proves:
1. `orthogonal_trace_splitting_dvd_proved`: pure-Mathlib orthogonal direct sum decomposition
   `R = im(Φ) ⊕ ker(Φ)` for `Φ(x) = e x e` (`e^2 = e`), yielding `δ(A) ∣ δ(R)` and `δ(A) ≤ δ(R)`.
2. `theorem_1_2_coleman_proved`: Theorem 1.2 deduced from Proposition 5.4, Zarhin's trick
   (`[Zar23, Thm 1.1(ii)]`), orthogonal trace splitting, and `[OSZ21, Prop. 3.2 & Thm 3.4]`.
-/

open scoped Matrix

namespace ColemanCube

/-- Two `ℤ`-bases of a free finite-rank `ℤ`-module produce Gram matrices for the same bilinear
pairing whose determinants have identical absolute values. -/
private lemma gram_det_natAbs_eq_of_basis {M : Type*} [AddCommGroup M] [Module ℤ M]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (b₁ : Module.Basis ι₁ ℤ M) (b₂ : Module.Basis ι₂ ℤ M)
    (B : M →ₗ[ℤ] M →ₗ[ℤ] ℤ) :
    (Matrix.of fun i j => B (b₁ i) (b₁ j)).det.natAbs =
      (Matrix.of fun i j => B (b₂ i) (b₂ j)).det.natAbs := by
  let e : ι₁ ≃ ι₂ := b₁.indexEquiv b₂
  let b₂' : Module.Basis ι₁ ℤ M := b₂.reindex e.symm
  have hreindex :
      (Matrix.of fun i j => B (b₂' i) (b₂' j)).det =
        (Matrix.of fun i j => B (b₂ i) (b₂ j)).det := by
    have hsub :
        (Matrix.of fun i j => B (b₂' i) (b₂' j)) =
          Matrix.reindex e.symm e.symm (Matrix.of fun i j => B (b₂ i) (b₂ j)) := by
      ext i j
      simp [b₂', Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [hsub, Matrix.det_reindex_self]
  rw [← hreindex]
  let P : Matrix ι₁ ι₁ ℤ := b₂'.toMatrix b₁
  let Q : Matrix ι₁ ι₁ ℤ := b₁.toMatrix b₂'
  have hPQ : P * Q = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b₂' b₁
  have hdetP : P.det * Q.det = 1 := by
    rw [← Matrix.det_mul, hPQ, Matrix.det_one]
  have hdetP_abs : P.det.natAbs = 1 := by
    have h1 : (P.det * Q.det).natAbs = 1 := by rw [hdetP]; rfl
    rw [Int.natAbs_mul] at h1
    exact Nat.eq_one_of_mul_eq_one_right h1
  have hcong :
      (Matrix.of fun i j => B (b₁ i) (b₁ j)) =
        Pᵀ * (Matrix.of fun i j => B (b₂' i) (b₂' j)) * P := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    have hi := (b₂'.sum_repr (b₁ i)).symm
    have hj := (b₂'.sum_repr (b₁ j)).symm
    have hP : ∀ k m, P k m = b₂'.repr (b₁ m) k := fun k m => by
      simp [P, Module.Basis.toMatrix_apply]
    conv_lhs => rw [hi]
    rw [map_sum, LinearMap.sum_apply]
    conv_lhs =>
      arg 2
      ext k
      rw [hj, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [B.map_smul, LinearMap.smul_apply, (B (b₂' k)).map_smul, smul_eq_mul, smul_eq_mul,
      hP k i, hP l j]
    ring
  rw [hcong, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Int.natAbs_mul, Int.natAbs_mul,
    hdetP_abs]
  ring

/-- Pure-algebra orthogonal trace splitting (Section 6): for an idempotent `e ∈ R` identifying
`A` with `e R e` via a non-unital ring embedding `ι : A.E →ₙ+* R.E` preserving the cyclic
nondegenerate trace pairing, `δ(A) ∣ δ(R)` and `δ(A) ≤ δ(R)`. -/
theorem orthogonal_trace_splitting_dvd_proved (A R : IntegralTraceOrder)
    (e : R.E) (he : e * e = e)
    (ι : A.E →ₙ+* R.E) (hι_inj : Function.Injective ι)
    (hι_range : ∀ x : R.E, (∃ u : A.E, ι u = x) ↔ e * x * e = x)
    (hι_tr : ∀ u v : A.E, R.trInt (ι u * ι v) = A.trInt (u * v)) :
    A.discriminant ∣ R.discriminant ∧ A.discriminant ≤ R.discriminant := by
  -- Bilinear trace pairing on R
  have htr_zsmul : ∀ (n : ℤ) (x : R.E), R.trInt (n • x) = n * R.trInt x := by
    let f : R.E →+ ℤ :=
      { toFun := R.trInt
        map_zero' := by
          have h := R.tr_add 0 0
          simp only [add_zero] at h
          omega
        map_add' := R.tr_add }
    intro n x
    simpa [f] using map_zsmul f n x
  let B : R.E →ₗ[ℤ] R.E →ₗ[ℤ] ℤ :=
    { toFun := fun x =>
        { toFun := fun y => R.trInt (x * y)
          map_add' := fun y₁ y₂ => by rw [mul_add, R.tr_add]
          map_smul' := fun n y => by
            simp only [RingHom.id_apply, smul_eq_mul, mul_smul_comm]
            exact htr_zsmul n (x * y) }
      map_add' := fun x₁ x₂ => by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_mul, R.tr_add]
      map_smul' := fun n x => by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          smul_mul_assoc]
        exact htr_zsmul n (x * y) }
  -- Idempotent `ℤ`-linear operator Φ(x) = e x e
  let Φ : R.E →ₗ[ℤ] R.E :=
    { toFun := fun x => e * x * e
      map_add' := fun x y => by rw [mul_add, add_mul]
      map_smul' := fun n x => by
        simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc] }
  have hΦ_idem : ∀ x : R.E, Φ (Φ x) = Φ x := by
    intro x
    change e * (e * x * e) * e = e * x * e
    calc
      e * (e * x * e) * e = (e * e) * x * (e * e) := by simp only [mul_assoc]
      _ = e * x * e := by rw [he]
  have hΦ_adj : ∀ x y : R.E, B (Φ x) y = B x (Φ y) := by
    intro x y
    change R.trInt (e * x * e * y) = R.trInt (x * (e * y * e))
    calc
      R.trInt (e * x * e * y) = R.trInt (e * (x * e * y)) := by simp only [mul_assoc]
      _ = R.trInt ((x * e * y) * e) := R.tr_mul_comm e (x * e * y)
      _ = R.trInt (x * (e * y * e)) := by simp only [mul_assoc]
  -- `ker(Φ)` is a submodule of the finite free `ℤ`-module `R.E`, hence finite and free
  have : Module.Free ℤ R.E := Module.Free.of_basis R.basis
  have : Module.Finite ℤ R.E := Module.Finite.of_basis R.basis
  let K := LinearMap.ker Φ
  have : Module.Free ℤ K := inferInstance
  have : Module.Finite ℤ K := inferInstance
  let k : ℕ := Module.finrank ℤ K
  let bK : Module.Basis (Fin k) ℤ K :=
    (Module.Free.chooseBasis ℤ K).reindex
      (Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_chooseBasisIndex]))
  have hι_mem : ∀ u : A.E, Φ (ι u) = ι u := fun u => (hι_range (ι u)).mp ⟨u, rfl⟩
  have hι_zsmul : ∀ (c : ℤ) (u : A.E), ι (c • u) = c • ι u := fun c u =>
    map_zsmul ι.toAddMonoidHom c u
  let toProd : R.E →ₗ[ℤ] (Fin A.r ⊕ Fin k → ℤ) :=
    { toFun := fun x s =>
        match s with
        | Sum.inl i => A.basis.repr (Classical.choose ((hι_range (Φ x)).mpr (hΦ_idem x))) i
        | Sum.inr j => bK.repr ⟨x - Φ x, by
            change Φ (x - Φ x) = 0
            rw [map_sub, hΦ_idem, sub_self]⟩ j
      map_add' := fun x y => by
        ext s
        cases s with
        | inl i =>
          have hchoose :
              Classical.choose ((hι_range (Φ (x + y))).mpr (hΦ_idem (x + y))) =
              Classical.choose ((hι_range (Φ x)).mpr (hΦ_idem x)) +
              Classical.choose ((hι_range (Φ y)).mpr (hΦ_idem y)) := by
            apply hι_inj
            calc
              ι (Classical.choose ((hι_range (Φ (x + y))).mpr (hΦ_idem (x + y))))
                = Φ (x + y) := Classical.choose_spec ((hι_range (Φ (x + y))).mpr (hΦ_idem (x + y)))
              _ = Φ x + Φ y := map_add Φ x y
              _ = ι (Classical.choose ((hι_range (Φ x)).mpr (hΦ_idem x))) +
                  ι (Classical.choose ((hι_range (Φ y)).mpr (hΦ_idem y))) := by
                  rw [Classical.choose_spec ((hι_range (Φ x)).mpr (hΦ_idem x)),
                    Classical.choose_spec ((hι_range (Φ y)).mpr (hΦ_idem y))]
              _ = ι (Classical.choose ((hι_range (Φ x)).mpr (hΦ_idem x)) +
                  Classical.choose ((hι_range (Φ y)).mpr (hΦ_idem y))) := (map_add ι _ _).symm
          simp only [Pi.add_apply]
          rw [hchoose, map_add, Finsupp.add_apply]
        | inr j =>
          have hsub : (⟨x + y - Φ (x + y), by
              change Φ (x + y - Φ (x + y)) = 0
              rw [map_sub, hΦ_idem, sub_self]⟩ : K) =
              ⟨x - Φ x, by change Φ (x - Φ x) = 0; rw [map_sub, hΦ_idem, sub_self]⟩ +
              ⟨y - Φ y, by change Φ (y - Φ y) = 0; rw [map_sub, hΦ_idem, sub_self]⟩ := by
            ext
            simp only [Submodule.coe_add, map_add]
            abel
          simp only [Pi.add_apply]
          rw [hsub, map_add, Finsupp.add_apply]
      map_smul' := fun c x => by
        ext s
        cases s with
        | inl i =>
          have hchoose :
              Classical.choose ((hι_range (Φ (c • x))).mpr (hΦ_idem (c • x))) =
              c • Classical.choose ((hι_range (Φ x)).mpr (hΦ_idem x)) := by
            apply hι_inj
            calc
              ι (Classical.choose ((hι_range (Φ (c • x))).mpr (hΦ_idem (c • x))))
                = Φ (c • x) := Classical.choose_spec ((hι_range (Φ (c • x))).mpr (hΦ_idem (c • x)))
              _ = c • Φ x := map_smul Φ c x
              _ = c • ι (Classical.choose ((hι_range (Φ x)).mpr (hΦ_idem x))) := by
                  rw [Classical.choose_spec ((hι_range (Φ x)).mpr (hΦ_idem x))]
              _ = ι (c • Classical.choose ((hι_range (Φ x)).mpr (hΦ_idem x))) := (hι_zsmul c _).symm
          simp only [Pi.smul_apply, RingHom.id_apply]
          rw [hchoose, map_smul, Finsupp.smul_apply]
        | inr j =>
          have hsmul : (⟨c • x - Φ (c • x), by
              change Φ (c • x - Φ (c • x)) = 0
              rw [map_sub, hΦ_idem, sub_self]⟩ : K) =
              c • ⟨x - Φ x, by change Φ (x - Φ x) = 0; rw [map_sub, hΦ_idem, sub_self]⟩ := by
            ext
            simp only [SetLike.val_smul, map_smul, smul_sub]
          simp only [Pi.smul_apply, RingHom.id_apply]
          rw [hsmul, map_smul, Finsupp.smul_apply] }
  let fromProd : (Fin A.r ⊕ Fin k → ℤ) → R.E := fun f =>
    ι (A.basis.equivFun.symm (fun i => f (Sum.inl i))) +
    (bK.equivFun.symm (fun j => f (Sum.inr j))).val
  have hleft : Function.LeftInverse fromProd toProd := by
    intro x
    simp only [fromProd, toProd, LinearMap.coe_mk, AddHom.coe_mk]
    have h1 : A.basis.equivFun.symm
        (fun i => A.basis.repr (Classical.choose ((hι_range (Φ x)).mpr (hΦ_idem x))) i) =
        Classical.choose ((hι_range (Φ x)).mpr (hΦ_idem x)) :=
      A.basis.equivFun.symm_apply_apply _
    have h2 : bK.equivFun.symm
        (fun j => bK.repr ⟨x - Φ x, by change Φ (x - Φ x) = 0; rw [map_sub, hΦ_idem, sub_self]⟩ j) =
        ⟨x - Φ x, by change Φ (x - Φ x) = 0; rw [map_sub, hΦ_idem, sub_self]⟩ :=
      bK.equivFun.symm_apply_apply _
    rw [h1, h2, Classical.choose_spec ((hι_range (Φ x)).mpr (hΦ_idem x))]
    exact add_sub_cancel (Φ x) x
  have hright : Function.RightInverse fromProd toProd := by
    intro f
    ext s
    have hΦ_from : Φ (fromProd f) = ι (A.basis.equivFun.symm (fun i => f (Sum.inl i))) := by
      simp only [fromProd, map_add, hι_mem]
      have hk0 : Φ (bK.equivFun.symm (fun j => f (Sum.inr j))).val = 0 :=
        (bK.equivFun.symm (fun j => f (Sum.inr j))).property
      rw [hk0, add_zero]
    cases s with
    | inl i =>
      simp only [toProd, LinearMap.coe_mk, AddHom.coe_mk]
      have hchoose :
          Classical.choose ((hι_range (Φ (fromProd f))).mpr (hΦ_idem (fromProd f))) =
          A.basis.equivFun.symm (fun i => f (Sum.inl i)) := by
        apply hι_inj
        rw [Classical.choose_spec ((hι_range (Φ (fromProd f))).mpr (hΦ_idem (fromProd f))),
          hΦ_from]
      rw [hchoose]
      exact congr_fun (A.basis.equivFun.apply_symm_apply (fun i => f (Sum.inl i))) i
    | inr j =>
      simp only [toProd, LinearMap.coe_mk, AddHom.coe_mk]
      have hsub : (⟨fromProd f - Φ (fromProd f), by
          change Φ (fromProd f - Φ (fromProd f)) = 0
          rw [map_sub, hΦ_idem, sub_self]⟩ : K) =
          bK.equivFun.symm (fun j => f (Sum.inr j)) := by
        ext
        simp only [fromProd, hΦ_from, add_sub_cancel_left]
      rw [hsub]
      exact congr_fun (bK.equivFun.apply_symm_apply (fun j => f (Sum.inr j))) j
  let bSum : Module.Basis (Fin A.r ⊕ Fin k) ℤ R.E :=
    Module.Basis.ofEquivFun
      { toFun := toProd
        map_add' := toProd.map_add'
        map_smul' := toProd.map_smul'
        invFun := fromProd
        left_inv := hleft
        right_inv := hright }
  have hbSum_inl : ∀ i : Fin A.r, bSum (Sum.inl i) = ι (A.basis i) := by
    intro i
    apply bSum.repr.injective
    ext s
    rw [Module.Basis.repr_self]
    have hrepr : bSum.repr (ι (A.basis i)) s = toProd (ι (A.basis i)) s := rfl
    rw [hrepr]
    cases s with
    | inl i' =>
      simp only [toProd, LinearMap.coe_mk, AddHom.coe_mk]
      have hchoose : Classical.choose ((hι_range (Φ (ι (A.basis i)))).mpr
          (hΦ_idem (ι (A.basis i)))) = A.basis i := by
        apply hι_inj
        rw [Classical.choose_spec ((hι_range (Φ (ι (A.basis i)))).mpr
          (hΦ_idem (ι (A.basis i)))), hι_mem]
      rw [hchoose, Module.Basis.repr_self]
      by_cases h : i = i' <;> simp [h]
    | inr j =>
      simp only [toProd, LinearMap.coe_mk, AddHom.coe_mk]
      have hzero : (⟨ι (A.basis i) - Φ (ι (A.basis i)), by
          change Φ (ι (A.basis i) - Φ (ι (A.basis i))) = 0
          rw [map_sub, hΦ_idem, sub_self]⟩ : K) = 0 := by
        ext; simp [hι_mem]
      rw [hzero, map_zero, Finsupp.zero_apply, Finsupp.single_eq_of_ne (by simp)]
  have hbSum_inr : ∀ j : Fin k, bSum (Sum.inr j) = (bK j).val := by
    intro j
    apply bSum.repr.injective
    ext s
    rw [Module.Basis.repr_self]
    have hrepr : bSum.repr (bK j).val s = toProd (bK j).val s := rfl
    rw [hrepr]
    have hΦj : Φ (bK j).val = 0 := (bK j).property
    cases s with
    | inl i =>
      simp only [toProd, LinearMap.coe_mk, AddHom.coe_mk]
      have hchoose : Classical.choose ((hι_range (Φ (bK j).val)).mpr
          (hΦ_idem (bK j).val)) = 0 := by
        apply hι_inj
        rw [Classical.choose_spec ((hι_range (Φ (bK j).val)).mpr (hΦ_idem (bK j).val)),
          hΦj, map_zero]
      rw [hchoose, map_zero, Finsupp.zero_apply, Finsupp.single_eq_of_ne (by simp)]
    | inr j' =>
      simp only [toProd, LinearMap.coe_mk, AddHom.coe_mk]
      have heq : (⟨(bK j).val - Φ (bK j).val, by
          change Φ ((bK j).val - Φ (bK j).val) = 0
          rw [map_sub, hΦ_idem, sub_self]⟩ : K) = bK j := by
        ext; simp [hΦj]
      rw [heq, Module.Basis.repr_self]
      by_cases h : j = j' <;> simp [h]
  -- Express the Gram matrix in `bSum` as a block-diagonal matrix
  let GA : Matrix (Fin A.r) (Fin A.r) ℤ := Matrix.of fun i₁ i₂ => A.trInt (A.basis i₁ * A.basis i₂)
  let GK : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun j₁ j₂ => B (bK j₁).val (bK j₂).val
  have hblocks :
      (Matrix.of fun s₁ s₂ => B (bSum s₁) (bSum s₂)) = Matrix.fromBlocks GA 0 0 GK := by
    ext s₁ s₂
    cases s₁ with
    | inl i₁ =>
      cases s₂ with
      | inl i₂ =>
        simp only [Matrix.of_apply, Matrix.fromBlocks_apply₁₁, hbSum_inl, GA]
        exact hι_tr (A.basis i₁) (A.basis i₂)
      | inr j₂ =>
        simp only [Matrix.of_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, hbSum_inl,
          hbSum_inr]
        rw [← hι_mem (A.basis i₁), hΦ_adj]
        have hk0 : Φ (bK j₂).val = 0 := (bK j₂).property
        rw [hk0, map_zero]
    | inr j₁ =>
      cases s₂ with
      | inl i₂ =>
        simp only [Matrix.of_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, hbSum_inl,
          hbSum_inr]
        rw [← hι_mem (A.basis i₂), ← hΦ_adj]
        have hk0 : Φ (bK j₁).val = 0 := (bK j₁).property
        rw [hk0, map_zero, LinearMap.zero_apply]
      | inr j₂ =>
        simp only [Matrix.of_apply, Matrix.fromBlocks_apply₂₂, hbSum_inr, GK]
  -- Compare determinants
  have hdet_eq :
      R.discriminant = A.discriminant * GK.det.natAbs := by
    have h1 := gram_det_natAbs_eq_of_basis R.basis bSum B
    rw [hblocks, Matrix.det_fromBlocks_zero₁₂, Int.natAbs_mul] at h1
    exact h1
  have hGK_pos : 0 < GK.det.natAbs := by
    by_contra h0
    have h0' : GK.det.natAbs = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', mul_zero] at hdet_eq
    have hRne : R.discriminant ≠ 0 := Int.natAbs_ne_zero.mpr R.traceDet_ne_zero
    exact hRne hdet_eq
  refine ⟨⟨GK.det.natAbs, hdet_eq⟩, ?_⟩
  rw [hdet_eq]
  exact Nat.le_mul_of_pos_right A.discriminant hGK_pos

/-- Theorem 1.2 deduced from Proposition 5.4, Zarhin's trick (`[Zar23, Thm 1.1(ii)]`),
orthogonal trace splitting, and `[OSZ21, Prop. 3.2 & Thm 3.4]`. -/
theorem theorem_1_2_coleman_proved (ctx : ArithmeticGeomContext)
    (hProp54 : ∀ a d : ℕ, 0 < a → 0 < d →
      ∃ B : ℕ, ∀ (K : ctx.NumField) (P : ctx.PPAV a K) (F : ctx.IntermField K),
        ctx.deg K ≤ d → discriminant (ctx.rosatiOrder P F) ≤ B)
    (hZar : CitedZarhinTrick ctx)
    (hOSZ : CitedOSZRingFiniteness ctx)
    (g d : ℕ) (hg : 0 < g) (hd : 0 < d) :
    (∃ (n : ℕ) (reps : Fin n → IntegralTraceOrder),
      ∀ (K : ctx.NumField) (A : ctx.AbVar g K), ctx.deg K ≤ d →
        ∃ j : Fin n, RingIsoClassEquiv (ctx.endOrder A (ctx.algClosure K)) (reps j)) ∧
    (∃ (n : ℕ) (reps : Fin n → IntegralTraceOrder),
      ∀ (K : ctx.NumField) (A : ctx.AbVar g K), ctx.deg K ≤ d →
        ∃ j : Fin n, RingIsoClassEquiv (ctx.endOrder A (ctx.groundField K)) (reps j)) := by
  have h8g : 0 < 8 * g := by omega
  rcases hProp54 (8 * g) d h8g hd with ⟨B, hB⟩
  have hbound : ∀ (K : ctx.NumField) (A : ctx.AbVar g K) (F : ctx.IntermField K),
      ctx.deg K ≤ d → (ctx.endOrder A F).discriminant ≤ B := by
    intro K A F hdeg
    rcases hZar.zarhin_ppav A (ctx.abVar_has_polarization A) with ⟨P, hP⟩
    rcases ctx.zarhinCorner A F with ⟨e, ι, he, hι_inj, hι_range, hι_tr⟩
    have hsplit := orthogonal_trace_splitting_dvd_proved
      (ctx.endOrder A F) (ctx.endOrder (ctx.zarhinProduct A) F) e he ι hι_inj hι_range hι_tr
    have hPB := hB K P F hdeg
    rw [ctx.rosatiOrder_disc_eq P F, hP] at hPB
    exact le_trans hsplit.2 hPB
  constructor
  · rcases hOSZ.finite_geom_ring_classes g d B hg hd with ⟨n, reps, hreps⟩
    exact ⟨n, reps, fun K A hdeg => hreps K A hdeg (hbound K A _ hdeg)⟩
  · rcases hOSZ.finite_ground_ring_classes g d B hg hd with ⟨n, reps, hreps⟩
    exact ⟨n, reps, fun K A hdeg => hreps K A hdeg (hbound K A _ hdeg)⟩

end ColemanCube
