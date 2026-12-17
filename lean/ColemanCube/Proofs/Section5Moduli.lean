/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ColemanCube.Defs.ArithmeticGeom
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public section

/-!
# Section 5 — Moduli Uniformity, Mod-3 Rigidity, and Proposition 5.4

Proves:
- `lemma_5_1_uniform_fields_proved` (Lemma 5.1)
- `cor_5_2_uniform_siegel_proved` (Corollary 5.2)
- `lemma_5_3_mod3_rigidity_av_proved` (Lemma 5.3(1)–(3))
- `prop_5_4_ppav_uniform_proved` (Proposition 5.4, including genuine `3`-adic lifting mod `N = 3^t`,
  level-`N` symplectic marking transport `α_H = σ_H⁻¹ ∘ α`, Weil pairing compatibility,
  mod-3 Galois descent, injectivity `U(P/F) ≤ # A_{3a}(N)(L) ≤ C`, and Theorem 1.3 lower bound).
-/

open scoped TensorProduct Matrix

namespace ColemanCube

/-- Lemma 5.1 (Uniformity over individual fields). -/
theorem lemma_5_1_uniform_fields_proved (ctx : ArithmeticGeomContext)
    (hWBL : WeakBombieriLang ctx)
    (hAV : CitedUniformityInput ctx)
    (k : ctx.NumField) (Y : ctx.Variety k)
    (hY : ctx.IsGeomIntegralQuasiProj Y)
    (hMord : ctx.EveryPosDimGeomSubvarietyGeneralType Y)
    (e : ℕ) (he : 0 < e) :
    ∃ C : ℕ, ∀ (L : ctx.NumField) (h : ctx.Subfield k L),
      ctx.relDeg h = e → Finite (ctx.Points Y L h) ∧ Nat.card (ctx.Points Y L h) ≤ C := by
  by_cases hdim : ctx.PosDim Y
  · have hIntWBL : ∀ (K : ctx.NumField) (V : ctx.Variety K),
        ctx.IsIntegral V → ctx.IsGeneralType V → ctx.PosDim V → ctx.NotZariskiDense V := by
      intro K V hInt hGT hPos
      by_cases hGI : ctx.IsGeomIntegral V
      · rcases ctx.smooth_proj_model_of_geom_integral V hInt hGI hGT hPos with
          ⟨X, hSP, hXGT, hXPos, hXimp⟩
        exact hXimp (hWBL K X hSP hXGT hXPos)
      · exact ctx.not_zariski_dense_of_not_geom_integral V hInt hGI hPos
    exact hAV.uniform_pos_dim hIntWBL k Y hY hMord hdim e he
  · exact ⟨1, fun L h _ => ctx.zero_dim_points_le_one Y hY hdim L h⟩

/-- Corollary 5.2 (Uniform bound on Siegel moduli spaces `A_h(N)`). -/
theorem cor_5_2_uniform_siegel_proved (ctx : ArithmeticGeomContext)
    (hWBL : WeakBombieriLang ctx)
    (hAV : CitedUniformityInput ctx)
    (hBru : CitedBrunebarbe ctx)
    (h N d₀ : ℕ) (hh : 0 < h) (hN : 12 * h < N) (h3 : 3 ∣ N) (_hd₀ : 0 < d₀) :
    ∃ C : ℕ, ∀ (L : ctx.NumField) (hsub : ctx.Subfield (ctx.cyclotomic N) L),
      ctx.deg L ≤ d₀ →
      Finite (ctx.Points (ctx.siegelModuli h N) L hsub) ∧
      Nat.card (ctx.Points (ctx.siegelModuli h N) L hsub) ≤ C := by
  let k₀ := ctx.cyclotomic N
  let Y := ctx.siegelModuli h N
  have hN3 : 3 ≤ N := by omega
  have hY : ctx.IsGeomIntegralQuasiProj Y := ctx.siegel_geom_integral h N hh hN3
  have hMord : ctx.EveryPosDimGeomSubvarietyGeneralType Y := hBru.siegel_mordellic h N hh hN h3
  let Ce : ℕ → ℕ := fun e =>
    if he : 0 < e then
      Classical.choose (lemma_5_1_uniform_fields_proved ctx hWBL hAV k₀ Y hY hMord e he)
    else 0
  let s : Finset ℕ := Finset.Icc 1 (d₀ / ctx.deg k₀)
  refine ⟨s.sup Ce, fun L hsub hdegL => ?_⟩
  have he_pos : 0 < ctx.relDeg hsub := ctx.relDeg_pos hsub
  have hk0_pos : 0 < ctx.deg k₀ := ctx.deg_pos k₀
  have hmul : ctx.deg k₀ * ctx.relDeg hsub ≤ d₀ := by
    rw [← ctx.deg_mul hsub]
    exact hdegL
  have he_le : ctx.relDeg hsub ≤ d₀ / ctx.deg k₀ := by
    rw [Nat.le_div_iff_mul_le hk0_pos, mul_comm]
    exact hmul
  have he_mem : ctx.relDeg hsub ∈ s := Finset.mem_Icc.mpr ⟨he_pos, he_le⟩
  have hspec := Classical.choose_spec
    (lemma_5_1_uniform_fields_proved ctx hWBL hAV k₀ Y hY hMord (ctx.relDeg hsub) he_pos)
  rcases hspec L hsub rfl with ⟨hfin, hcard⟩
  refine ⟨hfin, le_trans hcard ?_⟩
  have hCe_eq : Ce (ctx.relDeg hsub) =
      Classical.choose (lemma_5_1_uniform_fields_proved ctx hWBL hAV k₀ Y hY hMord
        (ctx.relDeg hsub) he_pos) := by simp [Ce, he_pos]
  rw [← hCe_eq]
  exact Finset.le_sup he_mem

/-- Lemma 5.3 (1)–(3): Consequences of mod-3 rigidity for a principally polarized `a`-fold `P/K`
and `L = K(P[N])` where `N = 3^t ≥ 3`. -/
theorem lemma_5_3_mod3_rigidity_av_proved (ctx : ArithmeticGeomContext)
    (hRig : ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ),
      (∃ k : ℕ, 0 < k ∧ M ^ k = 1) →
      (∀ i j : Fin m, (3 : ℤ) ∣ (M - 1) i j) → M = 1)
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
      g.val = 1) := by
  intro N
  have hN_pos : 0 < N := pow_pos (by decide : 0 < 3) t
  have h3_dvd : 3 ∣ N := dvd_pow_self 3 (by omega : t ≠ 0)
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · apply ctx.allGeomEndDefinedOverTorsion_of_trivial
    intro τ hτ
    exact hRig (ctx.galEndMatrix P τ) (ctx.galEndMatrix_finite_order P τ)
      (ctx.galEndMatrix_mod3 P h3_dvd τ hτ)
  · exact ctx.cyclotomic_sub_torsionField P N ha hN_pos
  · rw [ctx.deg_mul (ctx.ground_sub_torsionField P N)]
    exact Nat.mul_le_mul_left (ctx.deg K) (ctx.relDeg_torsionField_le P N hN_pos)
  · intro H g hg htriv
    apply ctx.polAutHomologyMatrix_injective_one P H g hg
    exact hRig (ctx.polAutHomologyMatrix P H g hg)
      (ctx.polAutHomologyMatrix_finite_order P H g hg)
      (ctx.polAutHomologyMatrix_mod3_of_trivial_torsion P H g hg h3_dvd htriv)

/-! ### `3`-adic lifting modulo `N = 3^t` inside `ℤ_[3] ⊗_ℤ E` -/

private lemma padicInt_exists_int_lift (p : ℕ) [Fact p.Prime] (t : ℕ) (q : ℤ_[p]) :
    ∃ (n : ℤ) (r : ℤ_[p]), q - (n : ℤ_[p]) = ((p ^ t : ℕ) : ℤ_[p]) * r := by
  let n : ℤ := ((PadicInt.toZModPow t q).val : ℤ)
  have hker : PadicInt.toZModPow t (q - (n : ℤ_[p])) = 0 := by
    rw [map_sub, map_intCast, sub_eq_zero]
    simp [n]
  have hdvd : ((p ^ t : ℕ) : ℤ_[p]) ∣ (q - (n : ℤ_[p])) := by
    have hmem : q - (n : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow t) := hker
    rw [PadicInt.ker_toZModPow] at hmem
    rw [Ideal.mem_span_singleton] at hmem
    simpa using hmem
  rcases hdvd with ⟨r, hr⟩
  exact ⟨n, r, hr⟩

private lemma padicOrder_exists_lift {g : ℕ} (O : RosatiEndOrder g) (p : ℕ) [Fact p.Prime]
    (t : ℕ) (x : PadicOrder O p) :
    ∃ (y : O.E) (w : PadicOrder O p),
      x - toPadic O p y = ((p ^ t : ℕ) : ℤ) • w := by
  induction x using TensorProduct.inductionOn with
  | tmul q a =>
    rcases padicInt_exists_int_lift p t q with ⟨n, r, hr⟩
    refine ⟨n • a, r ⊗ₜ[ℤ] a, ?_⟩
    have h1 : toPadic O p (n • a) = (n : ℤ_[p]) ⊗ₜ[ℤ] a := by
      change (1 : ℤ_[p]) ⊗ₜ[ℤ] (n • a) = (n : ℤ_[p]) ⊗ₜ[ℤ] a
      rw [← TensorProduct.smul_tmul, zsmul_eq_mul, mul_one]
    rw [h1, ← TensorProduct.sub_tmul, hr]
    have hcast : ((p ^ t : ℕ) : ℤ_[p]) * r = ((p ^ t : ℕ) : ℤ) • r := by
      rw [zsmul_eq_mul]; norm_cast
    rw [hcast, TensorProduct.smul_tmul']
  | add x₁ x₂ hx₁ hx₂ =>
    rcases hx₁ with ⟨y₁, w₁, h₁⟩
    rcases hx₂ with ⟨y₂, w₂, h₂⟩
    refine ⟨y₁ + y₂, w₁ + w₂, ?_⟩
    rw [map_add, zsmul_add, ← h₁, ← h₂]
    abel

private lemma padicOrder_dvd_of_toPadic_dvd {g : ℕ} (O : RosatiEndOrder g) (p : ℕ) [Fact p.Prime]
    (t : ℕ) (a : O.E) (w : PadicOrder O p)
    (hw : toPadic O p a = ((p ^ t : ℕ) : ℤ) • w) :
    ∃ b : O.E, a = ((p ^ t : ℕ) : ℤ) • b := by
  have hcoord : ∀ i : Fin O.r, ((p ^ t : ℕ) : ℤ) ∣ O.basis.repr a i := by
    intro i
    let f : ℤ_[p] →ₗ[ℤ] O.E →ₗ[ℤ] ℤ_[p] :=
      { toFun := fun q =>
          { toFun := fun e => q * (O.basis.repr e i : ℤ_[p])
            map_add' := fun e₁ e₂ => by
              rw [map_add, Finsupp.add_apply, Int.cast_add, mul_add]
            map_smul' := fun n e => by
              change q * ((O.basis.repr (n • e) i : ℤ) : ℤ_[p]) = n • (q * (O.basis.repr e i : ℤ_[p]))
              rw [LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, Int.cast_mul, zsmul_eq_mul]
              ring }
        map_add' := fun q₁ q₂ => by ext e; simp [add_mul]
        map_smul' := fun n q => by
          ext e
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
          rw [zsmul_eq_mul, zsmul_eq_mul]
          ring }
    let φ : PadicOrder O p →ₗ[ℤ] ℤ_[p] := TensorProduct.lift f
    have hφa : φ (toPadic O p a) = (O.basis.repr a i : ℤ_[p]) := by
      change TensorProduct.lift f ((1 : ℤ_[p]) ⊗ₜ[ℤ] a) = _
      rw [TensorProduct.lift.tmul]
      change (1 : ℤ_[p]) * (O.basis.repr a i : ℤ_[p]) = _
      exact one_mul _
    have hφw : φ (((p ^ t : ℕ) : ℤ) • w) = ((p ^ t : ℕ) : ℤ_[p]) * φ w := by
      rw [map_zsmul, zsmul_eq_mul]
      simp
    have hEq : (O.basis.repr a i : ℤ_[p]) = ((p ^ t : ℕ) : ℤ_[p]) * φ w := by
      rw [← hφa, hw, hφw]
    have hmod : PadicInt.toZModPow t (O.basis.repr a i : ℤ_[p]) = 0 := by
      rw [hEq, map_mul]
      have h0 : PadicInt.toZModPow t ((p ^ t : ℕ) : ℤ_[p]) = 0 := by
        rw [map_natCast, ZMod.natCast_self]
      rw [h0, zero_mul]
    rw [map_intCast] at hmod
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (O.basis.repr a i) (p ^ t)).mp hmod
  let b : O.E := O.basis.equivFun.symm (fun i => Classical.choose (hcoord i))
  refine ⟨b, ?_⟩
  apply O.basis.repr.injective
  ext i
  rw [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hbi : O.basis.repr b i = Classical.choose (hcoord i) :=
    congr_fun (O.basis.equivFun.apply_symm_apply (fun j => Classical.choose (hcoord j))) i
  rw [hbi]
  exact Classical.choose_spec (hcoord i)

private lemma matPadic_exists_lift {g : ℕ} (O : RosatiEndOrder g) (p : ℕ) [Fact p.Prime]
    (t : ℕ) (S : Matrix (Fin 3) (Fin 3) (PadicOrder O p)) :
    ∃ (X : Matrix (Fin 3) (Fin 3) O.E) (W : Matrix (Fin 3) (Fin 3) (PadicOrder O p)),
      S - matToPadic O p X = ((p ^ t : ℕ) : ℤ) • W := by
  have hex : ∀ i j : Fin 3, ∃ (y : O.E) (w : PadicOrder O p),
      S i j - toPadic O p y = ((p ^ t : ℕ) : ℤ) • w :=
    fun i j => padicOrder_exists_lift O p t (S i j)
  refine ⟨Matrix.of fun i j => Classical.choose (hex i j),
    Matrix.of fun i j => Classical.choose (Classical.choose_spec (hex i j)), ?_⟩
  ext i j
  simpa [matToPadic] using Classical.choose_spec (Classical.choose_spec (hex i j))

private lemma matPadic_dvd_of_toPadic_dvd {g : ℕ} (O : RosatiEndOrder g) (p : ℕ) [Fact p.Prime]
    (t : ℕ) (M : Matrix (Fin 3) (Fin 3) O.E) (W : Matrix (Fin 3) (Fin 3) (PadicOrder O p))
    (hW : matToPadic O p M = ((p ^ t : ℕ) : ℤ) • W) :
    ∃ Q : Matrix (Fin 3) (Fin 3) O.E, M = ((p ^ t : ℕ) : ℤ) • Q := by
  have hex : ∀ i j : Fin 3, ∃ b : O.E, M i j = ((p ^ t : ℕ) : ℤ) • b := fun i j =>
    padicOrder_dvd_of_toPadic_dvd O p t (M i j) (W i j)
      (by simpa [matToPadic] using congr_fun (congr_fun hW i) j)
  refine ⟨Matrix.of fun i j => Classical.choose (hex i j), ?_⟩
  ext i j
  simpa using Classical.choose_spec (hex i j)

private lemma matStarPadic_zsmul {g : ℕ} (O : RosatiEndOrder g) (p : ℕ) [Fact p.Prime]
    (n : ℤ) (W : Matrix (Fin 3) (Fin 3) (PadicOrder O p)) :
    matStarPadic O p (n • W) = n • matStarPadic O p W := by
  ext i j
  simp only [matStarPadic, Matrix.of_apply, Matrix.smul_apply, map_zsmul]

/-- Lifting the `3`-adic local isometry `S₃ ∈ GL_3(ℤ_[3] ⊗_ℤ E)` of `H` to integral matrices
`X, Y ∈ Mat_3(E)` satisfying `X Y ≡ I`, `Y X ≡ I`, `X* X ≡ H (mod 3^t)`. -/
private lemma lift_three_adic_isometry {a : ℕ} (O_F : RosatiEndOrder a) (t : ℕ)
    (H : PrincipalPolarization O_F) (hgen : InProductGenus O_F H) :
    ∃ (X Y : Matrix (Fin 3) (Fin 3) O_F.E),
      (∃ Q₁, X * Y - 1 = ((3 ^ t : ℕ) : ℤ) • Q₁) ∧
      (∃ Q₂, Y * X - 1 = ((3 ^ t : ℕ) : ℤ) • Q₂) ∧
      (∃ Q₃, H.mat - matStar O_F X * X = ((3 ^ t : ℕ) : ℤ) • Q₃) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let N : ℕ := 3 ^ t
  rcases hgen.2 3 with ⟨S₃, hS₃⟩
  rcases matPadic_exists_lift O_F 3 t S₃.val with ⟨X, WX, hWX⟩
  rcases matPadic_exists_lift O_F 3 t (S₃⁻¹ : (Matrix (Fin 3) (Fin 3) (PadicOrder O_F 3))ˣ).val
    with ⟨Y, WY, hWY⟩
  have hSX : S₃.val = matToPadic O_F 3 X + (N : ℤ) • WX := eq_add_of_sub_eq' hWX
  have hSY : (S₃⁻¹ : (Matrix (Fin 3) (Fin 3) (PadicOrder O_F 3))ˣ).val =
      matToPadic O_F 3 Y + (N : ℤ) • WY := eq_add_of_sub_eq' hWY
  refine ⟨X, Y, ?_, ?_, ?_⟩
  · apply matPadic_dvd_of_toPadic_dvd O_F 3 t (X * Y - 1)
      (-(WX * matToPadic O_F 3 Y + matToPadic O_F 3 X * WY + (N : ℤ) • (WX * WY)))
    have h1 : S₃.val * (S₃⁻¹ : (Matrix (Fin 3) (Fin 3) (PadicOrder O_F 3))ˣ).val = 1 :=
      Units.mul_inv S₃
    rw [hSX, hSY] at h1
    have hexp :
        (matToPadic O_F 3 X + (N : ℤ) • WX) * (matToPadic O_F 3 Y + (N : ℤ) • WY) =
        matToPadic O_F 3 (X * Y) +
          (N : ℤ) • (WX * matToPadic O_F 3 Y + matToPadic O_F 3 X * WY + (N : ℤ) • (WX * WY)) := by
      rw [map_mul, add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
        mul_smul_comm, smul_add, smul_add]
      abel
    rw [hexp] at h1
    rw [map_sub, map_one, smul_neg]
    have h2 : matToPadic O_F 3 (X * Y) - 1 +
        (N : ℤ) • (WX * matToPadic O_F 3 Y + matToPadic O_F 3 X * WY + (N : ℤ) • (WX * WY)) = 0 := by
      have := congr_arg (· - 1) h1
      simpa only [sub_self, add_sub_right_comm] using this
    exact eq_neg_of_add_eq_zero_left h2
  · apply matPadic_dvd_of_toPadic_dvd O_F 3 t (Y * X - 1)
      (-(WY * matToPadic O_F 3 X + matToPadic O_F 3 Y * WX + (N : ℤ) • (WY * WX)))
    have h1 : (S₃⁻¹ : (Matrix (Fin 3) (Fin 3) (PadicOrder O_F 3))ˣ).val * S₃.val = 1 :=
      Units.inv_mul S₃
    rw [hSX, hSY] at h1
    have hexp :
        (matToPadic O_F 3 Y + (N : ℤ) • WY) * (matToPadic O_F 3 X + (N : ℤ) • WX) =
        matToPadic O_F 3 (Y * X) +
          (N : ℤ) • (WY * matToPadic O_F 3 X + matToPadic O_F 3 Y * WX + (N : ℤ) • (WY * WX)) := by
      rw [map_mul, add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
        mul_smul_comm, smul_add, smul_add]
      abel
    rw [hexp] at h1
    rw [map_sub, map_one, smul_neg]
    have h2 : matToPadic O_F 3 (Y * X) - 1 +
        (N : ℤ) • (WY * matToPadic O_F 3 X + matToPadic O_F 3 Y * WX + (N : ℤ) • (WY * WX)) = 0 := by
      have := congr_arg (· - 1) h1
      simpa only [sub_self, add_sub_right_comm] using this
    exact eq_neg_of_add_eq_zero_left h2
  · have hStarSX : matStarPadic O_F 3 S₃.val =
        matToPadic O_F 3 (matStar O_F X) + (N : ℤ) • matStarPadic O_F 3 WX := by
      rw [hSX]
      have hadd : matStarPadic O_F 3 (matToPadic O_F 3 X + (N : ℤ) • WX) =
          matStarPadic O_F 3 (matToPadic O_F 3 X) + matStarPadic O_F 3 ((N : ℤ) • WX) := by
        ext i j; simp only [matStarPadic, Matrix.of_apply, Matrix.add_apply, map_add]
      rw [hadd, matStarPadic_matToPadic, matStarPadic_zsmul]
    apply matPadic_dvd_of_toPadic_dvd O_F 3 t (H.mat - matStar O_F X * X)
      (matStarPadic O_F 3 WX * matToPadic O_F 3 X +
        matToPadic O_F 3 (matStar O_F X) * WX + (N : ℤ) • (matStarPadic O_F 3 WX * WX))
    rw [map_sub, ← hS₃, hStarSX, hSX, map_mul, add_mul, mul_add, mul_add, smul_mul_assoc,
      mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_add, smul_add]
    abel

/-- Helper: pushing a principal polarization from `End_F(P)` to `End_{K̄}(P)`. -/
private def pushPolToGeom (ctx : ArithmeticGeomContext) {a : ℕ} {K : ctx.NumField}
    (P : ctx.PPAV a K) (F : ctx.IntermField K)
    (H : PrincipalPolarization (ctx.rosatiOrder P F)) :
    PrincipalPolarization (ctx.rosatiOrder P (ctx.algClosure K)) where
  mat := RingHom.mapMatrix (ctx.endIncludeGeom P F) H.mat
  isUnit := H.isUnit.map (RingHom.mapMatrix (ctx.endIncludeGeom P F))
  selfAdj := by
    have hstar : ∀ x, ctx.endIncludeGeom P F ((ctx.rosatiOrder P F).star x) =
        (ctx.rosatiOrder P (ctx.algClosure K)).star (ctx.endIncludeGeom P F x) := by
      intro x
      apply (ctx.rosatiOrder P (ctx.algClosure K)).ρ_injective
      rw [ctx.endIncludeGeom_rho, (ctx.rosatiOrder P F).ρ_star,
        (ctx.rosatiOrder P (ctx.algClosure K)).ρ_star, ctx.endIncludeGeom_rho]
    ext i j
    have h1 := congr_fun (congr_fun H.selfAdj i) j
    simpa only [matStar, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, ← hstar]
      using congr_arg (ctx.endIncludeGeom P F) h1
  posDef := by
    have hrho : rho3 (ctx.rosatiOrder P (ctx.algClosure K))
        (RingHom.mapMatrix (ctx.endIncludeGeom P F) H.mat) =
        rho3 (ctx.rosatiOrder P F) H.mat := by
      ext ⟨i, r⟩ ⟨j, s⟩
      simp [rho3, ctx.endIncludeGeom_rho]
    rw [hrho]
    exact H.posDef

/-- Transported level-`N` symplectic marking `α_H = σ_H⁻¹ ∘ α` and its Siegel moduli point. -/
private noncomputable def transportedModuliPoint (ctx : ArithmeticGeomContext)
    {a : ℕ} {K : ctx.NumField} (P : ctx.PPAV a K) (F : ctx.IntermField K)
    (t : ℕ) (ha : 0 < a) (hN3 : 3 ≤ 3 ^ t) (hN : 0 < 3 ^ t)
    (hEnd : ctx.allGeomEndDefinedOverTorsion P (3 ^ t))
    (H : PrincipalPolarization (ctx.rosatiOrder P F))
    (X Y : Matrix (Fin 3) (Fin 3) (ctx.rosatiOrder P F).E)
    (hXY : ∃ Q₁, X * Y - 1 = ((3 ^ t : ℕ) : ℤ) • Q₁)
    (hYX : ∃ Q₂, Y * X - 1 = ((3 ^ t : ℕ) : ℤ) • Q₂)
    (hXX : ∃ Q₃, H.mat - matStar (ctx.rosatiOrder P F) X * X = ((3 ^ t : ℕ) : ℤ) • Q₃) :
    ctx.Points (ctx.siegelModuli (3 * a) (3 ^ t)) (ctx.torsionField P (3 ^ t))
      (ctx.cyclotomic_sub_torsionField P (3 ^ t) ha hN) :=
  let N := 3 ^ t
  let mapInc : Matrix (Fin 3) (Fin 3) (ctx.rosatiOrder P F).E →+*
      Matrix (Fin 3) (Fin 3) (ctx.rosatiOrder P (ctx.algClosure K)).E :=
    RingHom.mapMatrix (ctx.endIncludeGeom P F)
  have hright : ∀ x : ctx.TorsionCube P N,
      ctx.actTorsion P N (mapInc X) (ctx.actTorsion P N (mapInc Y) x) = x := by
    intro x
    rw [← ctx.actTorsion_mul, ← map_mul]
    rcases hXY with ⟨Q₁, hQ₁⟩
    rw [ctx.actTorsion_congr P N (mapInc (X * Y)) 1
      ⟨mapInc Q₁, by rw [← map_one mapInc, ← map_sub, hQ₁, map_zsmul]⟩ x, ctx.actTorsion_one]
  have hleft : ∀ x : ctx.TorsionCube P N,
      ctx.actTorsion P N (mapInc Y) (ctx.actTorsion P N (mapInc X) x) = x := by
    intro x
    rw [← ctx.actTorsion_mul, ← map_mul]
    rcases hYX with ⟨Q₂, hQ₂⟩
    rw [ctx.actTorsion_congr P N (mapInc (Y * X)) 1
      ⟨mapInc Q₂, by rw [← map_one mapInc, ← map_sub, hQ₂, map_zsmul]⟩ x, ctx.actTorsion_one]
  let σEquiv : ctx.TorsionCube P N ≃ ctx.TorsionCube P N :=
    { toFun := ctx.actTorsion P N (mapInc X)
      invFun := ctx.actTorsion P N (mapInc Y)
      left_inv := hleft
      right_inv := hright }
  let αH : (Fin (6 * a) → ZMod N) ≃ ctx.TorsionCube P N :=
    (ctx.baseMarking P N hN).trans σEquiv.symm
  have hSymp : ∀ u v,
      ctx.weilPairing P N (αH u) (ctx.actTorsion P N (pushPolToGeom ctx P F H).mat (αH v)) =
        ctx.weilPairing P N (ctx.baseMarking P N hN u) (ctx.baseMarking P N hN v) := by
    intro u v
    rcases hXX with ⟨Q₃, hQ₃⟩
    have hmapStar : mapInc (matStar (ctx.rosatiOrder P F) X) =
        matStar (ctx.rosatiOrder P (ctx.algClosure K)) (mapInc X) := by
      ext i j
      have hstar : ctx.endIncludeGeom P F ((ctx.rosatiOrder P F).star (X j i)) =
          (ctx.rosatiOrder P (ctx.algClosure K)).star (ctx.endIncludeGeom P F (X j i)) := by
        apply (ctx.rosatiOrder P (ctx.algClosure K)).ρ_injective
        rw [ctx.endIncludeGeom_rho, (ctx.rosatiOrder P F).ρ_star,
          (ctx.rosatiOrder P (ctx.algClosure K)).ρ_star, ctx.endIncludeGeom_rho]
      simpa only [mapInc, matStar, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
        using hstar
    have hHcongr : ctx.actTorsion P N (pushPolToGeom ctx P F H).mat (αH v) =
        ctx.actTorsion P N (matStar (ctx.rosatiOrder P (ctx.algClosure K)) (mapInc X) * mapInc X)
          (αH v) := by
      apply ctx.actTorsion_congr P N
      refine ⟨mapInc Q₃, ?_⟩
      change mapInc H.mat - matStar (ctx.rosatiOrder P (ctx.algClosure K)) (mapInc X) * mapInc X =
        (N : ℤ) • mapInc Q₃
      rw [← hmapStar, ← map_mul, ← map_sub, hQ₃, map_zsmul]
    rw [hHcongr, ctx.actTorsion_mul, ctx.weilPairing_adjoint]
    have hcancel : ∀ w, ctx.actTorsion P N (mapInc X) (αH w) = ctx.baseMarking P N hN w :=
      fun w => hright (ctx.baseMarking P N hN w)
    rw [hcancel u, hcancel v]
  ctx.siegelPoint P N ha hN3 hN hEnd (pushPolToGeom ctx P F H) αH hSymp

/-- Injectivity of the moduli map on `InProductGenus` classes via level-`3` Galois descent. -/
private lemma polEquiv_of_transportedModuliPoint_eq (ctx : ArithmeticGeomContext)
    {a : ℕ} {K : ctx.NumField} (P : ctx.PPAV a K) (F : ctx.IntermField K)
    (t : ℕ) (ha : 0 < a) (hN3 : 3 ≤ 3 ^ t) (hN : 0 < 3 ^ t)
    (hEnd : ctx.allGeomEndDefinedOverTorsion P (3 ^ t))
    (hMod3Aut : ∀ (H : PrincipalPolarization (ctx.rosatiOrder P (ctx.algClosure K)))
      (g : (Matrix (Fin 3) (Fin 3) (ctx.rosatiOrder P (ctx.algClosure K)).E)ˣ),
      matStar (ctx.rosatiOrder P (ctx.algClosure K)) g.val * H.mat * g.val = H.mat →
      (∀ x : ctx.TorsionCube P (3 ^ t), ctx.actTorsion P (3 ^ t) g.val x = x) →
      g.val = 1)
    (H₁ H₂ : PrincipalPolarization (ctx.rosatiOrder P F))
    (X₁ Y₁ X₂ Y₂ : Matrix (Fin 3) (Fin 3) (ctx.rosatiOrder P F).E)
    (hXY₁ : ∃ Q₁, X₁ * Y₁ - 1 = ((3 ^ t : ℕ) : ℤ) • Q₁)
    (hYX₁ : ∃ Q₂, Y₁ * X₁ - 1 = ((3 ^ t : ℕ) : ℤ) • Q₂)
    (hXX₁ : ∃ Q₃, H₁.mat - matStar (ctx.rosatiOrder P F) X₁ * X₁ = ((3 ^ t : ℕ) : ℤ) • Q₃)
    (hXY₂ : ∃ Q₁, X₂ * Y₂ - 1 = ((3 ^ t : ℕ) : ℤ) • Q₁)
    (hYX₂ : ∃ Q₂, Y₂ * X₂ - 1 = ((3 ^ t : ℕ) : ℤ) • Q₂)
    (hXX₂ : ∃ Q₃, H₂.mat - matStar (ctx.rosatiOrder P F) X₂ * X₂ = ((3 ^ t : ℕ) : ℤ) • Q₃)
    (hEq : transportedModuliPoint ctx P F t ha hN3 hN hEnd H₁ X₁ Y₁ hXY₁ hYX₁ hXX₁ =
      transportedModuliPoint ctx P F t ha hN3 hN hEnd H₂ X₂ Y₂ hXY₂ hYX₂ hXX₂) :
    PolEquiv (ctx.rosatiOrder P F) H₁ H₂ := by
  let N := 3 ^ t
  let O_F := ctx.rosatiOrder P F
  let O_geom := ctx.rosatiOrder P (ctx.algClosure K)
  let mapInc : Matrix (Fin 3) (Fin 3) O_F.E →+* Matrix (Fin 3) (Fin 3) O_geom.E :=
    RingHom.mapMatrix (ctx.endIncludeGeom P F)
  unfold transportedModuliPoint at hEq
  rcases ctx.siegelPoint_eq_imp_iso P N ha hN3 hN hEnd
    (pushPolToGeom ctx P F H₁) (pushPolToGeom ctx P F H₂) _ _ _ _ hEq with ⟨f, hf_pol, hf_mark⟩
  have hf_tors : ∀ x : ctx.TorsionCube P N,
      ctx.actTorsion P N f.val x = ctx.actTorsion P N (mapInc (Y₂ * X₁)) x := by
    intro x
    let u := (ctx.baseMarking P N hN).symm (ctx.actTorsion P N (mapInc X₁) x)
    have hu : ctx.baseMarking P N hN u = ctx.actTorsion P N (mapInc X₁) x :=
      (ctx.baseMarking P N hN).apply_symm_apply _
    have hσ₁_left : ctx.actTorsion P N (mapInc Y₁) (ctx.actTorsion P N (mapInc X₁) x) = x := by
      rw [← ctx.actTorsion_mul, ← map_mul]
      rcases hYX₁ with ⟨Q₂, hQ₂⟩
      rw [ctx.actTorsion_congr P N (mapInc (Y₁ * X₁)) 1
        ⟨mapInc Q₂, by rw [← map_one mapInc, ← map_sub, hQ₂, map_zsmul]⟩ x, ctx.actTorsion_one]
    have hmark_u := hf_mark u
    change ctx.actTorsion P N f.val (ctx.actTorsion P N (mapInc Y₁) (ctx.baseMarking P N hN u)) =
      ctx.actTorsion P N (mapInc Y₂) (ctx.baseMarking P N hN u) at hmark_u
    rw [hu, hσ₁_left] at hmark_u
    rw [hmark_u, map_mul, ctx.actTorsion_mul]
  have hf_gal : ∀ τ : ctx.GalGroup F, ctx.galActMat3 P F τ f.val = f.val := by
    intro τ
    let fτ : (Matrix (Fin 3) (Fin 3) O_geom.E)ˣ :=
      Units.map (ctx.galActMat3 P F τ).toMonoidHom f
    let g_aut : (Matrix (Fin 3) (Fin 3) O_geom.E)ˣ := f⁻¹ * fτ
    have hg_pol : matStar O_geom g_aut.val * (pushPolToGeom ctx P F H₁).mat * g_aut.val =
        (pushPolToGeom ctx P F H₁).mat := by
      have hfτ_pol : matStar O_geom fτ.val * (pushPolToGeom ctx P F H₂).mat * fτ.val =
          (pushPolToGeom ctx P F H₁).mat := by
        have h1 := congr_arg (ctx.galActMat3 P F τ) hf_pol
        simp only [map_mul, ctx.galActMat3_star, pushPolToGeom, ctx.galActMat3_fixed_of_F] at h1
        exact h1
      have hfinv_pol : matStar O_geom (f⁻¹ : (Matrix (Fin 3) (Fin 3) O_geom.E)ˣ).val *
          (pushPolToGeom ctx P F H₁).mat * (f⁻¹ : (Matrix (Fin 3) (Fin 3) O_geom.E)ˣ).val =
          (pushPolToGeom ctx P F H₂).mat := by
        rw [← hf_pol]
        have h1 : matStar O_geom (f⁻¹ : (Matrix (Fin 3) (Fin 3) O_geom.E)ˣ).val *
            matStar O_geom f.val = 1 := by
          rw [← matStar_mul, Units.mul_inv, matStar_one]
        calc
          matStar O_geom (f⁻¹).val * (matStar O_geom f.val * (pushPolToGeom ctx P F H₂).mat * f.val) *
              (f⁻¹).val
            = (matStar O_geom (f⁻¹).val * matStar O_geom f.val) * (pushPolToGeom ctx P F H₂).mat *
                (f.val * (f⁻¹).val) := by simp only [Matrix.mul_assoc]
          _ = 1 * (pushPolToGeom ctx P F H₂).mat * 1 := by rw [h1, Units.mul_inv]
          _ = (pushPolToGeom ctx P F H₂).mat := by simp
      simp only [g_aut, Units.val_mul, matStar_mul]
      calc
        matStar O_geom fτ.val * matStar O_geom (f⁻¹).val * (pushPolToGeom ctx P F H₁).mat *
            ((f⁻¹).val * fτ.val)
          = matStar O_geom fτ.val *
              (matStar O_geom (f⁻¹).val * (pushPolToGeom ctx P F H₁).mat * (f⁻¹).val) * fτ.val := by
              simp only [Matrix.mul_assoc]
        _ = matStar O_geom fτ.val * (pushPolToGeom ctx P F H₂).mat * fτ.val := by rw [hfinv_pol]
        _ = (pushPolToGeom ctx P F H₁).mat := hfτ_pol
    have hg_triv : ∀ x : ctx.TorsionCube P N, ctx.actTorsion P N g_aut.val x = x := by
      intro x
      simp only [g_aut, Units.val_mul, ctx.actTorsion_mul]
      have hτeq : ctx.actTorsion P N fτ.val x = ctx.actTorsion P N f.val x :=
        ctx.actTorsion_galAct_eq_of_eq_F P F N f.val (Y₂ * X₁) hf_tors τ x
      rw [hτeq, ← ctx.actTorsion_mul, Units.inv_mul, ctx.actTorsion_one]
    have hg_one : g_aut.val = 1 := hMod3Aut (pushPolToGeom ctx P F H₁) g_aut hg_pol hg_triv
    calc
      ctx.galActMat3 P F τ f.val = fτ.val := rfl
      _ = (f * g_aut).val := by simp [g_aut]
      _ = f.val * g_aut.val := rfl
      _ = f.val := by rw [hg_one, mul_one]
  rcases ctx.galois_descent_gl3 P F f hf_gal with ⟨fF, hfF⟩
  refine ⟨fF, ?_⟩
  have hinc_inj : Function.Injective (ctx.endIncludeGeom P F) := by
    intro x y hxy
    apply O_F.ρ_injective
    rw [← ctx.endIncludeGeom_rho P F x, ← ctx.endIncludeGeom_rho P F y, hxy]
  have hmapInc_inj : Function.Injective mapInc := by
    intro A B hAB; ext i j; exact hinc_inj (congr_fun (congr_fun hAB i) j)
  have hmapStar : mapInc (matStar O_F fF.val) = matStar O_geom (mapInc fF.val) := by
    ext i j
    have hstar : ctx.endIncludeGeom P F (O_F.star (fF.val j i)) =
        O_geom.star (ctx.endIncludeGeom P F (fF.val j i)) := by
      apply O_geom.ρ_injective
      rw [ctx.endIncludeGeom_rho, O_F.ρ_star, O_geom.ρ_star, ctx.endIncludeGeom_rho]
    simpa only [mapInc, matStar, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
      using hstar
  apply hmapInc_inj
  rw [map_mul, map_mul, hmapStar, hfF]
  exact hf_pol

private lemma lt_three_pow_succ (n : ℕ) : n < 3 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have hpos : 0 < 3 ^ (k + 1) := pow_pos (by decide : 0 < 3) (k + 1)
    rw [pow_succ]
    omega

/-- Proposition 5.4 (Uniform discriminant bound for principally polarized varieties),
hypothesis-parametrized on `lemma_5_3_gl_int_mod3_rigidity` and the lower bound of Theorem 1.3. -/
theorem prop_5_4_ppav_uniform_proved (ctx : ArithmeticGeomContext)
    (hWBL : WeakBombieriLang ctx)
    (hAV : CitedUniformityInput ctx)
    (hBru : CitedBrunebarbe ctx)
    (hRig : ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ),
      (∃ k : ℕ, 0 < k ∧ M ^ k = 1) →
      (∀ i j : Fin m, (3 : ℤ) ∣ (M - 1) i j) → M = 1)
    (hThm13_lower : ∀ {a : ℕ}, 0 < a → ∀ (O : RosatiEndOrder a),
      discriminant O ≤
        (2 * a) ^ O.r * (4 * (productGenusCount O) ^ 2 - 1) ^ (O.r * (O.r - 1)))
    (a d : ℕ) (ha : 0 < a) (hd : 0 < d) :
    ∃ B : ℕ, ∀ (K : ctx.NumField) (P : ctx.PPAV a K) (F : ctx.IntermField K),
      ctx.deg K ≤ d → discriminant (ctx.rosatiOrder P F) ≤ B := by
  let h : ℕ := 3 * a
  have hh : 0 < h := by omega
  let t : ℕ := 36 * a + 1
  have ht : 1 ≤ t := by omega
  let N : ℕ := 3 ^ t
  have hN_gt : 12 * h < N := by
    change 12 * (3 * a) < 3 ^ (36 * a + 1)
    have h36 : 12 * (3 * a) = 36 * a := by ring
    rw [h36]
    exact lt_three_pow_succ (36 * a)
  have hN3 : 3 ≤ N := by omega
  have hN_pos : 0 < N := by omega
  have h3_dvd : 3 ∣ N := dvd_pow_self 3 (by omega : t ≠ 0)
  let d₀ : ℕ := d * Nat.card (Matrix.GeneralLinearGroup (Fin (2 * a)) (ZMod N))
  have : Nonempty (Matrix.GeneralLinearGroup (Fin (2 * a)) (ZMod N)) := ⟨1⟩
  have : NeZero N := ⟨Nat.ne_of_gt hN_pos⟩
  have hGL_pos : 0 < Nat.card (Matrix.GeneralLinearGroup (Fin (2 * a)) (ZMod N)) :=
    Nat.card_pos
  have hd₀ : 0 < d₀ := Nat.mul_pos hd hGL_pos
  rcases cor_5_2_uniform_siegel_proved ctx hWBL hAV hBru h N d₀ hh hN_gt h3_dvd hd₀ with
    ⟨C, hC⟩
  let B : ℕ := (2 * a) ^ (2 * a ^ 2) * (4 * (max C 1) ^ 2 - 1) ^ (2 * a ^ 2 * (2 * a ^ 2 - 1))
  refine ⟨B, fun K P F hdegK => ?_⟩
  let O_F := ctx.rosatiOrder P F
  rcases lemma_5_3_mod3_rigidity_av_proved ctx @hRig ha P ht with
    ⟨hEndDef, ⟨hsub_k0, hdegL_le⟩, hMod3Aut⟩
  have hdegL : ctx.deg (ctx.torsionField P N) ≤ d₀ :=
    le_trans hdegL_le (Nat.mul_le_mul_right _ hdegK)
  rcases hC (ctx.torsionField P N) hsub_k0 hdegL with ⟨hFinSiegel, hCardSiegel⟩
  let buildPoint : { c : PolClass O_F // InProductGenusClass O_F c } →
      ctx.Points (ctx.siegelModuli (3 * a) N) (ctx.torsionField P N)
        (ctx.cyclotomic_sub_torsionField P N ha hN_pos) := fun c =>
    let H := Quotient.out c.1
    have hHgen : InProductGenus O_F H := by
      have hq : Quotient.mk (polEquivSetoid O_F) H = c.1 := Quotient.out_eq c.1
      have hc := c.2; rw [← hq] at hc; exact hc
    let hL := lift_three_adic_isometry O_F t H hHgen
    let X := Classical.choose hL
    let Y := Classical.choose (Classical.choose_spec hL)
    let hSpec := Classical.choose_spec (Classical.choose_spec hL)
    transportedModuliPoint ctx P F t ha hN3 hN_pos hEndDef H X Y hSpec.1 hSpec.2.1 hSpec.2.2
  have hbuild_inj : Function.Injective buildPoint := by
    intro c₁ c₂ hEq
    apply Subtype.ext
    have hPolEq : PolEquiv O_F (Quotient.out c₁.1) (Quotient.out c₂.1) :=
      polEquiv_of_transportedModuliPoint_eq ctx P F t ha hN3 hN_pos hEndDef hMod3Aut
        (Quotient.out c₁.1) (Quotient.out c₂.1) _ _ _ _ _ _ _ _ _ _ hEq
    rw [← Quotient.out_eq c₁.1, ← Quotient.out_eq c₂.1]
    exact Quotient.sound hPolEq
  have hU_le_C : productGenusCount O_F ≤ C :=
    le_trans (Nat.card_le_card_of_injective buildPoint hbuild_inj) hCardSiegel
  have hLower := hThm13_lower ha O_F
  have hr_le : O_F.r ≤ 2 * a ^ 2 := by
    rw [ctx.rosatiOrder_rank_eq P F]
    exact ctx.endOrder_rank_le (ctx.ppavToAbVar P) F
  have h2a_pos : 1 ≤ 2 * a := by omega
  have hU_le_max : productGenusCount O_F ≤ max C 1 := le_trans hU_le_C (le_max_left C 1)
  have hbase_le : 4 * (productGenusCount O_F) ^ 2 - 1 ≤ 4 * (max C 1) ^ 2 - 1 := by
    have hsq : (productGenusCount O_F) ^ 2 ≤ (max C 1) ^ 2 := Nat.pow_le_pow_left hU_le_max 2
    omega
  have hbase_pos : 1 ≤ 4 * (max C 1) ^ 2 - 1 := by
    have h1 : 1 ≤ max C 1 := le_max_right C 1
    have hsq : 1 ≤ (max C 1) ^ 2 := by nlinarith
    omega
  have hexp_le : O_F.r * (O_F.r - 1) ≤ 2 * a ^ 2 * (2 * a ^ 2 - 1) :=
    Nat.mul_le_mul hr_le (Nat.sub_le_sub_right hr_le 1)
  refine le_trans hLower ?_
  apply Nat.mul_le_mul
  · exact Nat.pow_le_pow_right h2a_pos hr_le
  · calc
      (4 * (productGenusCount O_F) ^ 2 - 1) ^ (O_F.r * (O_F.r - 1))
        ≤ (4 * (max C 1) ^ 2 - 1) ^ (O_F.r * (O_F.r - 1)) := Nat.pow_le_pow_left hbase_le _
      _ ≤ (4 * (max C 1) ^ 2 - 1) ^ (2 * a ^ 2 * (2 * a ^ 2 - 1)) :=
            Nat.pow_le_pow_right hbase_pos hexp_le

end ColemanCube
