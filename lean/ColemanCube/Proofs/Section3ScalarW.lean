/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ColemanCube.Defs.RosatiOrder
public import ColemanCube.Defs.SuccessiveMinima
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic

@[expose] public section

/-!
# Section 3 (Scalar Form `W`) and Section 5 (Pure `GL_m(ℤ)` Mod-3 Rigidity Core)

Proves:
- `lemma_3_1_scalar_W_proved`: For every odd `m > 1`, constructs `W ∈ SL_3(ℤ)` and integers `B, u`
  coprime to `m` such that `Wᵀ W ≡ J(B, u) (mod m^3)`.
- `lemma_5_3_gl_int_mod3_rigidity_proved`: Every finite-order matrix `M ∈ GL_m(ℤ)` congruent to
  `I (mod 3)` equals `I`.
-/

open scoped Matrix

namespace ColemanCube

/-! ## Lemma 3.1 (`lem:scalar-W`) -/

private lemma exists_sq_add_sq_add_one_eq_zero_zmod (p : ℕ) (hp : p.Prime) :
    ∃ a b : ZMod p, 1 + a ^ 2 + b ^ 2 = 0 ∧ b ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  let S : Finset (ZMod p) := Finset.univ.image (fun x : ZMod p => x ^ 2)
  let T : Finset (ZMod p) := S.image (fun z : ZMod p => -1 - z)
  have hTcard : T.card = S.card := by
    apply Finset.card_image_of_injective
    intro x y h
    linear_combination -h
  have h0S : (0 : ZMod p) ∈ S := by
    refine Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
  have hcardS : p + 1 ≤ 2 * S.card := by
    have hmul : (Finset.univ.erase (0 : ZMod p)).card ≤ (S.erase 0).card * 2 := by
      have hmaps : ∀ x ∈ Finset.univ.erase (0 : ZMod p), x ^ 2 ∈ S.erase 0 := by
        intro x hx
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
        exact Finset.mem_erase.mpr ⟨pow_ne_zero 2 hx, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      calc ∑ y ∈ S.erase 0, ({x ∈ Finset.univ.erase (0 : ZMod p) | x ^ 2 = y}).card
          ≤ ∑ _y ∈ S.erase 0, 2 := by
            refine Finset.sum_le_sum fun y _ => ?_
            rcases Finset.eq_empty_or_nonempty {x ∈ Finset.univ.erase (0 : ZMod p) | x ^ 2 = y} with hE | ⟨x0, hx0⟩
            · simp [hE]
            · have hx0sq : x0 ^ 2 = y := (Finset.mem_filter.mp hx0).2
              have hsub2 : {x ∈ Finset.univ.erase (0 : ZMod p) | x ^ 2 = y} ⊆ ({x0, -x0} : Finset (ZMod p)) := by
                intro x hx
                have hxsq : x ^ 2 = x0 ^ 2 := (Finset.mem_filter.mp hx).2.trans hx0sq.symm
                have hfac : (x - x0) * (x + x0) = 0 := by linear_combination hxsq
                rcases mul_eq_zero.mp hfac with h1 | h2
                · simp [sub_eq_zero.mp h1]
                · simp [eq_neg_of_add_eq_zero_left h2]
              exact (Finset.card_le_card hsub2).trans Finset.card_le_two
        _ = (S.erase 0).card * 2 := by simp
    have h1 : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    have h2 : (S.erase 0).card = S.card - 1 := Finset.card_erase_of_mem h0S
    have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0S⟩
    have hp1 : 1 ≤ p := hp.one_lt.le
    omega
  have hinter : (S ∩ T).Nonempty := by
    have hu : (S ∪ T).card ≤ p := by
      calc (S ∪ T).card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ _
        _ = p := ZMod.card p
    have hiu := Finset.card_union_add_card_inter S T
    have hpos : 0 < (S ∩ T).card := by omega
    exact Finset.card_pos.mp hpos
  rcases hinter with ⟨z, hz⟩
  rw [Finset.mem_inter] at hz
  rcases Finset.mem_image.mp hz.1 with ⟨a, _, rfl⟩
  rcases Finset.mem_image.mp hz.2 with ⟨w, hwS, hwz⟩
  rcases Finset.mem_image.mp hwS with ⟨b, _, rfl⟩
  have hsum : 1 + a ^ 2 + b ^ 2 = 0 := by linear_combination -hwz
  by_cases hb : b = 0
  · refine ⟨b, a, ?_, ?_⟩
    · linear_combination hsum
    · intro ha
      rw [ha, hb] at hsum
      simp at hsum
  · exact ⟨a, b, hsum, hb⟩

private lemma exists_sq_add_sq_add_one_mod_prime_pow (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∀ k : ℕ, 1 ≤ k → ∃ a B : ℤ, ¬ ((p : ℤ) ∣ B) ∧ ((p : ℤ) ^ k ∣ 1 + a ^ 2 + B ^ 2) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    rcases exists_sq_add_sq_add_one_eq_zero_zmod p hp with ⟨a0, b0, hsum, hb0⟩
    refine ⟨a0.val, b0.val, ?_, ?_⟩
    · intro hdiv
      apply hb0
      have : Fact p.Prime := ⟨hp⟩
      have h0 : ((b0.val : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdiv
      simpa [ZMod.natCast_zmod_val] using h0
    · have : Fact p.Prime := ⟨hp⟩
      rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simpa [ZMod.natCast_zmod_val] using hsum
  | succ k hk ih =>
    rcases ih with ⟨a, B, hB, hdiv⟩
    rcases hdiv with ⟨q, hq⟩
    have hcop2 : IsCoprime (2 : ℤ) (p : ℤ) := by
      have hp_odd : Odd p := hp.odd_of_ne_two hp2
      exact (Nat.coprime_two_left.mpr hp_odd).isCoprime
    have hcopB : IsCoprime B (p : ℤ) := by
      have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      exact (hpz.coprime_iff_not_dvd.mpr hB).symm
    have hcop2B : IsCoprime (2 * B) (p : ℤ) := hcop2.mul_left hcopB
    rcases hcop2B with ⟨u, v, huv⟩
    let s : ℤ := -q * u
    refine ⟨a, B + s * (p : ℤ) ^ k, ?_, ?_⟩
    · intro hdvd
      apply hB
      have hpk : (p : ℤ) ∣ (p : ℤ) ^ k := dvd_pow_self (p : ℤ) (by omega)
      have : (p : ℤ) ∣ (B + s * (p : ℤ) ^ k) - s * (p : ℤ) ^ k :=
        dvd_sub hdvd (dvd_mul_of_dvd_right hpk s)
      simpa using this
    · have hstep : 1 + a ^ 2 + (B + s * (p : ℤ) ^ k) ^ 2 =
          (p : ℤ) ^ k * (q + 2 * B * s) + s ^ 2 * (p : ℤ) ^ (2 * k) := by
        have h2k : (p : ℤ) ^ (2 * k) = ((p : ℤ) ^ k) ^ 2 := by rw [mul_comm 2 k, pow_mul]
        rw [h2k]
        linear_combination hq
      rw [hstep]
      have hd1 : (p : ℤ) ∣ q + 2 * B * s := by
        refine ⟨q * v, ?_⟩
        dsimp only [s]
        linear_combination -q * huv
      have hd1' : (p : ℤ) ^ (k + 1) ∣ (p : ℤ) ^ k * (q + 2 * B * s) := by
        rw [pow_succ]
        exact mul_dvd_mul_left ((p : ℤ) ^ k) hd1
      have hd2 : (p : ℤ) ^ (k + 1) ∣ s ^ 2 * (p : ℤ) ^ (2 * k) := by
        refine dvd_mul_of_dvd_right ?_ (s ^ 2)
        exact pow_dvd_pow (p : ℤ) (by omega)
      exact dvd_add hd1' hd2

private lemma exists_sq_add_sq_add_one_mod_cube :
    ∀ m : ℕ, Odd m → ∃ a B : ℤ, IsCoprime B (m : ℤ) ∧ ((m : ℤ) ^ 3 ∣ 1 + a ^ 2 + B ^ 2) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hm1 : m = 1
    · subst hm1
      exact ⟨0, 1, isCoprime_one_left, by norm_num⟩
    · have hm_pos : 0 < m := by
        rcases hm with ⟨k, rfl⟩
        omega
      let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ m := Nat.minFac_dvd m
      have hp2 : p ≠ 2 := by
        intro h2
        rw [h2] at hp_dvd
        rcases hm with ⟨k, rfl⟩
        omega
      let e := m.factorization p
      have he_pos : 1 ≤ e := by
        have := Nat.Prime.dvd_iff_one_le_factorization hp (by omega : m ≠ 0)
        exact this.mp hp_dvd
      have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
      let m' := m / p ^ e
      have hm_eq : m = p ^ e * m' := (Nat.mul_div_cancel' hpe_dvd).symm
      have hm'_lt : m' < m := by
        have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
        exact Nat.div_lt_self hm_pos hpe_gt1
      have hm'_odd : Odd m' := by
        have hmul_odd : Odd (p ^ e * m') := hm_eq ▸ hm
        exact (Nat.odd_mul.mp hmul_odd).2
      have hcop_nat : Nat.Coprime (p ^ e) m' := by
        have hndvd : ¬ p ∣ m' := Nat.not_dvd_ordCompl hp (by omega)
        exact (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
      rcases exists_sq_add_sq_add_one_mod_prime_pow p hp hp2 (3 * e) (by omega) with ⟨a1, B1, hB1, hdiv1⟩
      rcases ih m' hm'_lt hm'_odd with ⟨a2, B2, hB2, hdiv2⟩
      have hcop_cubes : IsCoprime (((p ^ e : ℕ) : ℤ) ^ 3) ((m' : ℤ) ^ 3) :=
        ((hcop_nat.isCoprime).pow_left).pow_right
      rcases hcop_cubes with ⟨u, v, huv⟩
      let M1 : ℤ := ((p ^ e : ℕ) : ℤ) ^ 3
      let M2 : ℤ := (m' : ℤ) ^ 3
      let a : ℤ := a1 * (v * M2) + a2 * (u * M1)
      let B : ℤ := B1 * (v * M2) + B2 * (u * M1)
      have ha1 : a ≡ a1 [ZMOD M1] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨a1 * u - a2 * u, ?_⟩
        dsimp only [a]
        linear_combination -a1 * huv
      have ha2 : a ≡ a2 [ZMOD M2] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨a2 * v - a1 * v, ?_⟩
        dsimp only [a]
        linear_combination -a2 * huv
      have hB1mod : B ≡ B1 [ZMOD M1] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨B1 * u - B2 * u, ?_⟩
        dsimp only [B]
        linear_combination -B1 * huv
      have hB2mod : B ≡ B2 [ZMOD M2] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨B2 * v - B1 * v, ?_⟩
        dsimp only [B]
        linear_combination -B2 * huv
      have hM1_eq : M1 = (p : ℤ) ^ (3 * e) := by
        dsimp only [M1]
        push_cast
        rw [← pow_mul, mul_comm]
      have hdiv_M1 : M1 ∣ 1 + a ^ 2 + B ^ 2 := by
        have hmod : 1 + a ^ 2 + B ^ 2 ≡ 1 + a1 ^ 2 + B1 ^ 2 [ZMOD M1] :=
          ((Int.ModEq.refl 1).add (ha1.pow 2)).add (hB1mod.pow 2)
        have h0 : 1 + a1 ^ 2 + B1 ^ 2 ≡ 0 [ZMOD M1] := by
          rw [Int.modEq_zero_iff_dvd, hM1_eq]
          exact hdiv1
        exact Int.modEq_zero_iff_dvd.mp (hmod.trans h0)
      have hdiv_M2 : M2 ∣ 1 + a ^ 2 + B ^ 2 := by
        have hmod : 1 + a ^ 2 + B ^ 2 ≡ 1 + a2 ^ 2 + B2 ^ 2 [ZMOD M2] :=
          ((Int.ModEq.refl 1).add (ha2.pow 2)).add (hB2mod.pow 2)
        have h0 : 1 + a2 ^ 2 + B2 ^ 2 ≡ 0 [ZMOD M2] :=
          Int.modEq_zero_iff_dvd.mpr hdiv2
        exact Int.modEq_zero_iff_dvd.mp (hmod.trans h0)
      have hdiv_m3 : (m : ℤ) ^ 3 ∣ 1 + a ^ 2 + B ^ 2 := by
        have hm3 : (m : ℤ) ^ 3 = M1 * M2 := by
          dsimp only [M1, M2]
          rw [hm_eq]
          push_cast
          ring
        rw [hm3]
        rcases hdiv_M1 with ⟨q1, hq1⟩
        rcases hdiv_M2 with ⟨q2, hq2⟩
        refine ⟨u * q2 + v * q1, ?_⟩
        dsimp only [M1, M2] at hq1 hq2 ⊢
        linear_combination u * (((p ^ e : ℕ) : ℤ) ^ 3) * hq2 + v * ((m' : ℤ) ^ 3) * hq1 -
          (1 + a ^ 2 + B ^ 2) * huv
      have hcopB_pe : IsCoprime B ((p ^ e : ℕ) : ℤ) := by
        have hB_ndvd_p : ¬ ((p : ℤ) ∣ B) := by
          intro hpdvd
          apply hB1
          have hpM1 : (p : ℤ) ∣ M1 := by
            rw [hM1_eq]
            exact dvd_pow_self (p : ℤ) (by omega)
          have hsub : (p : ℤ) ∣ B1 - B := dvd_trans hpM1 (Int.modEq_iff_dvd.mp hB1mod)
          have := dvd_add hsub hpdvd
          simpa using this
        have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        have hcop_p : IsCoprime B (p : ℤ) := (hpz.coprime_iff_not_dvd.mpr hB_ndvd_p).symm
        push_cast
        exact hcop_p.pow_right
      have hcopB_m' : IsCoprime B (m' : ℤ) := by
        have hm'M2 : (m' : ℤ) ∣ M2 := dvd_pow_self (m' : ℤ) (by omega)
        have hsub : (m' : ℤ) ∣ B2 - B := dvd_trans hm'M2 (Int.modEq_iff_dvd.mp hB2mod)
        rcases hsub with ⟨t, ht⟩
        rcases hB2 with ⟨r, s, hrs⟩
        refine ⟨r, s + r * t, ?_⟩
        linear_combination hrs - r * ht
      refine ⟨a, B, ?_, hdiv_m3⟩
      rw [hm_eq]
      push_cast
      exact hcopB_pe.mul_right hcopB_m'

/-- Lemma 3.1: For every odd integer `m > 1`, there exist `W ∈ SL_3(ℤ)` and integers `B, u`
coprime to `m` such that `Wᵀ W ≡ J(B, u) (mod m^3)`. -/
theorem lemma_3_1_scalar_W_proved (m : ℕ) (_hm1 : 1 < m) (hodd : Odd m) :
    ∃ (W : Matrix (Fin 3) (Fin 3) ℤ) (B u : ℤ),
      W.det = 1 ∧
      Nat.Coprime B.natAbs m ∧
      Nat.Coprime u.natAbs m ∧
      ∀ i j : Fin 3, ((m ^ 3 : ℕ) : ℤ) ∣ ((Wᵀ * W) i j - matJ B u i j) := by
  rcases exists_sq_add_sq_add_one_mod_cube m hodd with ⟨a, B, hcopB, hdiv⟩
  have hcop2 : IsCoprime (2 : ℤ) (m : ℤ) := (Nat.coprime_two_left.mpr hodd).isCoprime
  have hcopB3 : IsCoprime B ((m : ℤ) ^ 3) := hcopB.pow_right
  have hcop2B3 : IsCoprime (2 * B) ((m : ℤ) ^ 3) := (hcop2.pow_right).mul_left hcopB3
  rcases hcopB3 with ⟨invB, yB, hinvB⟩
  rcases hcop2B3 with ⟨inv2B, y2B, hinv2B⟩
  let M : ℤ := (m : ℤ) ^ 3
  let t : ℤ := -a * invB
  let β : ℤ := t * invB
  let γ : ℤ := inv2B
  let u : ℤ := 1 + t ^ 2
  let W0 : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![1, 0, 0], ![a, 1, 0], ![B, t, 1]]
  let U0 : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![1, -β, -γ], ![0, 1, 0], ![0, 0, 1]]
  let W : Matrix (Fin 3) (Fin 3) ℤ :=
    Matrix.of ![![1, -β, -γ], ![a, 1 - a * β, -a * γ], ![B, t - B * β, 1 - B * γ]]
  have hW_eq : W = W0 * U0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W, W0, U0, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have hdetW : W.det = 1 := by
    rw [hW_eq, Matrix.det_mul, Matrix.det_fin_three, Matrix.det_fin_three]
    simp [W0, U0]
  have hBinv : B * invB ≡ 1 [ZMOD M] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨yB, ?_⟩
    dsimp only [M]
    linear_combination -hinvB
  have h2Binv : 2 * B * inv2B ≡ 1 [ZMOD M] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨y2B, ?_⟩
    dsimp only [M]
    linear_combination -hinv2B
  have hvv : 1 + a ^ 2 + B ^ 2 ≡ 0 [ZMOD M] := Int.modEq_zero_iff_dvd.mpr hdiv
  have hvw : a + B * t ≡ 0 [ZMOD M] := by
    have h1 : a + B * t = a * (1 - B * invB) := by dsimp only [t]; ring
    rw [h1]
    have h2 : 1 - B * invB ≡ 0 [ZMOD M] := by
      simpa using (Int.ModEq.refl 1).sub hBinv
    simpa using (Int.ModEq.refl a).mul h2
  have hwc : t - β * B ≡ 0 [ZMOD M] := by
    have h1 : t - β * B = t * (1 - B * invB) := by dsimp only [β]; ring
    rw [h1]
    have h2 : 1 - B * invB ≡ 0 [ZMOD M] := by
      simpa using (Int.ModEq.refl 1).sub hBinv
    simpa using (Int.ModEq.refl t).mul h2
  have hcc : 1 - 2 * γ * B ≡ 0 [ZMOD M] := by
    have h1 : 1 - 2 * γ * B = 1 - 2 * B * inv2B := by dsimp only [γ]; ring
    rw [h1]
    simpa using (Int.ModEq.refl 1).sub h2Binv
  let J : Matrix (Fin 3) (Fin 3) ℤ := matJ B u
  have hgram : ∀ i j : Fin 3, (Wᵀ * W) i j ≡ J i j [ZMOD M] := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [W, J, matJ, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val]
    · rw [show (1 * 1 + a * a + B * B : ℤ) = 1 + a ^ 2 + B ^ 2 by ring]
      exact hvv
    · rw [show (1 * -β + a * (1 - a * β) + B * (t - B * β) : ℤ) =
          -β * (1 + a ^ 2 + B ^ 2) + (a + B * t) by ring]
      simpa using ((Int.ModEq.refl (-β)).mul hvv).add hvw
    · rw [show (1 * -γ + a * (-a * γ) + B * (1 - B * γ) : ℤ) =
          -γ * (1 + a ^ 2 + B ^ 2) + B by ring]
      simpa using ((Int.ModEq.refl (-γ)).mul hvv).add (Int.ModEq.refl B)
    · rw [show (-β * 1 + (1 - a * β) * a + (t - B * β) * B : ℤ) =
          -β * (1 + a ^ 2 + B ^ 2) + (a + B * t) by ring]
      simpa using ((Int.ModEq.refl (-β)).mul hvv).add hvw
    · rw [show (-β * -β + (1 - a * β) * (1 - a * β) + (t - B * β) * (t - B * β) : ℤ) =
          β ^ 2 * (1 + a ^ 2 + B ^ 2) - 2 * β * (a + B * t) + u by dsimp only [u]; ring]
      have h1 := ((Int.ModEq.refl (β ^ 2)).mul hvv).sub ((Int.ModEq.refl (2 * β)).mul hvw)
      simpa using h1.add (Int.ModEq.refl u)
    · rw [show (-β * -γ + (1 - a * β) * (-a * γ) + (t - B * β) * (1 - B * γ) : ℤ) =
          β * γ * (1 + a ^ 2 + B ^ 2) - γ * (a + B * t) + (t - β * B) by ring]
      have h1 := ((Int.ModEq.refl (β * γ)).mul hvv).sub ((Int.ModEq.refl γ).mul hvw)
      simpa using h1.add hwc
    · rw [show (-γ * 1 + -a * γ * a + (1 - B * γ) * B : ℤ) =
          -γ * (1 + a ^ 2 + B ^ 2) + B by ring]
      simpa using ((Int.ModEq.refl (-γ)).mul hvv).add (Int.ModEq.refl B)
    · rw [show (-γ * -β + -a * γ * (1 - a * β) + (1 - B * γ) * (t - B * β) : ℤ) =
          β * γ * (1 + a ^ 2 + B ^ 2) - γ * (a + B * t) + (t - β * B) by ring]
      have h1 := ((Int.ModEq.refl (β * γ)).mul hvv).sub ((Int.ModEq.refl γ).mul hvw)
      simpa using h1.add hwc
    · rw [show (-γ * -γ + -a * γ * (-a * γ) + (1 - B * γ) * (1 - B * γ) : ℤ) =
          γ ^ 2 * (1 + a ^ 2 + B ^ 2) + (1 - 2 * γ * B) by ring]
      simpa using ((Int.ModEq.refl (γ ^ 2)).mul hvv).add hcc
  have hcopu : IsCoprime u (m : ℤ) := by
    let G : Matrix (Fin 3) (Fin 3) ℤ := Wᵀ * W
    have hdet_eq : G.det = 1 := by
      dsimp only [G]
      rw [Matrix.det_mul, Matrix.det_transpose, hdetW, one_mul]
    have hdet_mod : G.det ≡ J.det [ZMOD M] := by
      rw [Matrix.det_fin_three, Matrix.det_fin_three]
      have h : ∀ i j, G i j ≡ J i j [ZMOD M] := hgram
      exact ((((((h 0 0).mul (h 1 1)).mul (h 2 2)).sub (((h 0 0).mul (h 1 2)).mul (h 2 1))).sub
        (((h 0 1).mul (h 1 0)).mul (h 2 2))).add (((h 0 1).mul (h 1 2)).mul (h 2 0))).add
        (((h 0 2).mul (h 1 0)).mul (h 2 1)) |>.sub (((h 0 2).mul (h 1 1)).mul (h 2 0))
    have hdetJ : J.det = -B ^ 2 * u := by
      rw [Matrix.det_fin_three]
      simp only [J, matJ, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.isValue, Matrix.cons_val]
      ring
    rw [hdet_eq, hdetJ] at hdet_mod
    have hdvd : (m : ℤ) ∣ -B ^ 2 * u - 1 :=
      dvd_trans (dvd_pow_self (m : ℤ) (by omega)) (Int.modEq_iff_dvd.mp hdet_mod)
    rcases hdvd with ⟨q, hq⟩
    refine ⟨-B ^ 2, -q, ?_⟩
    linear_combination hq
  refine ⟨W, B, u, hdetW, ?_, ?_, ?_⟩
  · exact Int.isCoprime_iff_nat_coprime.mp (by simpa using hcopB)
  · exact Int.isCoprime_iff_nat_coprime.mp (by simpa using hcopu)
  · intro i j
    have hdvd := Int.modEq_iff_dvd.mp (hgram i j).symm
    simpa [M] using hdvd

/-! ## Lemma 5.3 (Pure `GL_m(ℤ)` Mod-3 Rigidity Core) -/

private def CongOne {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (d : ℤ) : Prop :=
  ∀ i j, d ∣ (M - 1) i j

private lemma congOne_mul {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℤ} {d : ℤ}
    (hA : CongOne A d) (hB : CongOne B d) : CongOne (A * B) d := by
  intro i j
  have hAB : (A * B - 1) i j =
      ((A - 1) * (B - 1)) i j + (A - 1) i j + (B - 1) i j := by
    have : A * B - 1 = (A - 1) * (B - 1) + (A - 1) + (B - 1) := by noncomm_ring
    rw [this]
    simp
  rw [hAB]
  refine dvd_add (dvd_add ?_ (hA i j)) (hB i j)
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (hA i k) _

private lemma congOne_pow {m : ℕ} {M : Matrix (Fin m) (Fin m) ℤ} {d : ℤ}
    (hM : CongOne M d) : ∀ k : ℕ, CongOne (M ^ k) d
  | 0 => by intro i j; simp
  | k + 1 => by rw [pow_succ]; exact congOne_mul (congOne_pow hM k) hM

private lemma one_add_smul_pow_split {m : ℕ} (c : ℤ) (V : Matrix (Fin m) (Fin m) ℤ) :
    ∀ q : ℕ, ∃ R : Matrix (Fin m) (Fin m) ℤ,
      (1 + c • V) ^ q = 1 + ((q : ℤ) * c) • V + (c ^ 2) • R := by
  intro q
  induction q with
  | zero => exact ⟨0, by simp⟩
  | succ q ih =>
    rcases ih with ⟨R, hR⟩
    refine ⟨((q : ℤ) • (V * V)) + R + c • (R * V), ?_⟩
    rw [pow_succ, hR]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add,
      smul_smul, Nat.cast_add, Nat.cast_one, add_smul]
    rw [show c * ((q : ℤ) * c) = c ^ 2 * (q : ℤ) by ring,
      show c * c ^ 2 = c ^ 2 * c by ring]
    abel

/-- Lemma 5.3 (Pure `GL_m(ℤ)` mod-3 rigidity core): Every finite-order integer matrix
`M ∈ GL_m(ℤ)` satisfying `M ≡ I (mod 3)` equals `I`. -/
theorem lemma_5_3_gl_int_mod3_rigidity_proved {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)
    (hfin : ∃ k : ℕ, 0 < k ∧ M ^ k = 1)
    (hmod : ∀ i j : Fin m, (3 : ℤ) ∣ (M - 1) i j) :
    M = 1 := by
  by_contra hMne
  classical
  let d := Nat.find hfin
  have hd_spec : 0 < d ∧ M ^ d = 1 := Nat.find_spec hfin
  have hd_gt1 : 1 < d := by
    by_contra hle
    have hd1 : d = 1 := by omega
    rw [hd1, pow_one] at hd_spec
    exact hMne hd_spec.2
  let q := d.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ d := Nat.minFac_dvd d
  let M' := M ^ (d / q)
  have hM'ne : M' ≠ 1 := by
    intro heq
    have hlt : d / q < d := Nat.div_lt_self hd_spec.1 hq_prime.one_lt
    have hpos : 0 < d / q := Nat.div_pos (Nat.le_of_dvd hd_spec.1 hq_dvd) hq_prime.pos
    exact Nat.find_min hfin hlt ⟨hpos, heq⟩
  have hM'q : M' ^ q = 1 := by
    dsimp only [M']
    rw [← pow_mul, Nat.div_mul_cancel hq_dvd]
    exact hd_spec.2
  have hM'3 : CongOne M' 3 := congOne_pow hmod (d / q)
  have hne0 : ∃ i0 j0, (M' - 1) i0 j0 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hM'ne
    ext i j
    exact sub_eq_zero.mp (hall i j)
  rcases hne0 with ⟨i0, j0, hne0⟩
  have hex_not : ∃ t : ℕ, ¬ CongOne M' ((3 : ℤ) ^ (t + 1)) := by
    refine ⟨((M' - 1) i0 j0).natAbs, ?_⟩
    intro hcong
    have hdvd := hcong i0 j0
    have hle : ((3 : ℤ) ^ (((M' - 1) i0 j0).natAbs + 1)).natAbs ≤ ((M' - 1) i0 j0).natAbs :=
      Int.natAbs_le_of_dvd_ne_zero hdvd hne0
    have hpow : 3 ^ (((M' - 1) i0 j0).natAbs + 1) ≤ ((M' - 1) i0 j0).natAbs := by
      simpa using hle
    have hlt : ((M' - 1) i0 j0).natAbs < 3 ^ (((M' - 1) i0 j0).natAbs + 1) := by
      calc ((M' - 1) i0 j0).natAbs < ((M' - 1) i0 j0).natAbs + 1 := Nat.lt_succ_self _
        _ < 2 ^ (((M' - 1) i0 j0).natAbs + 1) := Nat.lt_two_pow_self
        _ ≤ 3 ^ (((M' - 1) i0 j0).natAbs + 1) := Nat.pow_le_pow_left (by omega) _
    omega
  let s := Nat.find hex_not
  have hs_not : ¬ CongOne M' ((3 : ℤ) ^ (s + 1)) := Nat.find_spec hex_not
  have hs_pos : 1 ≤ s := by
    by_contra hs0
    have h0 : s = 0 := by omega
    rw [h0, zero_add, pow_one] at hs_not
    exact hs_not hM'3
  have hs_yes : CongOne M' ((3 : ℤ) ^ s) := by
    have hlt : s - 1 < s := by omega
    have hnot := Nat.find_min hex_not hlt
    push Not at hnot
    rwa [Nat.sub_add_cancel hs_pos] at hnot
  let V : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => (M' - 1) i j / (3 : ℤ) ^ s
  have hM'_eq : M' = 1 + ((3 : ℤ) ^ s) • V := by
    ext i j
    have hd := hs_yes i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, V, Matrix.of_apply,
      Matrix.sub_apply]
    have := Int.mul_ediv_cancel' hd
    simp only [Matrix.sub_apply] at this
    linarith
  have hV_not3 : ∃ i1 j1, ¬ ((3 : ℤ) ∣ V i1 j1) := by
    by_contra hall
    push Not at hall
    apply hs_not
    intro i j
    have h1 : (M' - 1) i j = (3 : ℤ) ^ s * V i j := by
      have := congr_fun (congr_fun hM'_eq i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this
      simp only [Matrix.sub_apply]
      linarith
    rw [h1, pow_succ]
    exact mul_dvd_mul_left ((3 : ℤ) ^ s) (hall i j)
  rcases hV_not3 with ⟨i1, j1, hV_not3⟩
  by_cases hq3 : q = 3
  · rw [hq3, hM'_eq] at hM'q
    have hexp : (1 + ((3 : ℤ) ^ s) • V) ^ 3 - 1 =
        ((3 : ℤ) ^ (s + 1)) • V + ((3 : ℤ) ^ (2 * s + 1)) • (V ^ 2) +
          ((3 : ℤ) ^ (3 * s)) • (V ^ 3) := by
      have hcube : ∀ (c : ℤ), (1 + c • V) ^ 3 - 1 =
          (3 * c) • V + (3 * c ^ 2) • (V ^ 2) + (c ^ 3) • (V ^ 3) := by
        intro c
        simp only [pow_succ, pow_zero, one_mul, mul_one, add_mul, mul_add, smul_mul_assoc,
          mul_smul_comm]
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.one_apply]
        ring
      rw [hcube ((3 : ℤ) ^ s)]
      congr 1
      · congr 1
        · rw [pow_succ']
        · rw [← pow_mul, mul_comm s 2, ← pow_succ']
      · rw [← pow_mul, mul_comm s 3]
    have hzero : ((3 : ℤ) ^ (s + 1)) • V + ((3 : ℤ) ^ (2 * s + 1)) • (V ^ 2) +
        ((3 : ℤ) ^ (3 * s)) • (V ^ 3) = 0 := by
      rw [← hexp, hM'q, sub_self]
    have hentry := congr_fun (congr_fun hzero i1) j1
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hentry
    have hd1 : (3 : ℤ) ^ (s + 2) ∣ (3 : ℤ) ^ (2 * s + 1) * (V ^ 2) i1 j1 :=
      dvd_mul_of_dvd_left (pow_dvd_pow (3 : ℤ) (by omega)) _
    have hd2 : (3 : ℤ) ^ (s + 2) ∣ (3 : ℤ) ^ (3 * s) * (V ^ 3) i1 j1 :=
      dvd_mul_of_dvd_left (pow_dvd_pow (3 : ℤ) (by omega)) _
    have hd3 : (3 : ℤ) ^ (s + 2) ∣ (3 : ℤ) ^ (s + 1) * V i1 j1 := by
      have hneg : (3 : ℤ) ^ (s + 1) * V i1 j1 =
          -((3 : ℤ) ^ (2 * s + 1) * (V ^ 2) i1 j1 + (3 : ℤ) ^ (3 * s) * (V ^ 3) i1 j1) := by
        linarith
      rw [hneg]
      exact (dvd_add hd1 hd2).neg_right
    rw [pow_succ] at hd3
    have h3pos : (3 : ℤ) ^ (s + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact hV_not3 ((mul_dvd_mul_iff_left h3pos).mp hd3)
  · rcases one_add_smul_pow_split ((3 : ℤ) ^ s) V q with ⟨R, hR⟩
    rw [hM'_eq] at hM'q
    rw [hM'q] at hR
    have hentry := congr_fun (congr_fun hR i1) j1
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hentry
    have hzero : (q : ℤ) * (3 : ℤ) ^ s * V i1 j1 + ((3 : ℤ) ^ s) ^ 2 * R i1 j1 = 0 := by
      linarith
    have hd_sq : (3 : ℤ) ^ (s + 1) ∣ ((3 : ℤ) ^ s) ^ 2 * R i1 j1 := by
      rw [← pow_mul]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (3 : ℤ) (by omega)) _
    have hd_q : (3 : ℤ) ^ (s + 1) ∣ (q : ℤ) * (3 : ℤ) ^ s * V i1 j1 := by
      have hneg : (q : ℤ) * (3 : ℤ) ^ s * V i1 j1 = -(((3 : ℤ) ^ s) ^ 2 * R i1 j1) := by
        linarith
      rw [hneg]
      exact hd_sq.neg_right
    have hd_q' : (3 : ℤ) ^ s * 3 ∣ (3 : ℤ) ^ s * ((q : ℤ) * V i1 j1) := by
      have h1 : (3 : ℤ) ^ (s + 1) = (3 : ℤ) ^ s * 3 := pow_succ (3 : ℤ) s
      have h2 : (q : ℤ) * (3 : ℤ) ^ s * V i1 j1 = (3 : ℤ) ^ s * ((q : ℤ) * V i1 j1) := by ring
      rwa [← h1, ← h2]
    have h3pos : (3 : ℤ) ^ s ≠ 0 := pow_ne_zero _ (by norm_num)
    have h3_dvd_qV : (3 : ℤ) ∣ (q : ℤ) * V i1 j1 := (mul_dvd_mul_iff_left h3pos).mp hd_q'
    have h3_prime : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp (by norm_num)
    rcases h3_prime.dvd_or_dvd h3_dvd_qV with h3q | h3V
    · have h3q_nat : 3 ∣ q := Int.ofNat_dvd.mp h3q
      rcases (Nat.dvd_prime hq_prime).mp h3q_nat with h1 | h2
      · omega
      · exact hq3 h2.symm
    · exact hV_not3 h3V

end ColemanCube
