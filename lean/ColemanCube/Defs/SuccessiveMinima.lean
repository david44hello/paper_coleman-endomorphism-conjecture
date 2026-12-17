/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ColemanCube.Defs.RosatiOrder
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

/-!
# Successive Minima, Unipotent Shears, and Relative Covolumes

Defines the objects of Sections 3 and 4:
- successive Rosati minima `λ_k` and `b_k = max(√(2g), λ_k)` of `E`,
- the short rational subspace `S_i = span_ℚ { x ∈ E : ‖x‖ ≤ b_i }` and saturated sublattice `O_i = E ∩ S_i`,
- the scalar hyperbolic matrix `J`, unipotent shear `V`, diagonal rescaling `d_m`, and `T_m = W V d_m`,
- the scaled intersection lattice `m ((T_m E^3) ∩ S^3) ⊆ O^3`, relative covolume `c_m`,
- and the explicit congruence subgroup `R_m ⊆ O^2`.
-/

open scoped TensorProduct

namespace ColemanCube

variable {g : ℕ} (O : RosatiEndOrder g)

/-- The `k`-th successive minimum `λ_k` of `(E, ‖·‖)` for `k ≥ 1`: the infimum of `t ≥ 0`
such that `E` contains `k` `ℚ`-linearly independent elements of Rosati norm at most `t`. -/
noncomputable def succMin (k : ℕ) : ℝ :=
  sInf { t : ℝ | 0 ≤ t ∧ ∃ (v : Fin k → O.E),
    LinearIndependent ℚ (fun j => toQ O (v j)) ∧ ∀ j, rosatiNorm O (v j) ≤ t }

/-- The normalized successive minimum `b_k = max(√(2g), λ_k)`. -/
noncomputable def bVal (k : ℕ) : ℝ :=
  max (Real.sqrt (2 * g : ℝ)) (succMin O k)

/-- The rational subspace `S_i = span_ℚ { x ∈ E : ‖x‖ ≤ b_i } ⊆ D`. -/
noncomputable def shortSubspace (i : ℕ) : Submodule ℚ (RatAlg O) :=
  Submodule.span ℚ { y : RatAlg O | ∃ x : O.E, rosatiNorm O x ≤ bVal O i ∧ toQ O x = y }

/-- The saturated sublattice `O_i = E ∩ S_i` inside `E`. -/
noncomputable def shortLattice (i : ℕ) : AddSubgroup O.E :=
  (shortSubspace O i).toAddSubgroup.comap (toQ O).toAddMonoidHom

/-- Primitivity of `z ∈ E` in the quotient `E / O_i`: `z ∉ O_i + p E` for every prime `p`. -/
def IsPrimitiveMod (i : ℕ) (z : O.E) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ o ∈ shortLattice O i, ∀ e : O.E, z ≠ o + (p : ℤ) • e

/-- The `3 × 3` hyperbolic antidiagonal matrix `J(B, u) = [[0, 0, B], [0, u, 0], [B, 0, 0]]`. -/
def matJ (B u : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![0, 0, B], ![0, u, 0], ![B, 0, 0]]

/-- The lower unitriangular unipotent shear `V ∈ GL_3(E)` built from `z ∈ E` and `k ∈ ℤ`. -/
def matV (z : O.E) (k : ℤ) : Matrix (Fin 3) (Fin 3) O.E :=
  ![![1, 0, 0], ![z, 1, 0], ![k • (O.star z * z), (2 * k) • O.star z, 1]]

/-- Central embedding `Mat_3(ℤ) →+* Mat_3(E)`. -/
def matIntToE : Matrix (Fin 3) (Fin 3) ℤ →+* Matrix (Fin 3) (Fin 3) O.E :=
  RingHom.mapMatrix (Int.castRingHom O.E)

/-- Central embedding `Mat_3(ℚ) →+* Mat_3(D)`. -/
noncomputable def matRatToQ : Matrix (Fin 3) (Fin 3) ℚ →+* Matrix (Fin 3) (Fin 3) (RatAlg O) :=
  RingHom.mapMatrix (Algebra.TensorProduct.includeLeftRingHom : ℚ →+* RatAlg O)

/-- The diagonal rescaling matrix `d_m = diag(1/m, 1, m) ∈ Mat_3(ℚ)`. -/
noncomputable def matDm (m : ℕ) : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.diagonal ![(m : ℚ)⁻¹, 1, (m : ℚ)]

/-- The rational transformation `T_m = W V d_m ∈ Mat_3(D)` for `m > 1` (and `I` for `m = 1`). -/
noncomputable def matTm (W : Matrix (Fin 3) (Fin 3) ℤ) (z : O.E) (k : ℤ) (m : ℕ) :
    Matrix (Fin 3) (Fin 3) (RatAlg O) :=
  if m = 1 then 1
  else matToQ O (matIntToE O W * matV O z k) * matRatToQ O (matDm m)

/-- The scaled intersection lattice `m ((T E^3) ∩ S_i^3) ⊆ O_i^3`. -/
noncomputable def scaledLambda (i : ℕ) (T : Matrix (Fin 3) (Fin 3) (RatAlg O)) (m : ℕ) :
    AddSubgroup (Fin 3 → shortLattice O i) where
  carrier := { v | ∃ e : Fin 3 → O.E,
    (m : ℚ) • T.mulVec (fun j => toQ O (e j)) = fun j => toQ O (v j).val }
  zero_mem' := ⟨0, by
    simp only [Pi.zero_apply, ZeroMemClass.coe_zero, map_zero]
    have h0 : (fun _ : Fin 3 => (0 : RatAlg O)) = 0 := rfl
    rw [h0, Matrix.mulVec_zero, smul_zero]⟩
  add_mem' := by
    rintro u v ⟨eu, hu⟩ ⟨ev, hv⟩
    refine ⟨eu + ev, ?_⟩
    have h1 : (fun j => toQ O ((eu + ev) j)) =
        (fun j => toQ O (eu j)) + (fun j => toQ O (ev j)) := by
      ext j; simp
    rw [h1, Matrix.mulVec_add, smul_add, hu, hv]
    ext j; simp
  neg_mem' := by
    rintro u ⟨eu, hu⟩
    refine ⟨-eu, ?_⟩
    have h1 : (fun j => toQ O ((-eu) j)) = -(fun j => toQ O (eu j)) := by
      ext j; simp
    rw [h1, Matrix.mulVec_neg, smul_neg, hu]
    ext j; simp

/-- The relative covolume `c_m = covol(Λ_m) / covol(O_i^3) = [O_i^3 : m Λ_m] / m^{3 i} ∈ ℚ`. -/
noncomputable def relCovolume (i : ℕ) (T : Matrix (Fin 3) (Fin 3) (RatAlg O)) (m : ℕ) : ℚ :=
  ((scaledLambda O i T m).index : ℚ) / ((m : ℚ) ^ (3 * i))

/-- The explicit congruence subgroup `R_m ⊆ O_i^2`:
`R_m = { (x, y) ∈ O_i^2 : y - z x ∈ m E ∧ q_O(2 z* y - z* z x) ∈ m^2 (E / O_i) }`. -/
noncomputable def congSubgroupRm (i : ℕ) (z : O.E) (m : ℕ) :
    AddSubgroup (shortLattice O i × shortLattice O i) where
  carrier := { p |
    (∃ e : O.E, p.2.val - z * p.1.val = (m : ℤ) • e) ∧
    (∃ w : O.E ⧸ shortLattice O i,
      QuotientAddGroup.mk' (shortLattice O i)
        ((2 : ℤ) • (O.star z * p.2.val) - O.star z * z * p.1.val) =
      ((m ^ 2 : ℕ) : ℤ) • w) }
  zero_mem' := ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  add_mem' := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨⟨e₁, he₁⟩, ⟨w₁, hw₁⟩⟩ ⟨⟨e₂, he₂⟩, ⟨w₂, hw₂⟩⟩
    constructor
    · refine ⟨e₁ + e₂, ?_⟩
      change (y₁.val + y₂.val) - z * (x₁.val + x₂.val) = (m : ℤ) • (e₁ + e₂)
      rw [mul_add, smul_add, ← he₁, ← he₂]
      abel
    · refine ⟨w₁ + w₂, ?_⟩
      change QuotientAddGroup.mk' (shortLattice O i)
          ((2 : ℤ) • (O.star z * (y₁.val + y₂.val)) - O.star z * z * (x₁.val + x₂.val)) =
        ((m ^ 2 : ℕ) : ℤ) • (w₁ + w₂)
      have hsplit :
          (2 : ℤ) • (O.star z * (y₁.val + y₂.val)) - O.star z * z * (x₁.val + x₂.val) =
          ((2 : ℤ) • (O.star z * y₁.val) - O.star z * z * x₁.val) +
          ((2 : ℤ) • (O.star z * y₂.val) - O.star z * z * x₂.val) := by
        rw [mul_add, mul_add, smul_add]
        abel
      rw [hsplit, map_add, hw₁, hw₂, ← zsmul_add]
  neg_mem' := by
    rintro ⟨x, y⟩ ⟨⟨e, he⟩, ⟨w, hw⟩⟩
    constructor
    · refine ⟨-e, ?_⟩
      change (-y.val) - z * (-x.val) = (m : ℤ) • (-e)
      rw [mul_neg, smul_neg, ← he]
      abel
    · refine ⟨-w, ?_⟩
      change QuotientAddGroup.mk' (shortLattice O i)
          ((2 : ℤ) • (O.star z * (-y.val)) - O.star z * z * (-x.val)) =
        ((m ^ 2 : ℕ) : ℤ) • (-w)
      have hneg :
          (2 : ℤ) • (O.star z * (-y.val)) - O.star z * z * (-x.val) =
          -((2 : ℤ) • (O.star z * y.val) - O.star z * z * x.val) := by
        rw [mul_neg, mul_neg, smul_neg]
        abel
      rw [hneg, map_neg, hw, ← zsmul_neg]

end ColemanCube
