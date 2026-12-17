/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-!
# Rosati-Equipped Endomorphism Orders and Principal Polarizations on a Cube

Defines the algebraic representation of `E = End_F(A)` for a principally polarized abelian variety
`A` of dimension `g ≥ 1` over a subfield `F ⊆ ℂ`, together with:
- the ordinary trace pairing `(x, y) ↦ tr(x y)` and trace discriminant `δ(A/F)`,
- the positive Rosati trace pairing `(x, y) ↦ tr(x* y)` and Euclidean Rosati norm,
- principal polarizations `μ H` on `A^3` modulo `Aut_F(A^3) = GL_3(E)` (`π_F(A^3)`),
- the product isometry genus `U(A/F)` over `D = E ⊗_ℤ ℚ` and `E ⊗_ℤ ℤ_ℓ` for all primes `ℓ`,
- the column Gram pairing `β_H(x, y) = tr(x* H y)` on `E^3` and the upper-bound constant `C_0`.
-/

open scoped TensorProduct Matrix

namespace ColemanCube

/-- A Rosati-equipped integral endomorphism order `E = End_F(A)` of a principally polarized
abelian variety `A` of dimension `g` over `F ⊆ ℂ`, realized via its faithful real homology
representation `ρ : E →+* Mat_{2g}(ℝ)` in an orthonormal basis of `(H₁(A(ℂ), ℝ), ⟨·, ·⟩_λ)`. -/
structure RosatiEndOrder (g : ℕ) where
  /-- The integral endomorphism ring `E = End_F(A)`. -/
  E : Type
  /-- Ring structure on `E`. -/
  [ringE : Ring E]
  /-- The `ℤ`-rank `r = rank_ℤ E`. -/
  r : ℕ
  /-- `E` has positive `ℤ`-rank (at least `ℤ · 1`). -/
  hr_pos : 0 < r
  /-- A `ℤ`-basis of `E` of length `r`. -/
  basis : Module.Basis (Fin r) ℤ E
  /-- The Rosati involution `x ↦ x*` on `E`. -/
  star : E → E
  /-- Additivity of the Rosati involution. -/
  star_add : ∀ x y : E, star (x + y) = star x + star y
  /-- Anti-multiplicativity of the Rosati involution. -/
  star_mul : ∀ x y : E, star (x * y) = star y * star x
  /-- Involutivity of the Rosati involution. -/
  star_star : ∀ x : E, star (star x) = x
  /-- Faithful real homology representation `E ↪ Mat_{2g}(ℝ)`. -/
  ρ : E →+* Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ
  /-- Faithfulness of the homology representation. -/
  ρ_injective : Function.Injective ρ
  /-- Rosati involution agrees with transpose in an orthonormal basis of `H₁(A(ℂ), ℝ)`. -/
  ρ_star : ∀ x : E, ρ (star x) = (ρ x).transpose
  /-- The integral homology trace `tr : E → ℤ`. -/
  trInt : E → ℤ
  /-- Compatibility of `trInt` with the matrix trace on `H₁(A(ℂ), ℝ)`. -/
  trInt_eq : ∀ x : E, (trInt x : ℝ) = Matrix.trace (ρ x)

attribute [instance] RosatiEndOrder.ringE

variable {g : ℕ} (O : RosatiEndOrder g)

/-- The Rosati involution fixes `1`. -/
lemma RosatiEndOrder.star_one : O.star 1 = 1 := by
  apply O.ρ_injective
  rw [O.ρ_star, map_one, Matrix.transpose_one]

/-- The Rosati involution fixes `0`. -/
lemma RosatiEndOrder.star_zero : O.star 0 = 0 := by
  apply O.ρ_injective
  rw [O.ρ_star, map_zero, Matrix.transpose_zero]

/-- The Rosati involution preserves negation. -/
lemma RosatiEndOrder.star_neg (x : O.E) : O.star (-x) = -O.star x := by
  apply O.ρ_injective
  rw [O.ρ_star, map_neg, map_neg, O.ρ_star, Matrix.transpose_neg]

/-- The Rosati involution as a `ℤ`-linear map `E →ₗ[ℤ] E`. -/
def RosatiEndOrder.starLinearMap : O.E →ₗ[ℤ] O.E where
  toFun := O.star
  map_add' := O.star_add
  map_smul' n x := by
    apply O.ρ_injective
    rw [O.ρ_star, map_zsmul, Matrix.transpose_smul, RingHom.id_apply, map_zsmul, O.ρ_star]

/-- The integral Gram matrix of the ordinary trace pairing `(x, y) ↦ tr(x y)` in `O.basis`. -/
noncomputable def traceGram : Matrix (Fin O.r) (Fin O.r) ℤ :=
  Matrix.of fun i j => O.trInt (O.basis i * O.basis j)

/-- The integral Gram matrix of the positive Rosati trace pairing `(x, y) ↦ tr(x* y)`. -/
noncomputable def rosatiGram : Matrix (Fin O.r) (Fin O.r) ℤ :=
  Matrix.of fun i j => O.trInt (O.star (O.basis i) * O.basis j)

/-- The trace discriminant `δ(A/F) = |det(tr(e_i e_j))|`. -/
noncomputable def discriminant : ℕ :=
  (traceGram O).det.natAbs

/-- The squared Rosati norm `tr(x* x) ∈ ℤ` of an endomorphism `x ∈ E`. -/
def rosatiNormSq (x : O.E) : ℤ :=
  O.trInt (O.star x * x)

/-- The Euclidean Rosati norm `‖x‖ = √(tr(x* x))`. -/
noncomputable def rosatiNorm (x : O.E) : ℝ :=
  Real.sqrt (rosatiNormSq O x : ℝ)

/-- Entrywise Rosati transpose `(X*)_{ij} = (X_{ji})*` on `n × n` matrices over `E`. -/
def matStar {n : ℕ} (M : Matrix (Fin n) (Fin n) O.E) : Matrix (Fin n) (Fin n) O.E :=
  Matrix.of fun i j => O.star (M j i)

lemma matStar_one {n : ℕ} : matStar O (1 : Matrix (Fin n) (Fin n) O.E) = 1 := by
  ext i j
  simp only [matStar, Matrix.of_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp [O.star_one]
  · have hji : j ≠ i := Ne.symm h
    simp [h, hji, O.star_zero]

lemma matStar_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) O.E) :
    matStar O (A * B) = matStar O B * matStar O A := by
  ext i j
  simp only [matStar, Matrix.of_apply, Matrix.mul_apply]
  change O.starLinearMap (∑ k : Fin n, A j k * B k i) =
    ∑ k : Fin n, O.star (B k i) * O.star (A j k)
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact O.star_mul (A j k) (B k i)

lemma matStar_star {n : ℕ} (A : Matrix (Fin n) (Fin n) O.E) :
    matStar O (matStar O A) = A := by
  ext i j
  simp only [matStar, Matrix.of_apply, O.star_star]

/-- The real homology representation `Mat_3(E) →+* Mat_{3 × 2g}(ℝ)` on `V_ℝ^3`. -/
def rho3 : Matrix (Fin 3) (Fin 3) O.E →+*
    Matrix (Fin 3 × Fin (2 * g)) (Fin 3 × Fin (2 * g)) ℝ where
  toFun M := Matrix.of fun p q => O.ρ (M p.1 q.1) p.2 q.2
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

lemma rho3_matStar (M : Matrix (Fin 3) (Fin 3) O.E) :
    rho3 O (matStar O M) = (rho3 O M).transpose := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [rho3, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    matStar, Matrix.of_apply, Matrix.transpose_apply, O.ρ_star]

/-- A principal polarization `μ H` on `A^3` over `F`, represented by a positive self-adjoint
unit `H ∈ GL_3(E)`. -/
structure PrincipalPolarization where
  /-- The representing matrix `H = μ⁻¹ λ ∈ Mat_3(E)`. -/
  mat : Matrix (Fin 3) (Fin 3) O.E
  /-- Invertibility of `H` in `Mat_3(E)` (equivalently `H ∈ GL_3(E)`). -/
  isUnit : IsUnit mat
  /-- Self-adjointness `H* = H`. -/
  selfAdj : matStar O mat = mat
  /-- Positive definiteness of `H` on real homology `V_ℝ^3`. -/
  posDef : (rho3 O mat).PosDef

/-- The product principal polarization `μ` corresponding to `H = I`. -/
def productPolarization : PrincipalPolarization O where
  mat := 1
  isUnit := isUnit_one
  selfAdj := matStar_one O
  posDef := by
    rw [map_one]
    exact Matrix.PosDef.one

/-- `Aut_F(A^3) = GL_3(E)`-equivalence of principal polarizations on `A^3`:
`H₁` and `H₂` are equivalent iff `H₁ = f* H₂ f` for some `f ∈ GL_3(E)`. -/
def PolEquiv (H₁ H₂ : PrincipalPolarization O) : Prop :=
  ∃ f : (Matrix (Fin 3) (Fin 3) O.E)ˣ, matStar O f.val * H₂.mat * f.val = H₁.mat

lemma polEquiv_refl (H : PrincipalPolarization O) : PolEquiv O H H :=
  ⟨1, by simp [matStar_one]⟩

lemma polEquiv_symm {H₁ H₂ : PrincipalPolarization O} (h : PolEquiv O H₁ H₂) :
    PolEquiv O H₂ H₁ := by
  rcases h with ⟨f, hf⟩
  refine ⟨f⁻¹, ?_⟩
  rw [← hf]
  have h1 : matStar O (f⁻¹ : (Matrix (Fin 3) (Fin 3) O.E)ˣ).val * matStar O f.val = 1 := by
    rw [← matStar_mul, Units.mul_inv, matStar_one]
  calc
    matStar O (f⁻¹).val * (matStar O f.val * H₂.mat * f.val) * (f⁻¹).val
      = (matStar O (f⁻¹).val * matStar O f.val) * H₂.mat * (f.val * (f⁻¹).val) := by
          simp only [Matrix.mul_assoc]
    _ = 1 * H₂.mat * 1 := by rw [h1, Units.mul_inv]
    _ = H₂.mat := by simp

lemma polEquiv_trans {H₁ H₂ H₃ : PrincipalPolarization O}
    (h₁₂ : PolEquiv O H₁ H₂) (h₂₃ : PolEquiv O H₂ H₃) : PolEquiv O H₁ H₃ := by
  rcases h₁₂ with ⟨f, hf⟩
  rcases h₂₃ with ⟨g, hg⟩
  refine ⟨g * f, ?_⟩
  simp only [Units.val_mul, matStar_mul]
  calc
    matStar O f.val * matStar O g.val * H₃.mat * (g.val * f.val)
      = matStar O f.val * (matStar O g.val * H₃.mat * g.val) * f.val := by
          simp only [Matrix.mul_assoc]
    _ = matStar O f.val * H₂.mat * f.val := by rw [hg]
    _ = H₁.mat := hf

/-- Setoid of `Aut_F(A^3)`-equivalence classes of principal polarizations on `A^3`. -/
def polEquivSetoid : Setoid (PrincipalPolarization O) where
  r := PolEquiv O
  iseqv := ⟨polEquiv_refl O, polEquiv_symm O, polEquiv_trans O⟩

/-- Equivalence classes of principal polarizations on `A^3` over `F` modulo `Aut_F(A^3)`. -/
abbrev PolClass := Quotient (polEquivSetoid O)

/-- The number `π_F(A^3)` of `Aut_F(A^3)`-equivalence classes of principal polarizations on `A^3`. -/
noncomputable def polCount : ℕ :=
  Nat.card (PolClass O)

/-- The rational endomorphism algebra `D = ℚ ⊗_ℤ E`. -/
abbrev RatAlg := ℚ ⊗[ℤ] O.E

/-- Canonical ring map `E →+* D = ℚ ⊗_ℤ E`. -/
noncomputable def toQ : O.E →+* RatAlg O :=
  Algebra.TensorProduct.includeRight.toRingHom

/-- The Rosati involution extended `ℚ`-linearly to `D = ℚ ⊗_ℤ E`. -/
noncomputable def starQ : RatAlg O →+ RatAlg O :=
  (TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ) O.starLinearMap).toAddMonoidHom

/-- Entrywise map `Mat_n(E) →+* Mat_n(D)`. -/
noncomputable def matToQ {n : ℕ} :
    Matrix (Fin n) (Fin n) O.E →+* Matrix (Fin n) (Fin n) (RatAlg O) :=
  RingHom.mapMatrix (toQ O)

/-- Entrywise Rosati transpose on `Mat_n(D)`. -/
noncomputable def matStarQ {n : ℕ} (M : Matrix (Fin n) (Fin n) (RatAlg O)) :
    Matrix (Fin n) (Fin n) (RatAlg O) :=
  Matrix.of fun i j => starQ O (M j i)

/-- The `ℓ`-adic completion `ℤ_ℓ ⊗_ℤ E` for a prime `ℓ`. -/
abbrev PadicOrder (p : ℕ) [Fact p.Prime] := ℤ_[p] ⊗[ℤ] O.E

/-- Canonical ring map `E →+* ℤ_ℓ ⊗_ℤ E`. -/
noncomputable def toPadic (p : ℕ) [Fact p.Prime] : O.E →+* PadicOrder O p :=
  Algebra.TensorProduct.includeRight.toRingHom

/-- The Rosati involution extended `ℤ_ℓ`-linearly to `ℤ_ℓ ⊗_ℤ E`. -/
noncomputable def starPadic (p : ℕ) [Fact p.Prime] :
    PadicOrder O p →+ PadicOrder O p :=
  (TensorProduct.map (LinearMap.id : ℤ_[p] →ₗ[ℤ] ℤ_[p]) O.starLinearMap).toAddMonoidHom

/-- Entrywise map `Mat_n(E) →+* Mat_n(ℤ_ℓ ⊗_ℤ E)`. -/
noncomputable def matToPadic {n : ℕ} (p : ℕ) [Fact p.Prime] :
    Matrix (Fin n) (Fin n) O.E →+* Matrix (Fin n) (Fin n) (PadicOrder O p) :=
  RingHom.mapMatrix (toPadic O p)

/-- Entrywise Rosati transpose on `Mat_n(ℤ_ℓ ⊗_ℤ E)`. -/
noncomputable def matStarPadic {n : ℕ} (p : ℕ) [Fact p.Prime]
    (M : Matrix (Fin n) (Fin n) (PadicOrder O p)) :
    Matrix (Fin n) (Fin n) (PadicOrder O p) :=
  Matrix.of fun i j => starPadic O p (M j i)

lemma starQ_tmul (q : ℚ) (a : O.E) : starQ O (q ⊗ₜ[ℤ] a) = q ⊗ₜ[ℤ] O.star a := by
  exact TensorProduct.map_tmul (LinearMap.id : ℚ →ₗ[ℤ] ℚ) O.starLinearMap q a

lemma starQ_mul (x y : RatAlg O) : starQ O (x * y) = starQ O y * starQ O x := by
  induction x using TensorProduct.inductionOn with
  | tmul q a =>
    induction y using TensorProduct.inductionOn with
    | tmul r b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, starQ_tmul, starQ_tmul, starQ_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, O.star_mul, mul_comm q r]
    | add y₁ y₂ hy₁ hy₂ => simp [mul_add, add_mul, map_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => simp [add_mul, mul_add, map_add, hx₁, hx₂]

lemma starQ_toQ (x : O.E) : starQ O (toQ O x) = toQ O (O.star x) :=
  starQ_tmul O 1 x

lemma matStarQ_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) (RatAlg O)) :
    matStarQ O (A * B) = matStarQ O B * matStarQ O A := by
  ext i j
  simp only [matStarQ, Matrix.of_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact starQ_mul O (A j k) (B k i)

lemma matStarQ_matToQ {n : ℕ} (M : Matrix (Fin n) (Fin n) O.E) :
    matStarQ O (matToQ O M) = matToQ O (matStar O M) := by
  ext i j
  simp [matStarQ, matToQ, matStar, starQ_toQ]

lemma starPadic_tmul (p : ℕ) [Fact p.Prime] (q : ℤ_[p]) (a : O.E) :
    starPadic O p (q ⊗ₜ[ℤ] a) = q ⊗ₜ[ℤ] O.star a := by
  exact TensorProduct.map_tmul (LinearMap.id : ℤ_[p] →ₗ[ℤ] ℤ_[p]) O.starLinearMap q a

lemma starPadic_mul (p : ℕ) [Fact p.Prime] (x y : PadicOrder O p) :
    starPadic O p (x * y) = starPadic O p y * starPadic O p x := by
  induction x using TensorProduct.inductionOn with
  | tmul q a =>
    induction y using TensorProduct.inductionOn with
    | tmul r b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, starPadic_tmul, starPadic_tmul, starPadic_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, O.star_mul, mul_comm q r]
    | add y₁ y₂ hy₁ hy₂ => simp [mul_add, add_mul, map_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => simp [add_mul, mul_add, map_add, hx₁, hx₂]

lemma starPadic_toPadic (p : ℕ) [Fact p.Prime] (x : O.E) :
    starPadic O p (toPadic O p x) = toPadic O p (O.star x) :=
  starPadic_tmul O p 1 x

lemma matStarPadic_mul {n : ℕ} (p : ℕ) [Fact p.Prime]
    (A B : Matrix (Fin n) (Fin n) (PadicOrder O p)) :
    matStarPadic O p (A * B) = matStarPadic O p B * matStarPadic O p A := by
  ext i j
  simp only [matStarPadic, Matrix.of_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact starPadic_mul O p (A j k) (B k i)

lemma matStarPadic_matToPadic {n : ℕ} (p : ℕ) [Fact p.Prime]
    (M : Matrix (Fin n) (Fin n) O.E) :
    matStarPadic O p (matToPadic O p M) = matToPadic O p (matStar O M) := by
  ext i j
  simp [matStarPadic, matToPadic, matStar, starPadic_toPadic]

/-- Membership in the rational and integral local isometry genus of the product polarization `μ`:
`H = T* T` with `T ∈ GL_3(D)` and `H = S_ℓ* S_ℓ` with `S_ℓ ∈ GL_3(E ⊗_ℤ ℤ_ℓ)` for every prime `ℓ`. -/
def InProductGenus (H : PrincipalPolarization O) : Prop :=
  (∃ T : (Matrix (Fin 3) (Fin 3) (RatAlg O))ˣ,
    matStarQ O T.val * T.val = matToQ O H.mat) ∧
  (∀ (p : ℕ) [Fact p.Prime],
    ∃ S : (Matrix (Fin 3) (Fin 3) (PadicOrder O p))ˣ,
      matStarPadic O p S.val * S.val = matToPadic O p H.mat)

lemma inProductGenus_of_polEquiv {H₁ H₂ : PrincipalPolarization O}
    (heq : PolEquiv O H₁ H₂) (h₂ : InProductGenus O H₂) : InProductGenus O H₁ := by
  rcases heq with ⟨f, hf⟩
  rcases h₂ with ⟨⟨T, hT⟩, hloc⟩
  constructor
  · refine ⟨T * Units.map (matToQ O).toMonoidHom f, ?_⟩
    simp only [Units.val_mul, Units.coe_map, matStarQ_mul]
    calc
      matStarQ O (matToQ O f.val) * matStarQ O T.val * (T.val * matToQ O f.val)
        = matStarQ O (matToQ O f.val) * (matStarQ O T.val * T.val) * matToQ O f.val := by
            simp only [Matrix.mul_assoc]
      _ = matToQ O (matStar O f.val) * matToQ O H₂.mat * matToQ O f.val := by
            rw [hT, matStarQ_matToQ]
      _ = matToQ O (matStar O f.val * H₂.mat * f.val) := by simp only [map_mul]
      _ = matToQ O H₁.mat := by rw [hf]
  · intro p _
    rcases hloc p with ⟨S, hS⟩
    refine ⟨S * Units.map (matToPadic O p).toMonoidHom f, ?_⟩
    simp only [Units.val_mul, Units.coe_map, matStarPadic_mul]
    calc
      matStarPadic O p (matToPadic O p f.val) * matStarPadic O p S.val *
          (S.val * matToPadic O p f.val)
        = matStarPadic O p (matToPadic O p f.val) * (matStarPadic O p S.val * S.val) *
            matToPadic O p f.val := by
            simp only [Matrix.mul_assoc]
      _ = matToPadic O p (matStar O f.val) * matToPadic O p H₂.mat * matToPadic O p f.val := by
            rw [hS, matStarPadic_matToPadic]
      _ = matToPadic O p (matStar O f.val * H₂.mat * f.val) := by simp only [map_mul]
      _ = matToPadic O p H₁.mat := by rw [hf]

/-- Product-genus predicate descended to `Aut_F(A^3)`-equivalence classes. -/
def InProductGenusClass : PolClass O → Prop :=
  Quotient.lift (InProductGenus O) fun _ _ h =>
    propext ⟨fun h₁ => inProductGenus_of_polEquiv O (polEquiv_symm O h) h₁,
      fun h₂ => inProductGenus_of_polEquiv O h h₂⟩

/-- The number `U(A/F)` of equivalence classes in the local isometry genus of `μ`. -/
noncomputable def productGenusCount : ℕ :=
  Nat.card { c : PolClass O // InProductGenusClass O c }

/-- The `E`-valued Hermitian pairing `x* H y ∈ E` on column vectors `x, y ∈ E^3`. -/
def colPairing (H : Matrix (Fin 3) (Fin 3) O.E) (x y : Fin 3 → O.E) : O.E :=
  ∑ i : Fin 3, ∑ j : Fin 3, O.star (x i) * H i j * y j

/-- The integral symmetric bilinear pairing `β_H(x, y) = tr(x* H y)` on `E^3`. -/
def betaH (H : PrincipalPolarization O) (x y : Fin 3 → O.E) : ℤ :=
  O.trInt (colPairing O H.mat x y)

/-- The canonical `ℤ`-basis of `E^3` of size `b = 3 r`, indexed by `Fin 3 × Fin O.r`. -/
noncomputable def cubeBasis : Module.Basis (Fin 3 × Fin O.r) ℤ (Fin 3 → O.E) :=
  Module.Basis.ofEquivFun
    { toFun := fun v p => O.basis.repr (v p.1) p.2
      map_add' := fun u v => by ext ⟨k, i⟩; simp
      map_smul' := fun c u => by
        ext ⟨k, i⟩
        simp only [Pi.smul_apply, LinearEquiv.map_smul, Finsupp.coe_smul, smul_eq_mul,
          RingHom.id_apply]
      invFun := fun f k => O.basis.equivFun.symm (fun i => f (k, i))
      left_inv := fun v => by ext k; exact O.basis.equivFun.symm_apply_apply (v k)
      right_inv := fun f => by
        ext ⟨k, i⟩
        exact congr_fun (O.basis.equivFun.apply_symm_apply (fun j => f (k, j))) i }

/-- The Gram matrix of `β_H` in the standard `ℤ`-basis `cubeBasis O` of `E^3`. -/
noncomputable def betaHGram (H : PrincipalPolarization O) :
    Matrix (Fin 3 × Fin O.r) (Fin 3 × Fin O.r) ℤ :=
  Matrix.of fun p q => betaH O H (cubeBasis O p) (cubeBasis O q)

/-- The upper-bound constant `C_0 = 2^{b^2} δ^{3/2}` with `b = 3 r`. -/
noncomputable def C0 : ℝ :=
  (2 : ℝ) ^ ((3 * O.r) ^ 2) * Real.sqrt ((discriminant O : ℝ) ^ 3)

end ColemanCube
