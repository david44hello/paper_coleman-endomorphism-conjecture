/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ColemanCube.Defs.RosatiOrder
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

@[expose] public section

/-!
# Arithmetic-Geometry Interface and Cited Literature Hypotheses (Sections 5–6)

Packages:
1. `ArithmeticGeomContext`: the A4 arithmetic-geometry primitives not present in Mathlib
   (number fields, algebraic varieties, Siegel moduli spaces `A_h(N)`, abelian varieties,
   principally polarized abelian varieties, `N`-torsion, symplectic Weil pairing, and
   Galois actions / descent).
2. `WeakBombieriLang`: Conjecture 1.1 verbatim.
3. Explicit A2 hypothesis structures for the five cited published theorems:
   - `CitedUniformityInput` (`[AV96, Theorem 1.7]`, `[Abr97, Theorem 0.1]`, `[Bre22, proof of Theorem B]`; refereed)
   - `CitedBrunebarbe` (`[Bru20, Theorem 1.4]`; refereed)
   - `CitedZarhinTrick` (`[Zar23, Theorem 1.1(ii)]`; refereed)
   - `CitedOSZRingFiniteness` (`[OSZ21, Proposition 3.2 and proof of Theorem 3.4]`; refereed)

Every deduction of Sections 5 and 6 (Lemma 5.1, Corollary 5.2, Lemma 5.3, Proposition 5.4,
orthogonal trace splitting, and Theorem 1.2) is proved in Lean from these explicit interfaces
rather than assumed.
-/

namespace ColemanCube

/-- A free finite-rank `ℤ`-ring with a cyclic symmetric nondegenerate integral trace pairing,
representing `End_F(A)` for an arbitrary (not necessarily principally polarized) abelian variety. -/
structure IntegralTraceOrder where
  /-- The underlying integral endomorphism ring `E = End_F(A)`. -/
  E : Type
  /-- Ring structure on `E`. -/
  [ringE : Ring E]
  /-- The `ℤ`-rank `r = rank_ℤ E`. -/
  r : ℕ
  /-- `E` has positive `ℤ`-rank. -/
  hr_pos : 0 < r
  /-- A `ℤ`-basis of `E`. -/
  basis : Module.Basis (Fin r) ℤ E
  /-- The integral homology trace `tr : E → ℤ`. -/
  trInt : E → ℤ
  /-- Additivity of trace. -/
  tr_add : ∀ x y : E, trInt (x + y) = trInt x + trInt y
  /-- Cyclicity `tr(x y) = tr(y x)`. -/
  tr_mul_comm : ∀ x y : E, trInt (x * y) = trInt (y * x)
  /-- Nondegeneracy of the trace pairing (`[OSZ21, Lemma 3.1]`). -/
  traceDet_ne_zero :
    (Matrix.of fun i j : Fin r => trInt (basis i * basis j)).det ≠ 0

attribute [instance] IntegralTraceOrder.ringE

/-- Trace discriminant `δ = |det(tr(e_i e_j))|` of an `IntegralTraceOrder`. -/
noncomputable def IntegralTraceOrder.discriminant (R : IntegralTraceOrder) : ℕ :=
  (Matrix.of fun i j : Fin R.r => R.trInt (R.basis i * R.basis j)).det.natAbs

/-- Two integral endomorphism orders have isomorphic underlying rings. -/
def RingIsoClassEquiv (R₁ R₂ : IntegralTraceOrder) : Prop :=
  Nonempty (R₁.E ≃+* R₂.E)

/-- A4 arithmetic-geometry primitives for number fields, varieties, abelian varieties,
`N`-torsion with Weil pairing, Siegel moduli spaces `A_h(N)`, and Galois descent. -/
structure ArithmeticGeomContext where
  /-- Number fields (finite extensions of `ℚ` with a fixed embedding into `ℂ`). -/
  NumField : Type
  /-- Degree `[K : ℚ]`. -/
  deg : NumField → ℕ
  /-- Every number field has positive degree over `ℚ`. -/
  deg_pos : ∀ K : NumField, 0 < deg K
  /-- Subfield inclusion `k ⊆ L`. -/
  Subfield : NumField → NumField → Prop
  /-- Relative degree `[L : k]` when `k ⊆ L`. -/
  relDeg : ∀ {k L : NumField}, Subfield k L → ℕ
  /-- Multiplicativity of degrees `[L : ℚ] = [k : ℚ] · [L : k]`. -/
  deg_mul : ∀ {k L : NumField} (h : Subfield k L), deg L = deg k * relDeg h
  /-- Positive relative degree. -/
  relDeg_pos : ∀ {k L : NumField} (h : Subfield k L), 0 < relDeg h
  /-- Cyclotomic number field `k_0 = ℚ(ζ_N)`. -/
  cyclotomic : ℕ → NumField

  /-- Algebraic varieties over a number field `k`. -/
  Variety : NumField → Type
  /-- Smooth projective geometrically integral variety over `k`. -/
  IsSmoothProjGeomIntegral : ∀ {k : NumField}, Variety k → Prop
  /-- Variety of general type. -/
  IsGeneralType : ∀ {k : NumField}, Variety k → Prop
  /-- Variety of positive dimension (`dim X ≥ 1`). -/
  PosDim : ∀ {k : NumField}, Variety k → Prop
  /-- Geometrically integral quasi-projective variety over `k`. -/
  IsGeomIntegralQuasiProj : ∀ {k : NumField}, Variety k → Prop
  /-- Integral variety over `k`. -/
  IsIntegral : ∀ {k : NumField}, Variety k → Prop
  /-- Geometrically integral predicate on an integral variety. -/
  IsGeomIntegral : ∀ {k : NumField}, Variety k → Prop
  /-- Every positive-dimensional geometric subvariety is of general type (geometrically Mordellic). -/
  EveryPosDimGeomSubvarietyGeneralType : ∀ {k : NumField}, Variety k → Prop
  /-- `L`-rational points `Y(L)` for `k ⊆ L`. -/
  Points : ∀ {k : NumField}, Variety k → (L : NumField) → Subfield k L → Type
  /-- Rational points `X(k)` are not Zariski dense in `X`. -/
  NotZariskiDense : ∀ {k : NumField}, Variety k → Prop

  /-- A zero-dimensional geometrically integral variety has at most one `L`-rational point. -/
  zero_dim_points_le_one : ∀ {k : NumField} (Y : Variety k),
    IsGeomIntegralQuasiProj Y → ¬ PosDim Y →
    ∀ (L : NumField) (h : Subfield k L), Finite (Points Y L h) ∧ Nat.card (Points Y L h) ≤ 1
  /-- Characteristic-zero reduction for integral varieties of general type:
  (i) if `V` is geometrically integral, passing to a smooth projective model `X` yields
      non-density of `V(k)` from non-density of `X(k)`;
  (ii) if `V` is integral in characteristic zero but not geometrically integral, `V(k)` lies
       in the proper singular locus, hence is not Zariski dense. -/
  smooth_proj_model_of_geom_integral : ∀ {k : NumField} (V : Variety k),
    IsIntegral V → IsGeomIntegral V → IsGeneralType V → PosDim V →
    ∃ X : Variety k, IsSmoothProjGeomIntegral X ∧ IsGeneralType X ∧ PosDim X ∧
      (NotZariskiDense X → NotZariskiDense V)
  not_zariski_dense_of_not_geom_integral : ∀ {k : NumField} (V : Variety k),
    IsIntegral V → ¬ IsGeomIntegral V → PosDim V → NotZariskiDense V

  /-- Fine Siegel moduli space `A_h(N)` over `k_0 = ℚ(ζ_N)` for `h ≥ 1`, `N ≥ 3`. -/
  siegelModuli : (h N : ℕ) → Variety (cyclotomic N)
  /-- Over `k_0 = ℚ(ζ_N)` for `h ≥ 1` and `N ≥ 3` (neat congruence subgroup `Γ_h(N)`),
  `A_h(N)` is a smooth, quasi-projective, geometrically integral variety. -/
  siegel_geom_integral : ∀ h N : ℕ, 0 < h → 3 ≤ N →
    IsGeomIntegralQuasiProj (siegelModuli h N)

  /-- Intermediate fields `K ⊆ F ⊆ K̄` for a number field `K`. -/
  IntermField : NumField → Type
  /-- The ground field `F = K`. -/
  groundField : (K : NumField) → IntermField K
  /-- The algebraic closure `F = K̄`. -/
  algClosure : (K : NumField) → IntermField K

  /-- Arbitrary abelian varieties of dimension `g` over a number field `K`. -/
  AbVar : ℕ → NumField → Type
  /-- Existence of a `K`-polarization on an abelian variety `A/K` (input to Zarhin's trick). -/
  HasPolarization : ∀ {g : ℕ} {K : NumField}, AbVar g K → Prop
  /-- Every abelian variety over a number field carries a `K`-polarization (projectivity). -/
  abVar_has_polarization : ∀ {g : ℕ} {K : NumField} (A : AbVar g K), HasPolarization A
  /-- The Zarhin product abelian variety `(A × A^∨)^4` of dimension `8 g` over `K`. -/
  zarhinProduct : ∀ {g : ℕ} {K : NumField}, AbVar g K → AbVar (8 * g) K
  /-- Principally polarized abelian varieties of dimension `a` over a number field `K`. -/
  PPAV : ℕ → NumField → Type
  /-- Underlying abelian variety of a PPAV. -/
  ppavToAbVar : ∀ {a : ℕ} {K : NumField}, PPAV a K → AbVar a K

  /-- Integral endomorphism ring `End_F(A)` with its trace pairing and discriminant. -/
  endOrder : ∀ {g : ℕ} {K : NumField}, AbVar g K → IntermField K → IntegralTraceOrder
  /-- Rank bound `r ≤ 2 g^2` via the analytic representation `End_F(A) ⊗ ℝ ↪ Mat_g(ℂ)`. -/
  endOrder_rank_le : ∀ {g : ℕ} {K : NumField} (A : AbVar g K) (F : IntermField K),
    (endOrder A F).r ≤ 2 * g ^ 2
  /-- Projection idempotent `e ∈ End_F((A × A^∨)^4)` onto the first `A`-factor, identifying
  `End_F(A)` via a non-unital ring embedding `ι : End_F(A) →ₙ+* End_F((A × A^∨)^4)` with
  image `e End_F((A × A^∨)^4) e` and preserving the homology trace with multiplicity one. -/
  zarhinCorner : ∀ {g : ℕ} {K : NumField} (A : AbVar g K) (F : IntermField K),
    ∃ (e : (endOrder (zarhinProduct A) F).E)
      (ι : (endOrder A F).E →ₙ+* (endOrder (zarhinProduct A) F).E),
      e * e = e ∧
      Function.Injective ι ∧
      (∀ x, (∃ u, ι u = x) ↔ e * x * e = x) ∧
      (∀ u v, (endOrder (zarhinProduct A) F).trInt (ι u * ι v) =
        (endOrder A F).trInt (u * v))

  /-- Rosati endomorphism order of a principally polarized abelian variety `P/K` over `K ⊆ F ⊆ K̄`. -/
  rosatiOrder : ∀ {a : ℕ} {K : NumField}, PPAV a K → IntermField K → RosatiEndOrder a
  /-- The underlying ring of `rosatiOrder P F` agrees with `endOrder (ppavToAbVar P) F`. -/
  rosatiOrder_rank_eq : ∀ {a : ℕ} {K : NumField} (P : PPAV a K) (F : IntermField K),
    (rosatiOrder P F).r = (endOrder (ppavToAbVar P) F).r
  /-- The trace discriminant of `rosatiOrder P F` equals that of `endOrder (ppavToAbVar P) F`. -/
  rosatiOrder_disc_eq : ∀ {a : ℕ} {K : NumField} (P : PPAV a K) (F : IntermField K),
    discriminant (rosatiOrder P F) = (endOrder (ppavToAbVar P) F).discriminant

  /-- Torsion field `L = K(P[N])` for a PPAV `P/K` and integer `N ≥ 1`. -/
  torsionField : ∀ {a : ℕ} {K : NumField}, PPAV a K → ℕ → NumField
  /-- `K ⊆ K(P[N])`. -/
  ground_sub_torsionField : ∀ {a : ℕ} {K : NumField} (P : PPAV a K) (N : ℕ),
    Subfield K (torsionField P N)
  /-- Weil pairing nondegeneracy implies `k_0 = ℚ(ζ_N) ⊆ K(P[N])` for `a ≥ 1`, `N ≥ 1`. -/
  cyclotomic_sub_torsionField : ∀ {a : ℕ} {K : NumField} (P : PPAV a K) (N : ℕ),
    0 < a → 0 < N → Subfield (cyclotomic N) (torsionField P N)
  /-- Galois representation `Gal(K(P[N])/K) ↪ GL_{2a}(ℤ/Nℤ)` bounds the relative degree
  `[K(P[N]) : K] ≤ |GL_{2a}(ℤ/Nℤ)|`. -/
  relDeg_torsionField_le : ∀ {a : ℕ} {K : NumField} (P : PPAV a K) (N : ℕ),
    0 < N →
    relDeg (ground_sub_torsionField P N) ≤
      Nat.card (Matrix.GeneralLinearGroup (Fin (2 * a)) (ZMod N))

  /-- Galois group `Gal(K̄/F)` for any intermediate field `K ⊆ F ⊆ K̄`. -/
  GalGroup : ∀ {K : NumField}, IntermField K → Type
  /-- Galois action on the geometric endomorphism lattice `End_{K̄}(P)` (as matrices in `GL_s(ℤ)`
  of finite order). -/
  galEndMatrix : ∀ {a : ℕ} {K : NumField} (P : PPAV a K),
    GalGroup (groundField K) → Matrix (Fin (rosatiOrder P (algClosure K)).r)
      (Fin (rosatiOrder P (algClosure K)).r) ℤ
  /-- Every element of `Gal(K̄/K)` acts with finite order on `End_{K̄}(P)`. -/
  galEndMatrix_finite_order : ∀ {a : ℕ} {K : NumField} (P : PPAV a K)
    (τ : GalGroup (groundField K)), ∃ k > 0, (galEndMatrix P τ) ^ k = 1
  /-- Subgroup predicate for `τ ∈ Gal(K̄/K(P[N])) ⊆ Gal(K̄/K)`. -/
  inGalTorsion : ∀ {a : ℕ} {K : NumField}, PPAV a K → ℕ →
    GalGroup (groundField K) → Prop
  /-- Since `End_{K̄}(P)/3 End_{K̄}(P) ↪ End(P[3])` and `Gal(K̄/K(P[N]))` fixes `P[3]` pointwise
  for `3 ∣ N`, its action matrix is congruent to `I (mod 3)`. -/
  galEndMatrix_mod3 : ∀ {a : ℕ} {K : NumField} (P : PPAV a K) {N : ℕ},
    3 ∣ N → ∀ τ, inGalTorsion P N τ →
      ∀ i j, (3 : ℤ) ∣ (galEndMatrix P τ - 1) i j
  /-- Predicate that every geometric endomorphism of `P` is defined over `K(P[N])`, equivalent to
  trivial action of `Gal(K̄/K(P[N]))` on `End_{K̄}(P)`. -/
  allGeomEndDefinedOverTorsion : ∀ {a : ℕ} {K : NumField}, PPAV a K → ℕ → Prop
  /-- Trivial matrix action of `Gal(K̄/K(P[N]))` implies every geometric endomorphism is defined
  over `K(P[N])`. -/
  allGeomEndDefinedOverTorsion_of_trivial : ∀ {a : ℕ} {K : NumField} (P : PPAV a K) (N : ℕ),
    (∀ τ, inGalTorsion P N τ → galEndMatrix P τ = 1) → allGeomEndDefinedOverTorsion P N

  /-- Inclusion of `End_F(P)` into `End_{K̄}(P)` as a ring homomorphism commuting with Rosati
  involution and the real homology representation on `H₁(P(ℂ), ℝ)`. -/
  endIncludeGeom : ∀ {a : ℕ} {K : NumField} (P : PPAV a K) (F : IntermField K),
    (rosatiOrder P F).E →+* (rosatiOrder P (algClosure K)).E
  /-- Compatibility of `End_F(P) ↪ End_{K̄}(P)` with the real homology representation. -/
  endIncludeGeom_rho : ∀ {a : ℕ} {K : NumField} (P : PPAV a K) (F : IntermField K) (x),
    (rosatiOrder P (algClosure K)).ρ (endIncludeGeom P F x) = (rosatiOrder P F).ρ x

  /-- Galois action of `τ ∈ Gal(K̄/F)` on `Mat_3(End_{K̄}(P))` (entrywise ring automorphism). -/
  galActMat3 : ∀ {a : ℕ} {K : NumField} (P : PPAV a K) (F : IntermField K),
    GalGroup F → Matrix (Fin 3) (Fin 3) (rosatiOrder P (algClosure K)).E →+*
      Matrix (Fin 3) (Fin 3) (rosatiOrder P (algClosure K)).E
  /-- Galois action commutes with Rosati transpose. -/
  galActMat3_star : ∀ {a : ℕ} {K : NumField} (P : PPAV a K) (F : IntermField K)
    (τ : GalGroup F) (M),
    galActMat3 P F τ (matStar (rosatiOrder P (algClosure K)) M) =
      matStar (rosatiOrder P (algClosure K)) (galActMat3 P F τ M)
  /-- Matrices with entries in `End_F(P)` are fixed by `Gal(K̄/F)`. -/
  galActMat3_fixed_of_F : ∀ {a : ℕ} {K : NumField} (P : PPAV a K) (F : IntermField K)
    (τ : GalGroup F) (M : Matrix (Fin 3) (Fin 3) (rosatiOrder P F).E),
    galActMat3 P F τ (RingHom.mapMatrix (endIncludeGeom P F) M) =
      RingHom.mapMatrix (endIncludeGeom P F) M
  /-- Galois descent: a matrix in `GL_3(End_{K̄}(P))` fixed by all `τ ∈ Gal(K̄/F)` descends to
  `GL_3(End_F(P))`. -/
  galois_descent_gl3 : ∀ {a : ℕ} {K : NumField} (P : PPAV a K) (F : IntermField K)
    (f : (Matrix (Fin 3) (Fin 3) (rosatiOrder P (algClosure K)).E)ˣ),
    (∀ τ : GalGroup F, galActMat3 P F τ f.val = f.val) →
    ∃ fF : (Matrix (Fin 3) (Fin 3) (rosatiOrder P F).E)ˣ,
      RingHom.mapMatrix (endIncludeGeom P F) fF.val = f.val

  /-- `N`-torsion group `P^3[N]` and Weil pairing `e_{μ, N}` for `P/K`, `N ≥ 1`. -/
  TorsionCube : ∀ {a : ℕ} {K : NumField}, PPAV a K → ℕ → Type
  /-- Values of the Weil pairing (abstract `μ_N`). -/
  RootsOfUnity : ℕ → Type
  /-- Product-polarization Weil pairing `e_{μ, N} : P^3[N] × P^3[N] → μ_N`. -/
  weilPairing : ∀ {a : ℕ} {K : NumField} (P : PPAV a K) (N : ℕ),
    TorsionCube P N → TorsionCube P N → RootsOfUnity N
  /-- Action of `Mat_3(End_{K̄}(P))` on `P^3[N]`. -/
  actTorsion : ∀ {a : ℕ} {K : NumField} (P : PPAV a K) (N : ℕ),
    Matrix (Fin 3) (Fin 3) (rosatiOrder P (algClosure K)).E → TorsionCube P N → TorsionCube P N
  /-- `I` acts as identity on `P^3[N]`. -/
  actTorsion_one : ∀ {a : ℕ} {K : NumField} (P : PPAV a K) (N : ℕ) (x : TorsionCube P N),
    actTorsion P N 1 x = x
  /-- Multiplicativity of the action on `P^3[N]`. -/
  actTorsion_mul : ∀ {a : ℕ} {K : NumField} (P : PPAV a K) (N : ℕ) (A B) (x : TorsionCube P N),
    actTorsion P N (A * B) x = actTorsion P N A (actTorsion P N B x)
  /-- Congruence mod `N`: if `A - B ∈ N Mat_3(End_{K̄}(P))`, then `A` and `B` induce the same
  map on `P^3[N]`. -/
  actTorsion_congr : ∀ {a : ℕ} {K : NumField} (P : PPAV a K) (N : ℕ) (A B),
    (∃ Q : Matrix (Fin 3) (Fin 3) (rosatiOrder P (algClosure K)).E, A - B = (N : ℤ) • Q) →
    ∀ x : TorsionCube P N, actTorsion P N A x = actTorsion P N B x
  /-- Rosati adjoint property for the Weil pairing: `e_{μ, N}(x, M* y) = e_{μ, N}(M x, y)`. -/
  weilPairing_adjoint : ∀ {a : ℕ} {K : NumField} (P : PPAV a K) (N : ℕ) (M)
    (x y : TorsionCube P N),
    weilPairing P N x (actTorsion P N (matStar (rosatiOrder P (algClosure K)) M) y) =
      weilPairing P N (actTorsion P N M x) y

  /-- Polarized automorphisms of `(P^3_{K̄}, μ H)` embed into integral homology matrices `GL_{6a}(ℤ)`
  of finite order; acting trivially on `P^3[3]` makes the matrix congruent to `I (mod 3)`. -/
  polAutHomologyMatrix : ∀ {a : ℕ} {K : NumField} (P : PPAV a K)
    (H : PrincipalPolarization (rosatiOrder P (algClosure K))),
    (g : (Matrix (Fin 3) (Fin 3) (rosatiOrder P (algClosure K)).E)ˣ) →
    matStar (rosatiOrder P (algClosure K)) g.val * H.mat * g.val = H.mat →
    Matrix (Fin (6 * a)) (Fin (6 * a)) ℤ
  polAutHomologyMatrix_injective_one : ∀ {a : ℕ} {K : NumField} (P : PPAV a K)
    (H : PrincipalPolarization (rosatiOrder P (algClosure K)))
    (g : (Matrix (Fin 3) (Fin 3) (rosatiOrder P (algClosure K)).E)ˣ)
    (hg : matStar (rosatiOrder P (algClosure K)) g.val * H.mat * g.val = H.mat),
    polAutHomologyMatrix P H g hg = 1 → g.val = 1
  polAutHomologyMatrix_finite_order : ∀ {a : ℕ} {K : NumField} (P : PPAV a K)
    (H : PrincipalPolarization (rosatiOrder P (algClosure K)))
    (g : (Matrix (Fin 3) (Fin 3) (rosatiOrder P (algClosure K)).E)ˣ)
    (hg : matStar (rosatiOrder P (algClosure K)) g.val * H.mat * g.val = H.mat),
    ∃ k > 0, (polAutHomologyMatrix P H g hg) ^ k = 1
  polAutHomologyMatrix_mod3_of_trivial_torsion : ∀ {a : ℕ} {K : NumField} (P : PPAV a K)
    (H : PrincipalPolarization (rosatiOrder P (algClosure K)))
    (g : (Matrix (Fin 3) (Fin 3) (rosatiOrder P (algClosure K)).E)ˣ)
    (hg : matStar (rosatiOrder P (algClosure K)) g.val * H.mat * g.val = H.mat)
    {N : ℕ}, 3 ∣ N → (∀ x : TorsionCube P N, actTorsion P N g.val x = x) →
    ∀ i j, (3 : ℤ) ∣ (polAutHomologyMatrix P H g hg - 1) i j

  /-- Compatibility of `Gal(K̄/F)` with the action on `P^3[N]`: if `f` agrees on `P^3[N]` with a
  matrix in `Mat_3(End_F(P))`, then `f^τ` induces the same map on `P^3[N]` as `f`. -/
  actTorsion_galAct_eq_of_eq_F : ∀ {a : ℕ} {K : NumField} (P : PPAV a K) (F : IntermField K)
    (N : ℕ) (f : Matrix (Fin 3) (Fin 3) (rosatiOrder P (algClosure K)).E)
    (M : Matrix (Fin 3) (Fin 3) (rosatiOrder P F).E),
    (∀ x : TorsionCube P N, actTorsion P N f x =
      actTorsion P N (RingHom.mapMatrix (endIncludeGeom P F) M) x) →
    ∀ (τ : GalGroup F) (x : TorsionCube P N),
      actTorsion P N (galActMat3 P F τ f) x = actTorsion P N f x

  /-- A base symplectic level-`N` marking `α : (ℤ/Nℤ)^{6a} ≃ P^3[N]` for `(P^3, μ)` over `L`
  for `N ≥ 1`. -/
  baseMarking : ∀ {a : ℕ} {K : NumField} (P : PPAV a K) (N : ℕ), 0 < N →
    (Fin (6 * a) → ZMod N) ≃ TorsionCube P N
  /-- Fine moduli map sending a principally polarized triple `(P^3, μ H, α_H)` (defined over
  `L = K(P[N])` with `N ≥ 3` and symplectic marking `α_H` for `e_{μ H, N}`) to an `L`-rational
  point of `A_{3a}(N)(L)`. -/
  siegelPoint : ∀ {a : ℕ} {K : NumField} (P : PPAV a K) (N : ℕ)
    (ha : 0 < a) (_hN3 : 3 ≤ N) (hN : 0 < N)
    (_hEnd : allGeomEndDefinedOverTorsion P N)
    (H : PrincipalPolarization (rosatiOrder P (algClosure K)))
    (αH : (Fin (6 * a) → ZMod N) ≃ TorsionCube P N)
    (_hSymp : ∀ u v, weilPairing P N (αH u) (actTorsion P N H.mat (αH v)) =
      weilPairing P N (baseMarking P N hN u) (baseMarking P N hN v)),
    Points (siegelModuli (3 * a) N) (torsionField P N) (cyclotomic_sub_torsionField P N ha hN)
  /-- Fine moduli injectivity (`N ≥ 3`): two triples giving the same point in `A_{3a}(N)(L)`
  yield a geometric polarized isomorphism `f ∈ GL_3(End_{K̄}(P))` with `f* H₂ f = H₁`
  intertwining their level-`N` markings. -/
  siegelPoint_eq_imp_iso : ∀ {a : ℕ} {K : NumField} (P : PPAV a K) (N : ℕ)
    (ha : 0 < a) (hN3 : 3 ≤ N) (hN : 0 < N)
    (hEnd : allGeomEndDefinedOverTorsion P N)
    (H₁ H₂ : PrincipalPolarization (rosatiOrder P (algClosure K)))
    (α₁ α₂ : (Fin (6 * a) → ZMod N) ≃ TorsionCube P N)
    (hS₁ : ∀ u v, weilPairing P N (α₁ u) (actTorsion P N H₁.mat (α₁ v)) =
      weilPairing P N (baseMarking P N hN u) (baseMarking P N hN v))
    (hS₂ : ∀ u v, weilPairing P N (α₂ u) (actTorsion P N H₂.mat (α₂ v)) =
      weilPairing P N (baseMarking P N hN u) (baseMarking P N hN v)),
    siegelPoint P N ha hN3 hN hEnd H₁ α₁ hS₁ = siegelPoint P N ha hN3 hN hEnd H₂ α₂ hS₂ →
    ∃ f : (Matrix (Fin 3) (Fin 3) (rosatiOrder P (algClosure K)).E)ˣ,
      matStar (rosatiOrder P (algClosure K)) f.val * H₂.mat * f.val = H₁.mat ∧
      ∀ u, actTorsion P N f.val (α₁ u) = α₂ u

/-- Conjecture 1.1 (Weak Bombieri–Lang over number fields):
For every smooth projective geometrically integral variety `X` of general type and positive
dimension over a number field `k`, the set `X(k)` is not Zariski dense in `X`. -/
def WeakBombieriLang (ctx : ArithmeticGeomContext) : Prop :=
  ∀ (k : ctx.NumField) (X : ctx.Variety k),
    ctx.IsSmoothProjGeomIntegral X → ctx.IsGeneralType X → ctx.PosDim X → ctx.NotZariskiDense X

/-- Cited A2 hypothesis (`[AV96, Theorem 1.7]`, `[Abr97, Theorem 0.1]`,
`[Bre22, proof of Theorem B]`, all refereed): for a fixed geometrically Mordellic variety `Y` of
positive dimension over a number field `k` satisfying weak Bombieri–Lang for all integral varieties
of general type, `# Y(L)` is uniformly bounded across all extensions `L / k` of exact degree `e`. -/
structure CitedUniformityInput (ctx : ArithmeticGeomContext) : Prop where
  uniform_pos_dim :
    (∀ (K : ctx.NumField) (V : ctx.Variety K),
      ctx.IsIntegral V → ctx.IsGeneralType V → ctx.PosDim V → ctx.NotZariskiDense V) →
    ∀ (k : ctx.NumField) (Y : ctx.Variety k),
      ctx.IsGeomIntegralQuasiProj Y →
      ctx.EveryPosDimGeomSubvarietyGeneralType Y →
      ctx.PosDim Y →
      ∀ (e : ℕ), 0 < e →
      ∃ C : ℕ, ∀ (L : ctx.NumField) (h : ctx.Subfield k L),
        ctx.relDeg h = e → Finite (ctx.Points Y L h) ∧ Nat.card (ctx.Points Y L h) ≤ C

/-- Cited A2 hypothesis (`[Bru20, Theorem 1.4]`, refereed): for `h ≥ 1` and `N > 12 h` divisible
by `3`, every positive-dimensional geometric subvariety of `A_h(N)` is of general type. -/
structure CitedBrunebarbe (ctx : ArithmeticGeomContext) : Prop where
  siegel_mordellic : ∀ h N : ℕ, 0 < h → 12 * h < N → 3 ∣ N →
    ctx.EveryPosDimGeomSubvarietyGeneralType (ctx.siegelModuli h N)

/-- Cited A2 hypothesis (`[Zar23, Theorem 1.1(ii)]`, with endomorphism order `ℤ`, refereed):
given an abelian variety `A` of dimension `g` over a number field `K` carrying a `K`-polarization,
the product `(A × A^∨)^4` of dimension `8 g` carries a principal polarization defined over `K`. -/
structure CitedZarhinTrick (ctx : ArithmeticGeomContext) : Prop where
  zarhin_ppav : ∀ {g : ℕ} {K : ctx.NumField} (A : ctx.AbVar g K),
    ctx.HasPolarization A →
    ∃ P : ctx.PPAV (8 * g) K, ctx.ppavToAbVar P = ctx.zarhinProduct A

/-- Cited A2 hypothesis (`[OSZ21, Proposition 3.2 and proof of Theorem 3.4]`, refereed):
for fixed `g ≥ 1`, `d ≥ 1`, and uniform trace-discriminant bound `B`, only finitely many ring
isomorphism classes occur among `End_{K̄}(A)` and among `End_K(A)` as `A` ranges over
`g`-dimensional abelian varieties over number fields `K` with `[K : ℚ] ≤ d` and `δ(A/F) ≤ B`. -/
structure CitedOSZRingFiniteness (ctx : ArithmeticGeomContext) : Prop where
  finite_geom_ring_classes : ∀ (g d B : ℕ), 0 < g → 0 < d →
    ∃ (n : ℕ) (reps : Fin n → IntegralTraceOrder),
      ∀ (K : ctx.NumField) (A : ctx.AbVar g K),
        ctx.deg K ≤ d → (ctx.endOrder A (ctx.algClosure K)).discriminant ≤ B →
        ∃ j : Fin n, RingIsoClassEquiv (ctx.endOrder A (ctx.algClosure K)) (reps j)
  finite_ground_ring_classes : ∀ (g d B : ℕ), 0 < g → 0 < d →
    ∃ (n : ℕ) (reps : Fin n → IntegralTraceOrder),
      ∀ (K : ctx.NumField) (A : ctx.AbVar g K),
        ctx.deg K ≤ d → (ctx.endOrder A (ctx.groundField K)).discriminant ≤ B →
        ∃ j : Fin n, RingIsoClassEquiv (ctx.endOrder A (ctx.groundField K)) (reps j)

end ColemanCube
