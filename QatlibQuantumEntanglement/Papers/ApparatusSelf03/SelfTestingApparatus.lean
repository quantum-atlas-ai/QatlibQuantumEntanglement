module

public import QatlibQuantumEntanglement.Papers.ApparatusSelf03.PolarizationJointLaw
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Self-testing quantum apparatus (Mayers–Yao 2003, Theorem 1)

Formalizes the complete self-testing theorem of Dominic Mayers and Andrew Yao,
*Self testing quantum apparatus* (`arXiv:quant-ph/0307205v3`):
- Ideal three-angle polarization test `Θ = {-π/8, 0, π/8} × {0, 1}` and its exact
  joint probabilities and rank-one projectors matching `PolarizationJointLaw.joint`;
- Unknown bipartite apparatus `(P_B, P_A, Ψ_{ÃB̃})` of arbitrary finite local dimensions
  whose observed probabilities match the ideal table;
- **Proposition 1** (perfect same-angle correlation `P_a^{Ã} |Ψ⟩ = P_a^{B̃} |Ψ⟩`),
  **Proposition 2** (orthogonality and norm equality of `B(α, β)`),
  **Proposition 3** (identical change-of-basis matrices `[T^{(α',β')}_{(α,β)}]`),
  **Definition 2** (inner-product isomorphism `U : S ≃ₗᵢ[ℂ] A ⊗ B` satisfying A1–A2),
  **Proposition 4** (operator uniqueness and image characterization on the reduced-state
  support `Â` / `B̂`), and
- **Theorem 1**: existence of garbage Hilbert spaces `E_A, E_B`, a normalized pure state
  `Ψ_{E_A E_B}`, and local linear isometry equivalences `U_{Â} : Â ≃ₗᵢ[ℂ] ℂ² ⊗ E_A` and
  `U_{B̂} : B̂ ≃ₗᵢ[ℂ] ℂ² ⊗ E_B` satisfying all three self-testing conditions.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ApparatusSelf03

open Matrix
open scoped InnerProductSpace Kronecker

/-! ## Section 1: Ideal Three-Angle Polarization Specification (§I, §III) -/

/-- The three polarization test angles `{-π/8, 0, π/8}` of Mayers–Yao §I. -/
inductive TestAngle : Type
  | negPi8
  | zero
  | posPi8
  deriving DecidableEq

/-- Real angle value in radians for each test setting. -/
noncomputable def TestAngle.toReal : TestAngle → ℝ
  | .negPi8 => -(Real.pi / 8)
  | .zero => 0
  | .posPi8 => Real.pi / 8

/-- Ideal joint probability `p((α, a), (β, b))` on the even Bell state `Φ⁺`. -/
noncomputable def idealProb (α β : TestAngle) (a b : Bool) : ℝ :=
  joint α.toReal β.toReal a b

/-- Ideal rank-one polarization projector `P_a^A = |α + a π/2⟩⟨α + a π/2|` on `ℂ²`. -/
noncomputable def idealProj (α : TestAngle) (a : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => ((basis α.toReal a i * basis α.toReal a j : ℝ) : ℂ)

/-- Ideal maximally entangled Bell state `Φ⁺ = (|00⟩ + |11⟩)/√2` as a `2×2` amplitude matrix. -/
noncomputable def idealBell : Matrix (Fin 2) (Fin 2) ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- Standard Pauli `Z` matrix on `ℂ²`. -/
def pauliZMat : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Standard Pauli `X` matrix on `ℂ²`. -/
def pauliXMat : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

private lemma inv_sqrt_two_mul_self : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma sqrt_two_mul_inv : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 :=
  mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))

private lemma cos_pi_div_eight_sq :
    Real.cos (Real.pi / 8) ^ 2 = (1 + (Real.sqrt 2)⁻¹) / 2 := by
  have h2 := Real.cos_two_mul (Real.pi / 8)
  have harg : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
  rw [harg, Real.cos_pi_div_four] at h2
  have hinv : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    linarith
  linarith

private lemma sin_pi_div_eight_sq :
    Real.sin (Real.pi / 8) ^ 2 = (1 - (Real.sqrt 2)⁻¹) / 2 := by
  have h := Real.sin_sq_add_cos_sq (Real.pi / 8)
  linarith [cos_pi_div_eight_sq]

private lemma two_mul_sin_cos_pi_div_eight :
    2 * Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) = (Real.sqrt 2)⁻¹ := by
  have h2 := Real.sin_two_mul (Real.pi / 8)
  have harg : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
  rw [harg, Real.sin_pi_div_four] at h2
  have hinv : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    linarith
  linarith

/-- Same-angle ideal joint probabilities: perfect correlation `1/2` for equal outcomes,
`0` for unequal outcomes. -/
theorem idealProb_same (α : TestAngle) (a b : Bool) :
    idealProb α α a b = if a = b then 1 / 2 else 0 := by
  simp [idealProb, joint_eq]

/-- Ideal correlator `E(α, β) = ∑_{a,b} (-1)^{a≠b} p((α,a), (β,b)) = cos(2(α - β))`. -/
theorem idealProb_correlator (α β : TestAngle) :
    (idealProb α β false false + idealProb α β true true) -
    (idealProb α β false true + idealProb α β true false) =
      Real.cos (2 * (α.toReal - β.toReal)) := by
  simp only [idealProb, joint_eq, Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false]
  rw [Real.cos_two_mul']
  ring

/-- Ideal marginal probability for Alice is `1/2`. -/
theorem idealProb_alice_marginal (α β : TestAngle) (a : Bool) :
    idealProb α β a false + idealProb α β a true = 1 / 2 :=
  alice_marginal α.toReal β.toReal a

/-- Ideal marginal probability for Bob is `1/2`. -/
theorem idealProb_bob_marginal (α β : TestAngle) (b : Bool) :
    idealProb α β false b + idealProb α β true b = 1 / 2 := by
  simp only [idealProb, joint_eq]
  have h := Real.sin_sq_add_cos_sq (α.toReal - β.toReal)
  cases b <;> norm_num <;> linarith

/-- Explicit `I, Z, X` expansion of the ideal projectors `P_a^A`. -/
theorem idealProj_eq_pauli (α : TestAngle) (a : Bool) :
    idealProj α a =
      match α, a with
      | .zero, false => ((1 / 2 : ℝ) : ℂ) • (1 + pauliZMat)
      | .zero, true => ((1 / 2 : ℝ) : ℂ) • (1 - pauliZMat)
      | .posPi8, false =>
          ((1 / 2 : ℝ) : ℂ) • (1 + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (pauliZMat + pauliXMat))
      | .posPi8, true =>
          ((1 / 2 : ℝ) : ℂ) • (1 - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (pauliZMat + pauliXMat))
      | .negPi8, false =>
          ((1 / 2 : ℝ) : ℂ) • (1 + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (pauliZMat - pauliXMat))
      | .negPi8, true =>
          ((1 / 2 : ℝ) : ℂ) • (1 - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (pauliZMat - pauliXMat)) := by
  have hc := cos_pi_div_eight_sq
  have hs := sin_pi_div_eight_sq
  have hsc := two_mul_sin_cos_pi_div_eight
  cases α <;> cases a <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        · apply Complex.ext <;>
            simp only [idealProj, basis, TestAngle.toReal, pauliZMat, pauliXMat, Matrix.of_apply,
              Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
              Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, smul_eq_mul,
              Bool.false_eq_true, ↓reduceIte, Real.cos_zero, Real.sin_zero, Real.cos_neg,
              Real.sin_neg, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
              Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
              Complex.zero_re, Complex.zero_im] <;>
            nlinarith [hc, hs, hsc]

/-- Ideal Born probability `‖(P_a^A ⊗ P_b^B) Φ⁺‖²` matches `idealProb α β a b`. -/
theorem ideal_born_prob_eq (α β : TestAngle) (a b : Bool) :
    (((idealProj α a * idealBell * (idealProj β b)ᵀ)ᴴ *
      (idealProj α a * idealBell * (idealProj β b)ᵀ)).trace).re = idealProb α β a b := by
  let u : Fin 2 → ℝ := basis α.toReal a
  let v : Fin 2 → ℝ := basis β.toReal b
  have hu : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    cases a <;> simp [u, basis, Real.sin_sq_add_cos_sq, Real.cos_sq_add_sin_sq]
  have hv : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    cases b <;> simp [v, basis, Real.sin_sq_add_cos_sq, Real.cos_sq_add_sin_sq]
  have hdot : (u 0 * v 0 + u 1 * v 1) ^ 2 / 2 = idealProb α β a b := by
    rw [idealProb, joint_eq, Real.cos_sub, Real.sin_sub]
    cases a <;> cases b <;> simp [u, v, basis] <;> ring
  let c : ℝ := (Real.sqrt 2)⁻¹ * (u 0 * v 0 + u 1 * v 1)
  have hM : idealProj α a * idealBell * (idealProj β b)ᵀ =
      Matrix.of fun i j => ((c * u i * v j : ℝ) : ℂ) := by
    ext i j
    simp only [idealProj, idealBell, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
    change (((u i * u 0 : ℝ) : ℂ) * ((Real.sqrt 2)⁻¹ : ℝ) * ((v j * v 0 : ℝ) : ℂ) +
        ((u i * u 1 : ℝ) : ℂ) * ((Real.sqrt 2)⁻¹ : ℝ) * ((v j * v 1 : ℝ) : ℂ)) = _
    norm_cast
    dsimp only [c]
    ring
  rw [hM]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, Complex.star_def, Complex.conj_ofReal,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hsq : c ^ 2 = idealProb α β a b := by
    rw [← hdot]
    dsimp only [c]
    rw [mul_pow, sq, inv_sqrt_two_mul_self]
    ring
  have hsum :
      c * u 0 * v 0 * (c * u 0 * v 0) + c * u 1 * v 0 * (c * u 1 * v 0) +
      (c * u 0 * v 1 * (c * u 0 * v 1) + c * u 1 * v 1 * (c * u 1 * v 1)) =
      c ^ 2 * (u 0 ^ 2 + u 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
  rw [hsum, hu, hv, hsq]
  ring

/-! ## Section 2: Frobenius Inner Product and Matrix Support Helpers -/

section FrobeniusHelpers

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

private lemma toEuclideanLin_eq_toLp {r c : Type*} [Fintype c] [DecidableEq c]
    (A : Matrix r c ℂ) (v : EuclideanSpace ℂ c) :
    Matrix.toEuclideanLin A v = WithLp.toLp 2 (A *ᵥ v.ofLp) := rfl

/-- Frobenius inner product `⟪X, Y⟫_F = Tr(Xᴴ Y)` on `Matrix m n ℂ`. -/
def frobInner (X Y : Matrix m n ℂ) : ℂ := (Xᴴ * Y).trace

/-- Squared Frobenius norm `‖X‖_F² = Re Tr(Xᴴ X)`. -/
def frobNormSq (X : Matrix m n ℂ) : ℝ := (frobInner X X).re

private lemma frobInner_eq_sum (X Y : Matrix m n ℂ) :
    frobInner X Y = ∑ i : m, ∑ j : n, star (X i j) * Y i j := by
  simp only [frobInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

private lemma frobNormSq_eq_sum (X : Matrix m n ℂ) :
    frobNormSq X = ∑ i : m, ∑ j : n, Complex.normSq (X i j) := by
  rw [frobNormSq, frobInner_eq_sum]
  simp only [Complex.re_sum, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma frobNormSq_nonneg (X : Matrix m n ℂ) : 0 ≤ frobNormSq X := by
  rw [frobNormSq_eq_sum]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private lemma frobNormSq_eq_zero_iff (X : Matrix m n ℂ) : frobNormSq X = 0 ↔ X = 0 := by
  constructor
  · intro h
    rw [frobNormSq_eq_sum] at h
    have hi : ∀ i : m, ∑ j : n, Complex.normSq (X i j) = 0 := by
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
        Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)).mp h i (Finset.mem_univ i)
    ext i j
    have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp
      (hi i) j (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp hij
  · rintro rfl
    simp [frobNormSq_eq_sum]

private lemma frobInner_conj_symm (X Y : Matrix m n ℂ) :
    star (frobInner X Y) = frobInner Y X := by
  rw [frobInner_eq_sum, frobInner_eq_sum, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [star_mul', star_star, mul_comm]

private lemma frobInner_re_symm (X Y : Matrix m n ℂ) :
    (frobInner X Y).re = (frobInner Y X).re := by
  have h := congrArg Complex.re (frobInner_conj_symm X Y)
  simpa [Complex.star_def] using h

private lemma frobInner_add_left (X Y Z : Matrix m n ℂ) :
    frobInner (X + Y) Z = frobInner X Z + frobInner Y Z := by
  simp [frobInner, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add]

private lemma frobInner_add_right (X Y Z : Matrix m n ℂ) :
    frobInner X (Y + Z) = frobInner X Y + frobInner X Z := by
  simp [frobInner, Matrix.mul_add, Matrix.trace_add]

private lemma frobInner_sub_left (X Y Z : Matrix m n ℂ) :
    frobInner (X - Y) Z = frobInner X Z - frobInner Y Z := by
  simp [frobInner, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub]

private lemma frobInner_sub_right (X Y Z : Matrix m n ℂ) :
    frobInner X (Y - Z) = frobInner X Y - frobInner X Z := by
  simp [frobInner, Matrix.mul_sub, Matrix.trace_sub]

private lemma frobInner_smul_left (c : ℂ) (X Y : Matrix m n ℂ) :
    frobInner (c • X) Y = star c * frobInner X Y := by
  simp [frobInner, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul]

private lemma frobInner_smul_right (c : ℂ) (X Y : Matrix m n ℂ) :
    frobInner X (c • Y) = c * frobInner X Y := by
  simp [frobInner, Matrix.mul_smul, Matrix.trace_smul]

private lemma frobInner_mul_left (A : Matrix p m ℂ) (X : Matrix m n ℂ) (Y : Matrix p n ℂ) :
    frobInner (A * X) Y = frobInner X (Aᴴ * Y) := by
  simp [frobInner, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private lemma frobInner_mul_right (X : Matrix m n ℂ) (B : Matrix n p ℂ) (Y : Matrix m p ℂ) :
    frobInner (X * B) Y = frobInner X (Y * Bᴴ) := by
  simp only [frobInner, Matrix.conjTranspose_mul]
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

private lemma frobNormSq_sub (X Y : Matrix m n ℂ) :
    frobNormSq (X - Y) = frobNormSq X + frobNormSq Y - 2 * (frobInner X Y).re := by
  unfold frobNormSq
  rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right]
  simp only [Complex.sub_re]
  linarith [frobInner_re_symm X Y]

/-- Residual density matrix support equals the column space `range(Ψ.toEuclideanLin)`. -/
theorem range_mul_conjTranspose_eq_range [DecidableEq m] [DecidableEq n] (Ψ : Matrix m n ℂ) :
    LinearMap.range (Matrix.toEuclideanLin (Ψ * Ψᴴ)) =
      LinearMap.range (Matrix.toEuclideanLin Ψ) := by
  apply le_antisymm
  · rintro v ⟨u, rfl⟩
    refine ⟨WithLp.toLp 2 (Ψᴴ *ᵥ u.ofLp), ?_⟩
    ext i
    simp [toEuclideanLin_eq_toLp, Matrix.mulVec_mulVec]
  · intro v hv
    let K : Submodule ℂ (EuclideanSpace ℂ m) :=
      LinearMap.range (Matrix.toEuclideanLin (Ψ * Ψᴴ))
    have : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
    let w : EuclideanSpace ℂ m := K.starProjection v
    let z : EuclideanSpace ℂ m := v - w
    have hw : w ∈ K := K.starProjection_apply_mem v
    have hz_orth : z ∈ Kᗮ := by
      have := K.sub_starProjection_mem_orthogonal v
      simp [z, w]
    have hz_ker : Ψᴴ *ᵥ z.ofLp = 0 := by
      have h0 : ⟪Matrix.toEuclideanLin (Ψ * Ψᴴ) z, z⟫_ℂ = 0 := by
        have hmem : Matrix.toEuclideanLin (Ψ * Ψᴴ) z ∈ K := LinearMap.mem_range_self _ z
        exact (Submodule.mem_orthogonal _ _).mp hz_orth _ hmem
      have hnorm : ∑ j : n, Complex.normSq ((Ψᴴ *ᵥ z.ofLp) j) = 0 := by
        have hcalc : ⟪Matrix.toEuclideanLin (Ψ * Ψᴴ) z, z⟫_ℂ =
            ∑ j : n, ((Complex.normSq ((Ψᴴ *ᵥ z.ofLp) j) : ℝ) : ℂ) := by
          rw [PiLp.inner_apply]
          simp only [toEuclideanLin_eq_toLp, Matrix.mulVec, dotProduct, Matrix.mul_apply,
            Matrix.conjTranspose_apply, RCLike.inner_apply, Complex.star_def,
            map_sum, map_mul, starRingEnd_self_apply]
          calc
            ∑ i : m, z.ofLp i * ∑ k : m, (∑ j : n, (starRingEnd ℂ) (Ψ i j) * Ψ k j) *
                (starRingEnd ℂ) (z.ofLp k)
                = ∑ j : n, (∑ i : m, (starRingEnd ℂ) (Ψ i j) * z.ofLp i) *
                    (∑ k : m, Ψ k j * (starRingEnd ℂ) (z.ofLp k)) := by
                      have h1 : ∀ i : m, z.ofLp i * ∑ k : m,
                          (∑ j : n, (starRingEnd ℂ) (Ψ i j) * Ψ k j) * (starRingEnd ℂ) (z.ofLp k) =
                          ∑ j : n, ∑ k : m,
                            ((starRingEnd ℂ) (Ψ i j) * z.ofLp i) * (Ψ k j * (starRingEnd ℂ) (z.ofLp k)) := by
                        intro i
                        rw [Finset.mul_sum]
                        have hinner : ∀ k : m, z.ofLp i *
                            ((∑ j : n, (starRingEnd ℂ) (Ψ i j) * Ψ k j) * (starRingEnd ℂ) (z.ofLp k)) =
                            ∑ j : n, ((starRingEnd ℂ) (Ψ i j) * z.ofLp i) *
                              (Ψ k j * (starRingEnd ℂ) (z.ofLp k)) := by
                          intro k
                          rw [Finset.sum_mul, Finset.mul_sum]
                          refine Finset.sum_congr rfl fun j _ => by ring
                        simp_rw [hinner]
                        exact Finset.sum_comm
                      simp_rw [h1]
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun j _ => ?_
                      rw [Finset.sum_mul]
                      refine Finset.sum_congr rfl fun i _ => ?_
                      rw [Finset.mul_sum]
            _ = ∑ j : n, ((Complex.normSq ((Ψᴴ *ᵥ z.ofLp) j) : ℝ) : ℂ) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Complex.normSq_eq_conj_mul_self]
                  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
                    Complex.star_def, map_sum, map_mul, starRingEnd_self_apply]
                  rw [mul_comm]
        rw [hcalc] at h0
        have hre := congrArg Complex.re h0
        simpa [Complex.re_sum] using hre
      ext j
      exact Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp
          hnorm j (Finset.mem_univ j))
    rcases hv with ⟨u, hu⟩
    have hw' : w ∈ K := hw
    rcases hw' with ⟨u', hu'⟩
    have hz_range : ∃ r : EuclideanSpace ℂ n, Matrix.toEuclideanLin Ψ r = z := by
      refine ⟨u - WithLp.toLp 2 (Ψᴴ *ᵥ u'.ofLp), ?_⟩
      ext i
      have hi1 := congrFun (congrArg WithLp.ofLp hu) i
      have hi2 := congrFun (congrArg WithLp.ofLp hu') i
      simp only [z, toEuclideanLin_eq_toLp, WithLp.ofLp_sub, Pi.sub_apply,
        Matrix.mulVec_sub, Matrix.mulVec_mulVec] at hi1 hi2 ⊢
      rw [hi1, hi2]
    rcases hz_range with ⟨r, hr⟩
    have hz0 : z = 0 := by
      have hzz : ⟪Matrix.toEuclideanLin Ψ r, z⟫_ℂ = 0 := by
        rw [PiLp.inner_apply]
        simp only [RCLike.inner_apply]
        calc
          ∑ i : m, z.ofLp i * star ((Matrix.toEuclideanLin Ψ r).ofLp i)
              = ∑ i : m, star ((Matrix.toEuclideanLin Ψ r).ofLp i) * z.ofLp i := by
                  refine Finset.sum_congr rfl fun i _ => mul_comm _ _
          _ = ∑ j : n, star (r.ofLp j) * (Ψᴴ *ᵥ z.ofLp) j := by
                  simp only [toEuclideanLin_eq_toLp, Matrix.mulVec, dotProduct,
                    Matrix.conjTranspose_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun j _ =>
                    Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := by simp [hz_ker]
      rw [hr] at hzz
      exact inner_self_eq_zero.mp hzz
    have hvw : v = w := sub_eq_zero.mp hz0
    rw [hvw]
    exact hw

end FrobeniusHelpers

/-! ## Section 3: Unknown Apparatus Model, Propositions 1–4, Definition 2, Theorem 1 -/

/-- Unknown bipartite apparatus `(P_B, P_A, Ψ_{ÃB̃})` on finite-dimensional local Hilbert spaces
`ℂ^{ιA}` and `ℂ^{ιB}` whose observed probabilities match Mayers–Yao's ideal table (§III). -/
structure SelfTestSetting (ιA ιB : Type*) [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] where
  /-- Bipartite pure state `|Ψ_{ÃB̃}⟩ = ∑_{i,j} Ψ_{ij} |i⟩ ⊗ |j⟩`. -/
  Ψ : Matrix ιA ιB ℂ
  /-- Alice's orthogonal projectors `P_{(α,a)}^{Ã}`. -/
  PA : TestAngle → Bool → Matrix ιA ιA ℂ
  /-- Bob's orthogonal projectors `P_{(β,b)}^{B̃}`. -/
  PB : TestAngle → Bool → Matrix ιB ιB ℂ
  PA_herm : ∀ α a, (PA α a).IsHermitian
  PA_idem : ∀ α a, PA α a * PA α a = PA α a
  PA_sum : ∀ α, PA α false + PA α true = 1
  PB_herm : ∀ β b, (PB β b).IsHermitian
  PB_idem : ∀ β b, PB β b * PB β b = PB β b
  PB_sum : ∀ β, PB β false + PB β true = 1
  /-- Observed joint probabilities match the ideal specification for all `a, b ∈ Θ`. -/
  prob_eq : ∀ α β a b, frobNormSq (PA α a * Ψ * (PB β b)ᵀ) = idealProb α β a b

namespace SelfTestSetting

variable {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

/-- Residual density matrix `ρ_A = Tr_B |Ψ⟩⟨Ψ| = Ψ Ψᴴ`. -/
def rhoA (S : SelfTestSetting ιA ιB) : Matrix ιA ιA ℂ := S.Ψ * S.Ψᴴ

/-- Residual density matrix `ρ_B = Tr_A |Ψ⟩⟨Ψ| = Ψᵀ (Ψᵀ)ᴴ`. -/
def rhoB (S : SelfTestSetting ιA ιB) : Matrix ιB ιB ℂ := S.Ψᵀ * S.Ψᵀᴴ

/-- Support `Â` of Alice's residual density matrix `ρ_A = Tr_B |Ψ⟩⟨Ψ|`. -/
noncomputable def suppA (S : SelfTestSetting ιA ιB) : Submodule ℂ (EuclideanSpace ℂ ιA) :=
  LinearMap.range (Matrix.toEuclideanLin S.rhoA)

/-- Support `B̂` of Bob's residual density matrix `ρ_B = Tr_A |Ψ⟩⟨Ψ|`. -/
noncomputable def suppB (S : SelfTestSetting ιA ιB) : Submodule ℂ (EuclideanSpace ℂ ιB) :=
  LinearMap.range (Matrix.toEuclideanLin S.rhoB)

/-- `suppA` equals the column space `range(Ψ)`. -/
theorem suppA_eq_range (S : SelfTestSetting ιA ιB) :
    S.suppA = LinearMap.range (Matrix.toEuclideanLin S.Ψ) :=
  range_mul_conjTranspose_eq_range S.Ψ

/-- `suppB` equals the column space `range(Ψᵀ)`. -/
theorem suppB_eq_range (S : SelfTestSetting ιA ιB) :
    S.suppB = LinearMap.range (Matrix.toEuclideanLin S.Ψᵀ) :=
  range_mul_conjTranspose_eq_range S.Ψᵀ

/-- Orthogonal projection `P_{Â}` onto the support `Â` of `ρ_A`. -/
noncomputable def projSuppA (S : SelfTestSetting ιA ιB) :
    EuclideanSpace ℂ ιA →L[ℂ] EuclideanSpace ℂ ιA :=
  haveI : S.suppA.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace S.suppA
  S.suppA.starProjection

/-- Orthogonal projection `P_{B̂}` onto the support `B̂` of `ρ_B`. -/
noncomputable def projSuppB (S : SelfTestSetting ιA ιB) :
    EuclideanSpace ℂ ιB →L[ℂ] EuclideanSpace ℂ ιB :=
  haveI : S.suppB.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace S.suppB
  S.suppB.starProjection

/-- Transposed setting swapping Alice and Bob (`Ψ ↦ Ψᵀ`, `PA ↔ PB`). -/
def swap (S : SelfTestSetting ιA ιB) : SelfTestSetting ιB ιA where
  Ψ := S.Ψᵀ
  PA := S.PB
  PB := S.PA
  PA_herm := S.PB_herm
  PA_idem := S.PB_idem
  PA_sum := S.PB_sum
  PB_herm := S.PA_herm
  PB_idem := S.PA_idem
  PB_sum := S.PA_sum
  prob_eq β α b a := by
    have hT : (S.PB β b * S.Ψᵀ * (S.PA α a)ᵀ) = (S.PA α a * S.Ψ * (S.PB β b)ᵀ)ᵀ := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    have hnorm : frobNormSq ((S.PA α a * S.Ψ * (S.PB β b)ᵀ)ᵀ) =
        frobNormSq (S.PA α a * S.Ψ * (S.PB β b)ᵀ) := by
      rw [frobNormSq_eq_sum, frobNormSq_eq_sum, Finset.sum_comm]
      rfl
    rw [hT, hnorm, S.prob_eq α β a b]
    simp only [idealProb, joint_eq]
    have hcos : Real.cos (α.toReal - β.toReal) = Real.cos (β.toReal - α.toReal) := by
      rw [← Real.cos_neg]; congr 1; ring
    have hsin : Real.sin (α.toReal - β.toReal) ^ 2 = Real.sin (β.toReal - α.toReal) ^ 2 := by
      rw [show α.toReal - β.toReal = -(β.toReal - α.toReal) by ring, Real.sin_neg, neg_sq]
    cases a <;> cases b <;> simp [hcos, hsin]

/-- Distinct outcomes of the same Alice measurement are orthogonal. -/
theorem PA_ortho (S : SelfTestSetting ιA ιB) (α : TestAngle) {a a' : Bool} (h : a ≠ a') :
    S.PA α a * S.PA α a' = 0 := by
  have hsum := S.PA_sum α
  have h01 : S.PA α false * S.PA α true = 0 := by
    have := congrArg (fun M => S.PA α false * M) hsum
    simp only [Matrix.mul_add, mul_one, S.PA_idem] at this
    exact add_left_cancel (a := S.PA α false) (by simpa [add_zero] using this)
  have h10 : S.PA α true * S.PA α false = 0 := by
    have := congrArg (fun M => M * S.PA α false) hsum
    simp only [Matrix.add_mul, one_mul, S.PA_idem] at this
    exact add_right_cancel (b := S.PA α false) (by simpa [zero_add] using this)
  cases a <;> cases a'
  · exact absurd rfl h
  · exact h01
  · exact h10
  · exact absurd rfl h

/-- Distinct outcomes of the same Bob measurement are orthogonal. -/
theorem PB_ortho (S : SelfTestSetting ιA ιB) (β : TestAngle) {b b' : Bool} (h : b ≠ b') :
    S.PB β b * S.PB β b' = 0 :=
  S.swap.PA_ortho β h

private lemma PB_transpose_herm (S : SelfTestSetting ιA ιB) (β : TestAngle) (b : Bool) :
    ((S.PB β b)ᵀ).IsHermitian := by
  ext i j
  simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using
    congrFun (congrFun (S.PB_herm β b).eq j) i

private lemma PB_transpose_idem (S : SelfTestSetting ιA ιB) (β : TestAngle) (b : Bool) :
    (S.PB β b)ᵀ * (S.PB β b)ᵀ = (S.PB β b)ᵀ := by
  rw [← Matrix.transpose_mul, S.PB_idem]

private lemma PB_transpose_ortho (S : SelfTestSetting ιA ιB) (β : TestAngle) {b b' : Bool}
    (h : b ≠ b') : (S.PB β b)ᵀ * (S.PB β b')ᵀ = 0 := by
  rw [← Matrix.transpose_mul, S.PB_ortho β (Ne.symm h), Matrix.transpose_zero]

private lemma PB_transpose_sum (S : SelfTestSetting ιA ιB) (β : TestAngle) :
    (S.PB β false)ᵀ + (S.PB β true)ᵀ = 1 := by
  rw [← Matrix.transpose_add, S.PB_sum, Matrix.transpose_one]

/-- Marginal squared norm `‖P_a^{Ã} |Ψ⟩‖² = 1/2`. -/
theorem PA_psi_normSq (S : SelfTestSetting ιA ιB) (α : TestAngle) (a : Bool) :
    frobNormSq (S.PA α a * S.Ψ) = 1 / 2 := by
  have hsplit : S.PA α a * S.Ψ =
      S.PA α a * S.Ψ * (S.PB α false)ᵀ + S.PA α a * S.Ψ * (S.PB α true)ᵀ := by
    rw [← Matrix.mul_add, S.PB_transpose_sum, Matrix.mul_one]
  have horth : frobInner (S.PA α a * S.Ψ * (S.PB α false)ᵀ)
      (S.PA α a * S.Ψ * (S.PB α true)ᵀ) = 0 := by
    rw [frobInner_mul_right, Matrix.mul_assoc, (S.PB_transpose_herm α false).eq,
      S.PB_transpose_ortho α (by decide), Matrix.mul_zero, frobInner, Matrix.mul_zero, Matrix.trace_zero]
  have hnorm : frobNormSq (S.PA α a * S.Ψ) =
      frobNormSq (S.PA α a * S.Ψ * (S.PB α false)ᵀ) +
      frobNormSq (S.PA α a * S.Ψ * (S.PB α true)ᵀ) := by
    conv_lhs => rw [hsplit]
    unfold frobNormSq
    rw [frobInner_add_left, frobInner_add_right, frobInner_add_right, horth]
    have horth' : frobInner (S.PA α a * S.Ψ * (S.PB α true)ᵀ)
        (S.PA α a * S.Ψ * (S.PB α false)ᵀ) = 0 := by
      have := congrArg star horth
      simpa [frobInner_conj_symm] using this
    rw [horth']
    simp
  rw [hnorm, S.prob_eq, S.prob_eq, idealProb_alice_marginal]

/-- Marginal squared norm `‖P_b^{B̃} |Ψ⟩‖² = 1/2`. -/
theorem PB_psi_normSq (S : SelfTestSetting ιA ιB) (β : TestAngle) (b : Bool) :
    frobNormSq (S.Ψ * (S.PB β b)ᵀ) = 1 / 2 := by
  have h := S.swap.PA_psi_normSq β b
  have hT : (S.PB β b * S.Ψᵀ) = (S.Ψ * (S.PB β b)ᵀ)ᵀ := by simp [Matrix.transpose_mul]
  rw [show S.swap.PA = S.PB from rfl, show S.swap.Ψ = S.Ψᵀ from rfl, hT] at h
  rw [frobNormSq_eq_sum] at h ⊢
  rw [Finset.sum_comm]
  exact h

/-- Total state norm `‖Ψ‖_F² = 1`. -/
theorem psi_normSq (S : SelfTestSetting ιA ιB) : frobNormSq S.Ψ = 1 := by
  have hsplit : S.Ψ = S.PA .zero false * S.Ψ + S.PA .zero true * S.Ψ := by
    rw [← Matrix.add_mul, S.PA_sum, Matrix.one_mul]
  have horth : frobInner (S.PA .zero false * S.Ψ) (S.PA .zero true * S.Ψ) = 0 := by
    rw [frobInner_mul_left, ← Matrix.mul_assoc, (S.PA_herm .zero false).eq,
      S.PA_ortho .zero (by decide), Matrix.zero_mul, frobInner, Matrix.mul_zero, Matrix.trace_zero]
  have horth' : frobInner (S.PA .zero true * S.Ψ) (S.PA .zero false * S.Ψ) = 0 := by
    have := congrArg star horth; simpa [frobInner_conj_symm] using this
  have hnorm : frobNormSq S.Ψ =
      frobNormSq (S.PA .zero false * S.Ψ) + frobNormSq (S.PA .zero true * S.Ψ) := by
    conv_lhs => rw [hsplit]
    unfold frobNormSq
    rw [frobInner_add_left, frobInner_add_right, frobInner_add_right, horth, horth']
    simp
  rw [hnorm, S.PA_psi_normSq, S.PA_psi_normSq]
  norm_num

/-- Eq. (1): opposite outcomes at the same angle annihilate `|Ψ⟩`. -/
theorem same_angle_opposite_zero (S : SelfTestSetting ιA ιB) (α : TestAngle) {a b : Bool}
    (h : a ≠ b) : S.PA α a * S.Ψ * (S.PB α b)ᵀ = 0 := by
  rw [← frobNormSq_eq_zero_iff, S.prob_eq, idealProb_same]
  simp [h]

/-- **Proposition 1** (Mayers–Yao §V.A): for every `a = (α, x) ∈ Θ`,
`P_a^{Ã} P_a^{B̃} |Ψ⟩ = P_a^{Ã} |Ψ⟩ = P_a^{B̃} |Ψ⟩`. -/
theorem proposition_1 (S : SelfTestSetting ιA ιB) (α : TestAngle) (a : Bool) :
    S.PA α a * S.Ψ * (S.PB α a)ᵀ = S.PA α a * S.Ψ ∧
      S.PA α a * S.Ψ = S.Ψ * (S.PB α a)ᵀ := by
  have h1 : S.PA α a * S.Ψ * (S.PB α a)ᵀ = S.PA α a * S.Ψ := by
    have hsplit : S.PA α a * S.Ψ =
        S.PA α a * S.Ψ * (S.PB α a)ᵀ + S.PA α a * S.Ψ * (S.PB α (!a))ᵀ := by
      cases a
      · rw [← Matrix.mul_add, Bool.not_false, S.PB_transpose_sum, Matrix.mul_one]
      · rw [← Matrix.mul_add, Bool.not_true, add_comm, S.PB_transpose_sum, Matrix.mul_one]
    have hzero : S.PA α a * S.Ψ * (S.PB α (!a))ᵀ = 0 :=
      S.same_angle_opposite_zero α (by cases a <;> decide)
    conv_rhs => rw [hsplit, hzero, add_zero]
  have h2 : S.PA α a * S.Ψ * (S.PB α a)ᵀ = S.Ψ * (S.PB α a)ᵀ := by
    have hsplit : S.Ψ * (S.PB α a)ᵀ =
        S.PA α a * S.Ψ * (S.PB α a)ᵀ + S.PA α (!a) * S.Ψ * (S.PB α a)ᵀ := by
      cases a
      · rw [← Matrix.add_mul, ← Matrix.add_mul, Bool.not_false, S.PA_sum, Matrix.one_mul]
      · rw [← Matrix.add_mul, ← Matrix.add_mul, Bool.not_true, add_comm (S.PA α true),
          S.PA_sum, Matrix.one_mul]
    have hzero : S.PA α (!a) * S.Ψ * (S.PB α a)ᵀ = 0 :=
      S.same_angle_opposite_zero α (by cases a <;> decide)
    conv_rhs => rw [hsplit, hzero, add_zero]
  exact ⟨h1, h1.symm.trans h2⟩

/-- **Proposition 2** (Mayers–Yao §V.A): for `α ≠ β`, the four vectors
`B(α, β) = { (P_{(α,a)}^{Ã} ⊗ P_{(β,b)}^{B̃}) |Ψ⟩ }` are pairwise orthogonal and have the
exact same squared lengths as the ideal vectors. -/
theorem proposition_2 (S : SelfTestSetting ιA ιB) (α β : TestAngle) :
    (∀ a b a' b' : Bool, (a, b) ≠ (a', b') →
      frobInner (S.PA α a * S.Ψ * (S.PB β b)ᵀ) (S.PA α a' * S.Ψ * (S.PB β b')ᵀ) = 0) ∧
    (∀ a b : Bool,
      frobNormSq (S.PA α a * S.Ψ * (S.PB β b)ᵀ) =
        frobNormSq (idealProj α a * idealBell * (idealProj β b)ᵀ)) := by
  refine ⟨fun a b a' b' hne => ?_, fun a b => ?_⟩
  · rw [frobInner_mul_right, frobInner_mul_left, Matrix.mul_assoc, Matrix.mul_assoc,
      (S.PA_herm α a).eq, (S.PB_transpose_herm β b).eq]
    by_cases ha : a = a'
    · subst ha
      have hb : b' ≠ b := fun h => hne (by simp [h])
      rw [S.PB_transpose_ortho β hb, Matrix.mul_zero, Matrix.mul_zero]
      simp [frobInner]
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, S.PA_ortho α ha, Matrix.zero_mul,
        Matrix.zero_mul]
      simp [frobInner]
  · rw [S.prob_eq, ← ideal_born_prob_eq]
    rfl

/-- **Proposition 4** (Mayers–Yao §V.B, Alice side): two linear operators on `Ã` agree on
`|Ψ_{ÃB̃}⟩` if and only if they agree on the reduced-state support `Â`, and the image of `A`
on `Â` equals the residual density-matrix support of `(A ⊗ I) |Ψ⟩`. -/
theorem proposition_4_left (S : SelfTestSetting ιA ιB) {m : Type*} [Fintype m] [DecidableEq m]
    (A A' : Matrix m ιA ℂ) :
    (A * S.Ψ = A' * S.Ψ ↔
      ∀ v ∈ S.suppA, A *ᵥ v.ofLp = A' *ᵥ v.ofLp) ∧
    (Submodule.map (Matrix.toEuclideanLin A) S.suppA =
      LinearMap.range (Matrix.toEuclideanLin ((A * S.Ψ) * (A * S.Ψ)ᴴ))) := by
  rw [S.suppA_eq_range]
  constructor
  · constructor
    · intro hEq v hv
      rcases hv with ⟨u, rfl⟩
      simp only [toEuclideanLin_eq_toLp, Matrix.mulVec_mulVec, hEq]
    · intro hOn
      ext i j
      have hmem : Matrix.toEuclideanLin S.Ψ (EuclideanSpace.single j (1 : ℂ)) ∈
          LinearMap.range (Matrix.toEuclideanLin S.Ψ) :=
        LinearMap.mem_range_self _ _
      have hvec := congrFun (hOn _ hmem) i
      simp only [toEuclideanLin_eq_toLp, Matrix.mulVec_mulVec] at hvec
      simpa [Matrix.mulVec, dotProduct, EuclideanSpace.single, Pi.single_apply] using hvec
  · rw [range_mul_conjTranspose_eq_range (A * S.Ψ)]
    ext w
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨v, ⟨u, rfl⟩, rfl⟩
      refine ⟨u, ?_⟩
      ext i
      simp [toEuclideanLin_eq_toLp, Matrix.mulVec_mulVec]
    · rintro ⟨u, rfl⟩
      refine ⟨Matrix.toEuclideanLin S.Ψ u, ⟨u, rfl⟩, ?_⟩
      ext i
      simp [toEuclideanLin_eq_toLp, Matrix.mulVec_mulVec]

/-- **Proposition 4** (Bob side): analogous characterization on `B̂`. -/
theorem proposition_4_right (S : SelfTestSetting ιA ιB) {m : Type*} [Fintype m] [DecidableEq m]
    (B B' : Matrix m ιB ℂ) :
    (S.Ψ * Bᵀ = S.Ψ * B'ᵀ ↔
      ∀ w ∈ S.suppB, B *ᵥ w.ofLp = B' *ᵥ w.ofLp) ∧
    (Submodule.map (Matrix.toEuclideanLin B) S.suppB =
      LinearMap.range (Matrix.toEuclideanLin ((B * S.Ψᵀ) * (B * S.Ψᵀ)ᴴ))) := by
  have h := S.swap.proposition_4_left B B'
  have hEq : B * S.Ψᵀ = B' * S.Ψᵀ ↔ S.Ψ * Bᵀ = S.Ψ * B'ᵀ := by
    constructor
    · intro h1
      have := congrArg Matrix.transpose h1
      simpa [Matrix.transpose_mul] using this
    · intro h1
      have := congrArg Matrix.transpose h1
      simpa [Matrix.transpose_mul] using this
  simpa [SelfTestSetting.swap, SelfTestSetting.suppB, SelfTestSetting.suppA,
    SelfTestSetting.rhoB, SelfTestSetting.rhoA, hEq] using h

/-- Every Alice test projector leaves the reduced-state support `Â` invariant. -/
theorem PA_maps_suppA (S : SelfTestSetting ιA ιB) (α : TestAngle) (a : Bool)
    {v : EuclideanSpace ℂ ιA} (hv : v ∈ S.suppA) :
    Matrix.toEuclideanLin (S.PA α a) v ∈ S.suppA := by
  rw [S.suppA_eq_range] at hv ⊢
  rcases hv with ⟨u, rfl⟩
  refine ⟨Matrix.toEuclideanLin (S.PB α a)ᵀ u, ?_⟩
  ext i
  have h1 := (S.proposition_1 α a).2
  simp only [toEuclideanLin_eq_toLp, Matrix.mulVec_mulVec, h1]

/-- Every Bob test projector leaves the reduced-state support `B̂` invariant. -/
theorem PB_maps_suppB (S : SelfTestSetting ιA ιB) (β : TestAngle) (b : Bool)
    {w : EuclideanSpace ℂ ιB} (hw : w ∈ S.suppB) :
    Matrix.toEuclideanLin (S.PB β b) w ∈ S.suppB :=
  S.swap.PA_maps_suppA β b hw

/-- Restricted projector `P_a^{Â} = P_{Â} P_a^{Ã} P_{Â}` acting on the support subspace `Â`. -/
noncomputable def PA_hat (S : SelfTestSetting ιA ιB) (α : TestAngle) (a : Bool) :
    S.suppA →ₗ[ℂ] S.suppA where
  toFun v := ⟨Matrix.toEuclideanLin (S.PA α a) v.1, S.PA_maps_suppA α a v.2⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul _ c x.1)

/-- Restricted projector `P_b^{B̂} = P_{B̂} P_b^{B̃} P_{B̂}` acting on the support subspace `B̂`. -/
noncomputable def PB_hat (S : SelfTestSetting ιA ιB) (β : TestAngle) (b : Bool) :
    S.suppB →ₗ[ℂ] S.suppB where
  toFun w := ⟨Matrix.toEuclideanLin (S.PB β b) w.1, S.PB_maps_suppB β b w.2⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul _ c x.1)

/-- On `Â`, `P_{Â} P_a^{Ã} P_{Â}` coincides with `PA_hat α a`. -/
theorem projSuppA_comp_PA (S : SelfTestSetting ιA ιB) (α : TestAngle) (a : Bool)
    (v : S.suppA) :
    S.projSuppA (Matrix.toEuclideanLin (S.PA α a) (S.projSuppA v.1)) = (S.PA_hat α a v).1 := by
  have : S.suppA.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace S.suppA
  have h1 : S.projSuppA v.1 = v.1 := Submodule.starProjection_eq_self_iff.mpr v.2
  rw [h1]
  exact Submodule.starProjection_eq_self_iff.mpr (S.PA_maps_suppA α a v.2)

/-! ### Dichotomic observables and Mayers–Yao's `N_{Â}` operator (Eq. (6)) -/

/-- Dichotomic observable `A_α = P_{(α,0)}^{Ã} - P_{(α,1)}^{Ã}`. -/
def obsA (S : SelfTestSetting ιA ιB) (α : TestAngle) : Matrix ιA ιA ℂ :=
  S.PA α false - S.PA α true

/-- Dichotomic observable `B_β = P_{(β,0)}^{B̃} - P_{(β,1)}^{B̃}`. -/
def obsB (S : SelfTestSetting ιA ιB) (β : TestAngle) : Matrix ιB ιB ℂ :=
  S.PB β false - S.PB β true

/-- Mayers–Yao's extended NOT operator `N_{Ã} = √2 (P_{(π/8,0)}^{Ã} - P_{(-π/8,0)}^{Ã})` (Eq. (6)). -/
noncomputable def notA (S : SelfTestSetting ιA ιB) : Matrix ιA ιA ℂ :=
  (Real.sqrt 2 : ℂ) • (S.PA .posPi8 false - S.PA .negPi8 false)

/-- Bob's extended NOT operator `N_{B̃} = √2 (P_{(π/8,0)}^{B̃} - P_{(-π/8,0)}^{B̃})`. -/
noncomputable def notB (S : SelfTestSetting ιA ιB) : Matrix ιB ιB ℂ :=
  (Real.sqrt 2 : ℂ) • (S.PB .posPi8 false - S.PB .negPi8 false)

private lemma obsA_herm (S : SelfTestSetting ιA ιB) (α : TestAngle) :
    (S.obsA α).IsHermitian := by
  simp only [obsA, Matrix.IsHermitian, Matrix.conjTranspose_sub, (S.PA_herm α false).eq,
    (S.PA_herm α true).eq]

private lemma obsA_sq (S : SelfTestSetting ιA ιB) (α : TestAngle) :
    S.obsA α * S.obsA α = 1 := by
  simp only [obsA, Matrix.mul_sub, Matrix.sub_mul, S.PA_idem, S.PA_ortho α (by decide : false ≠ true),
    S.PA_ortho α (by decide : true ≠ false)]
  rw [sub_zero, zero_sub, sub_neg_eq_add, S.PA_sum]

private lemma obsB_herm (S : SelfTestSetting ιA ιB) (β : TestAngle) :
    (S.obsB β).IsHermitian :=
  S.swap.obsA_herm β

private lemma obsB_sq (S : SelfTestSetting ιA ιB) (β : TestAngle) :
    S.obsB β * S.obsB β = 1 :=
  S.swap.obsA_sq β

private lemma obsB_transpose_sq (S : SelfTestSetting ιA ιB) (β : TestAngle) :
    (S.obsB β)ᵀ * (S.obsB β)ᵀ = 1 := by
  rw [← Matrix.transpose_mul, S.obsB_sq, Matrix.transpose_one]

private lemma obsA_eq_obsB_on_psi (S : SelfTestSetting ιA ιB) (α : TestAngle) :
    S.obsA α * S.Ψ = S.Ψ * (S.obsB α)ᵀ := by
  simp only [obsA, obsB, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, (S.proposition_1 α false).2,
    (S.proposition_1 α true).2]

private lemma notA_eq_inv_sqrt_sub (S : SelfTestSetting ιA ιB) :
    S.notA = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (S.obsA .posPi8 - S.obsA .negPi8) := by
  have h1 : S.obsA .posPi8 - S.obsA .negPi8 =
      (2 : ℂ) • (S.PA .posPi8 false - S.PA .negPi8 false) := by
    have hp : S.PA .posPi8 true = 1 - S.PA .posPi8 false :=
      eq_sub_of_add_eq' (S.PA_sum .posPi8)
    have hm : S.PA .negPi8 true = 1 - S.PA .negPi8 false :=
      eq_sub_of_add_eq' (S.PA_sum .negPi8)
    simp only [obsA, hp, hm]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    ring
  rw [h1, smul_smul, notA]
  congr 1
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : (Real.sqrt 2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hreal : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by field_simp; linarith
  exact_mod_cast hreal.symm

private lemma notB_eq_inv_sqrt_sub (S : SelfTestSetting ιA ιB) :
    S.notB = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (S.obsB .posPi8 - S.obsB .negPi8) :=
  S.swap.notA_eq_inv_sqrt_sub

private lemma notA_herm (S : SelfTestSetting ιA ιB) : S.notA.IsHermitian := by
  simp only [notA, Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    (S.PA_herm _ _).eq, Complex.star_def, Complex.conj_ofReal]

private lemma notB_herm (S : SelfTestSetting ιA ιB) : S.notB.IsHermitian :=
  S.swap.notA_herm

private lemma notA_eq_notB_on_psi (S : SelfTestSetting ιA ιB) :
    S.notA * S.Ψ = S.Ψ * S.notBᵀ := by
  simp only [notA, notB, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, (S.proposition_1 _ _).2]

private lemma notA_maps_suppA (S : SelfTestSetting ιA ιB) {v : EuclideanSpace ℂ ιA}
    (hv : v ∈ S.suppA) : Matrix.toEuclideanLin S.notA v ∈ S.suppA := by
  have h1 := S.PA_maps_suppA .posPi8 false hv
  have h2 := S.PA_maps_suppA .negPi8 false hv
  have heq : Matrix.toEuclideanLin S.notA v =
      (Real.sqrt 2 : ℂ) • (Matrix.toEuclideanLin (S.PA .posPi8 false) v -
        Matrix.toEuclideanLin (S.PA .negPi8 false) v) := by
    ext i
    simp [notA, toEuclideanLin_eq_toLp, Matrix.smul_mulVec, Matrix.sub_mulVec]
  rw [heq]
  exact S.suppA.smul_mem _ (S.suppA.sub_mem h1 h2)

private lemma notB_maps_suppB (S : SelfTestSetting ιA ιB) {w : EuclideanSpace ℂ ιB}
    (hw : w ∈ S.suppB) : Matrix.toEuclideanLin S.notB w ∈ S.suppB :=
  S.swap.notA_maps_suppA hw

private lemma obsA_obsB_correlator (S : SelfTestSetting ιA ιB) (α β : TestAngle) :
    (frobInner (S.obsA α * S.Ψ) (S.Ψ * (S.obsB β)ᵀ)).re =
      Real.cos (2 * (α.toReal - β.toReal)) := by
  have hterm : ∀ a b : Bool,
      frobInner (S.PA α a * S.Ψ) (S.Ψ * (S.PB β b)ᵀ) =
        frobInner (S.PA α a * S.Ψ * (S.PB β b)ᵀ) (S.PA α a * S.Ψ * (S.PB β b)ᵀ) := by
    intro a b
    conv_rhs =>
      rw [frobInner_mul_right, frobInner_mul_left, (S.PA_herm α a).eq, (S.PB_transpose_herm β b).eq]
    conv_lhs =>
      rw [frobInner_mul_left, (S.PA_herm α a).eq]
    simp only [Matrix.mul_assoc, S.PB_transpose_idem]
    rw [← Matrix.mul_assoc (S.PA α a) (S.PA α a), S.PA_idem]
  have hre : ∀ a b : Bool,
      (frobInner (S.PA α a * S.Ψ) (S.Ψ * (S.PB β b)ᵀ)).re = idealProb α β a b := by
    intro a b
    rw [hterm a b]
    exact S.prob_eq α β a b
  simp only [obsA, obsB, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub,
    frobInner_sub_left, frobInner_sub_right, Complex.sub_re, hre]
  linarith [idealProb_correlator α β]

private lemma obsA_normSq (S : SelfTestSetting ιA ιB) (α : TestAngle) :
    frobNormSq (S.obsA α * S.Ψ) = 1 := by
  unfold frobNormSq
  rw [frobInner_mul_left, ← Matrix.mul_assoc, (S.obsA_herm α).eq, S.obsA_sq, Matrix.one_mul]
  exact S.psi_normSq

private lemma obsA_pos_add_neg_psi (S : SelfTestSetting ιA ιB) :
    (S.obsA .posPi8 + S.obsA .negPi8) * S.Ψ = (Real.sqrt 2 : ℂ) • (S.obsA .zero * S.Ψ) := by
  let X := (S.obsA .posPi8 + S.obsA .negPi8) * S.Ψ - (Real.sqrt 2 : ℂ) • (S.obsA .zero * S.Ψ)
  suffices h0 : frobNormSq X = 0 by
    exact sub_eq_zero.mp ((frobNormSq_eq_zero_iff X).mp h0)
  have hpz : (frobInner (S.obsA .posPi8 * S.Ψ) (S.obsA .zero * S.Ψ)).re = Real.sqrt 2 / 2 := by
    rw [S.obsA_eq_obsB_on_psi .zero, S.obsA_obsB_correlator]
    have : 2 * (TestAngle.posPi8.toReal - TestAngle.zero.toReal) = Real.pi / 4 := by
      simp [TestAngle.toReal]; ring
    rw [this, Real.cos_pi_div_four]
  have hmz : (frobInner (S.obsA .negPi8 * S.Ψ) (S.obsA .zero * S.Ψ)).re = Real.sqrt 2 / 2 := by
    rw [S.obsA_eq_obsB_on_psi .zero, S.obsA_obsB_correlator]
    have : 2 * (TestAngle.negPi8.toReal - TestAngle.zero.toReal) = -(Real.pi / 4) := by
      simp [TestAngle.toReal]; ring
    rw [this, Real.cos_neg, Real.cos_pi_div_four]
  have hpm : (frobInner (S.obsA .posPi8 * S.Ψ) (S.obsA .negPi8 * S.Ψ)).re = 0 := by
    rw [S.obsA_eq_obsB_on_psi .negPi8, S.obsA_obsB_correlator]
    have : 2 * (TestAngle.posPi8.toReal - TestAngle.negPi8.toReal) = Real.pi / 2 := by
      simp [TestAngle.toReal]; ring
    rw [this, Real.cos_pi_div_two]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsum_norm : frobNormSq ((S.obsA .posPi8 + S.obsA .negPi8) * S.Ψ) = 2 := by
    rw [Matrix.add_mul]
    unfold frobNormSq
    rw [frobInner_add_left, frobInner_add_right, frobInner_add_right]
    simp only [Complex.add_re]
    have h1 := S.obsA_normSq .posPi8
    have h2 := S.obsA_normSq .negPi8
    unfold frobNormSq at h1 h2
    linarith [frobInner_re_symm (S.obsA .posPi8 * S.Ψ) (S.obsA .negPi8 * S.Ψ), hpm]
  have hsc_norm : frobNormSq ((Real.sqrt 2 : ℂ) • (S.obsA .zero * S.Ψ)) = 2 := by
    unfold frobNormSq
    rw [frobInner_smul_left, frobInner_smul_right, Complex.star_def, Complex.conj_ofReal]
    have h3 := S.obsA_normSq .zero
    unfold frobNormSq at h3
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [h3]
    nlinarith [hsq2]
  have hcross : (frobInner ((S.obsA .posPi8 + S.obsA .negPi8) * S.Ψ)
      ((Real.sqrt 2 : ℂ) • (S.obsA .zero * S.Ψ))).re = 2 := by
    rw [Matrix.add_mul, frobInner_add_left, frobInner_smul_right, frobInner_smul_right]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rw [hpz, hmz]
    nlinarith [hsq2]
  dsimp only [X]
  rw [frobNormSq_sub, hsum_norm, hsc_norm, hcross]
  ring

private lemma obsB_pos_add_neg_psi (S : SelfTestSetting ιA ιB) :
    S.Ψ * (S.obsB .posPi8 + S.obsB .negPi8)ᵀ = (Real.sqrt 2 : ℂ) • (S.Ψ * (S.obsB .zero)ᵀ) := by
  have h := congrArg Matrix.transpose S.swap.obsA_pos_add_neg_psi
  simpa [SelfTestSetting.swap, obsA, obsB, Matrix.transpose_mul, Matrix.transpose_smul] using h

private lemma obsA_pos_neg_anticomm_psi (S : SelfTestSetting ιA ιB) :
    (S.obsA .posPi8 * S.obsA .negPi8 + S.obsA .negPi8 * S.obsA .posPi8) * S.Ψ = 0 := by
  have hzp : (Real.sqrt 2 : ℂ) • (S.obsA .zero * S.obsA .posPi8 * S.Ψ) =
      (1 + S.obsA .negPi8 * S.obsA .posPi8) * S.Ψ := by
    calc
      (Real.sqrt 2 : ℂ) • (S.obsA .zero * S.obsA .posPi8 * S.Ψ)
          = (Real.sqrt 2 : ℂ) • (S.obsA .zero * (S.Ψ * (S.obsB .posPi8)ᵀ)) := by
              rw [Matrix.mul_assoc, S.obsA_eq_obsB_on_psi .posPi8]
      _ = ((Real.sqrt 2 : ℂ) • (S.Ψ * (S.obsB .zero)ᵀ)) * (S.obsB .posPi8)ᵀ := by
              rw [← Matrix.mul_assoc, S.obsA_eq_obsB_on_psi .zero, Matrix.smul_mul]
      _ = S.Ψ * ((S.obsB .posPi8)ᵀ + (S.obsB .negPi8)ᵀ) * (S.obsB .posPi8)ᵀ := by
              rw [← S.obsB_pos_add_neg_psi, Matrix.transpose_add]
      _ = S.Ψ * ((S.obsB .posPi8)ᵀ * (S.obsB .posPi8)ᵀ) +
            (S.Ψ * (S.obsB .negPi8)ᵀ) * (S.obsB .posPi8)ᵀ := by
              simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = S.Ψ + S.obsA .negPi8 * (S.Ψ * (S.obsB .posPi8)ᵀ) := by
              rw [S.obsB_transpose_sq, Matrix.mul_one, ← S.obsA_eq_obsB_on_psi .negPi8, Matrix.mul_assoc]
      _ = (1 + S.obsA .negPi8 * S.obsA .posPi8) * S.Ψ := by
              rw [← S.obsA_eq_obsB_on_psi .posPi8]
              simp [Matrix.add_mul, Matrix.mul_assoc]
  have hzm : (Real.sqrt 2 : ℂ) • (S.obsA .zero * S.obsA .negPi8 * S.Ψ) =
      (1 + S.obsA .posPi8 * S.obsA .negPi8) * S.Ψ := by
    calc
      (Real.sqrt 2 : ℂ) • (S.obsA .zero * S.obsA .negPi8 * S.Ψ)
          = (Real.sqrt 2 : ℂ) • (S.obsA .zero * (S.Ψ * (S.obsB .negPi8)ᵀ)) := by
              rw [Matrix.mul_assoc, S.obsA_eq_obsB_on_psi .negPi8]
      _ = ((Real.sqrt 2 : ℂ) • (S.Ψ * (S.obsB .zero)ᵀ)) * (S.obsB .negPi8)ᵀ := by
              rw [← Matrix.mul_assoc, S.obsA_eq_obsB_on_psi .zero, Matrix.smul_mul]
      _ = S.Ψ * ((S.obsB .posPi8)ᵀ + (S.obsB .negPi8)ᵀ) * (S.obsB .negPi8)ᵀ := by
              rw [← S.obsB_pos_add_neg_psi, Matrix.transpose_add]
      _ = (S.Ψ * (S.obsB .posPi8)ᵀ) * (S.obsB .negPi8)ᵀ +
            S.Ψ * ((S.obsB .negPi8)ᵀ * (S.obsB .negPi8)ᵀ) := by
              simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = S.obsA .posPi8 * (S.Ψ * (S.obsB .negPi8)ᵀ) + S.Ψ := by
              rw [S.obsB_transpose_sq, Matrix.mul_one, ← S.obsA_eq_obsB_on_psi .posPi8, Matrix.mul_assoc]
      _ = (1 + S.obsA .posPi8 * S.obsA .negPi8) * S.Ψ := by
              rw [← S.obsA_eq_obsB_on_psi .negPi8]
              simp [Matrix.add_mul, Matrix.mul_assoc, add_comm]
  have hsum := congrArg₂ (· + ·) hzp hzm
  have hlhs : (Real.sqrt 2 : ℂ) • (S.obsA .zero * S.obsA .posPi8 * S.Ψ) +
      (Real.sqrt 2 : ℂ) • (S.obsA .zero * S.obsA .negPi8 * S.Ψ) = (2 : ℂ) • S.Ψ := by
    calc
      _ = (Real.sqrt 2 : ℂ) • (S.obsA .zero * ((S.obsA .posPi8 + S.obsA .negPi8) * S.Ψ)) := by
            rw [← smul_add]; congr 1; simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) • ((S.obsA .zero * S.obsA .zero) * S.Ψ) := by
            rw [S.obsA_pos_add_neg_psi, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      _ = (2 : ℂ) • S.Ψ := by
            rw [S.obsA_sq, Matrix.one_mul]
            congr 1
            exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [hlhs] at hsum
  have hrhs : (1 + S.obsA .negPi8 * S.obsA .posPi8) * S.Ψ +
      (1 + S.obsA .posPi8 * S.obsA .negPi8) * S.Ψ =
      (2 : ℂ) • S.Ψ + (S.obsA .posPi8 * S.obsA .negPi8 + S.obsA .negPi8 * S.obsA .posPi8) * S.Ψ := by
    simp only [Matrix.add_mul, Matrix.one_mul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hrhs] at hsum
  exact add_left_cancel (a := (2 : ℂ) • S.Ψ) (by simpa [add_zero] using hsum.symm)

/-- On `|Ψ⟩`, `N_{Ã}² |Ψ⟩ = |Ψ⟩`. -/
theorem notA_sq_psi (S : SelfTestSetting ιA ιB) :
    S.notA * S.notA * S.Ψ = S.Ψ := by
  rw [S.notA_eq_inv_sqrt_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_mul]
  have hmul : (S.obsA .posPi8 - S.obsA .negPi8) * (S.obsA .posPi8 - S.obsA .negPi8) =
      (2 : ℂ) • 1 - (S.obsA .posPi8 * S.obsA .negPi8 + S.obsA .negPi8 * S.obsA .posPi8) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, S.obsA_sq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hmul, Matrix.sub_mul, S.obsA_pos_neg_anticomm_psi, sub_zero, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  have h1 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 2 = 1 := by
    have := inv_sqrt_two_mul_self
    exact_mod_cast (by linarith : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2 = 1)
  rw [h1, one_smul]

/-- On `|Ψ⟩`, `N_{Ã}` anticommutes with `Z_{Ã} = A_0`. -/
theorem notA_obsZ_anticomm_psi (S : SelfTestSetting ιA ιB) :
    (S.notA * S.obsA .zero + S.obsA .zero * S.notA) * S.Ψ = 0 := by
  have hpz : (Real.sqrt 2 : ℂ) • (S.obsA .posPi8 * S.obsA .zero * S.Ψ) =
      (1 + S.obsA .posPi8 * S.obsA .negPi8) * S.Ψ := by
    calc
      (Real.sqrt 2 : ℂ) • (S.obsA .posPi8 * S.obsA .zero * S.Ψ)
          = S.obsA .posPi8 * ((Real.sqrt 2 : ℂ) • (S.obsA .zero * S.Ψ)) := by
              rw [Matrix.mul_smul, Matrix.mul_assoc]
      _ = S.obsA .posPi8 * ((S.obsA .posPi8 + S.obsA .negPi8) * S.Ψ) := by
              rw [S.obsA_pos_add_neg_psi]
      _ = (1 + S.obsA .posPi8 * S.obsA .negPi8) * S.Ψ := by
              simp [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, S.obsA_sq]
  have hmz : (Real.sqrt 2 : ℂ) • (S.obsA .negPi8 * S.obsA .zero * S.Ψ) =
      (1 + S.obsA .negPi8 * S.obsA .posPi8) * S.Ψ := by
    calc
      (Real.sqrt 2 : ℂ) • (S.obsA .negPi8 * S.obsA .zero * S.Ψ)
          = S.obsA .negPi8 * ((Real.sqrt 2 : ℂ) • (S.obsA .zero * S.Ψ)) := by
              rw [Matrix.mul_smul, Matrix.mul_assoc]
      _ = S.obsA .negPi8 * ((S.obsA .posPi8 + S.obsA .negPi8) * S.Ψ) := by
              rw [S.obsA_pos_add_neg_psi]
      _ = (1 + S.obsA .negPi8 * S.obsA .posPi8) * S.Ψ := by
              simp [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, S.obsA_sq, add_comm]
  have hzp : (Real.sqrt 2 : ℂ) • (S.obsA .zero * S.obsA .posPi8 * S.Ψ) =
      (1 + S.obsA .negPi8 * S.obsA .posPi8) * S.Ψ := by
    calc
      (Real.sqrt 2 : ℂ) • (S.obsA .zero * S.obsA .posPi8 * S.Ψ)
          = ((Real.sqrt 2 : ℂ) • (S.Ψ * (S.obsB .zero)ᵀ)) * (S.obsB .posPi8)ᵀ := by
              rw [Matrix.mul_assoc, S.obsA_eq_obsB_on_psi .posPi8, ← Matrix.mul_assoc,
                S.obsA_eq_obsB_on_psi .zero, Matrix.smul_mul]
      _ = S.Ψ * ((S.obsB .posPi8)ᵀ + (S.obsB .negPi8)ᵀ) * (S.obsB .posPi8)ᵀ := by
              rw [← S.obsB_pos_add_neg_psi, Matrix.transpose_add]
      _ = (1 + S.obsA .negPi8 * S.obsA .posPi8) * S.Ψ := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, S.obsB_transpose_sq, Matrix.mul_one]
              rw [← Matrix.mul_assoc S.Ψ, ← S.obsA_eq_obsB_on_psi .negPi8, Matrix.mul_assoc,
                ← S.obsA_eq_obsB_on_psi .posPi8]
              simp [Matrix.one_mul]
  have hzm : (Real.sqrt 2 : ℂ) • (S.obsA .zero * S.obsA .negPi8 * S.Ψ) =
      (1 + S.obsA .posPi8 * S.obsA .negPi8) * S.Ψ := by
    calc
      (Real.sqrt 2 : ℂ) • (S.obsA .zero * S.obsA .negPi8 * S.Ψ)
          = ((Real.sqrt 2 : ℂ) • (S.Ψ * (S.obsB .zero)ᵀ)) * (S.obsB .negPi8)ᵀ := by
              rw [Matrix.mul_assoc, S.obsA_eq_obsB_on_psi .negPi8, ← Matrix.mul_assoc,
                S.obsA_eq_obsB_on_psi .zero, Matrix.smul_mul]
      _ = S.Ψ * ((S.obsB .posPi8)ᵀ + (S.obsB .negPi8)ᵀ) * (S.obsB .negPi8)ᵀ := by
              rw [← S.obsB_pos_add_neg_psi, Matrix.transpose_add]
      _ = (1 + S.obsA .posPi8 * S.obsA .negPi8) * S.Ψ := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, S.obsB_transpose_sq, Matrix.mul_one]
              rw [← Matrix.mul_assoc S.Ψ, ← S.obsA_eq_obsB_on_psi .posPi8, Matrix.mul_assoc,
                ← S.obsA_eq_obsB_on_psi .negPi8]
              simp [Matrix.one_mul, add_comm]
  have hsub1 : (Real.sqrt 2 : ℂ) • ((S.obsA .posPi8 - S.obsA .negPi8) * S.obsA .zero * S.Ψ) =
      (S.obsA .posPi8 * S.obsA .negPi8 - S.obsA .negPi8 * S.obsA .posPi8) * S.Ψ := by
    have := congrArg₂ (· - ·) hpz hmz
    have hr : (1 + S.obsA .posPi8 * S.obsA .negPi8) * S.Ψ -
        (1 + S.obsA .negPi8 * S.obsA .posPi8) * S.Ψ =
        (S.obsA .posPi8 * S.obsA .negPi8 - S.obsA .negPi8 * S.obsA .posPi8) * S.Ψ := by
      simp [Matrix.add_mul, Matrix.sub_mul]
    rw [hr] at this
    simpa [← smul_sub, Matrix.sub_mul, Matrix.mul_sub] using this
  have hsub2 : (Real.sqrt 2 : ℂ) • (S.obsA .zero * (S.obsA .posPi8 - S.obsA .negPi8) * S.Ψ) =
      -(S.obsA .posPi8 * S.obsA .negPi8 - S.obsA .negPi8 * S.obsA .posPi8) * S.Ψ := by
    have := congrArg₂ (· - ·) hzp hzm
    have hr : (1 + S.obsA .negPi8 * S.obsA .posPi8) * S.Ψ -
        (1 + S.obsA .posPi8 * S.obsA .negPi8) * S.Ψ =
        -(S.obsA .posPi8 * S.obsA .negPi8 - S.obsA .negPi8 * S.obsA .posPi8) * S.Ψ := by
      simp [Matrix.add_mul, Matrix.sub_mul, neg_sub]
    rw [hr] at this
    simpa [← smul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc] using this
  have hadd := congrArg₂ (· + ·) hsub1 hsub2
  simp only [← smul_add, Matrix.neg_mul, add_neg_cancel] at hadd
  rw [S.notA_eq_inv_sqrt_sub]
  have hzero : (S.obsA .posPi8 - S.obsA .negPi8) * S.obsA .zero * S.Ψ +
      S.obsA .zero * (S.obsA .posPi8 - S.obsA .negPi8) * S.Ψ = 0 := by
    have hsq : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    exact (smul_eq_zero.mp hadd).resolve_left hsq
  calc
    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (S.obsA .posPi8 - S.obsA .negPi8) * S.obsA .zero +
        S.obsA .zero * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (S.obsA .posPi8 - S.obsA .negPi8))) * S.Ψ
        = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
            ((S.obsA .posPi8 - S.obsA .negPi8) * S.obsA .zero * S.Ψ +
              S.obsA .zero * (S.obsA .posPi8 - S.obsA .negPi8) * S.Ψ) := by
            simp [Matrix.add_mul, Matrix.smul_mul, smul_add]
    _ = 0 := by rw [hzero, smul_zero]

/-- On `|Ψ⟩`, every Alice projector `P_{(α,a)}^{Ã}` equals the exact ideal `I, Z, X`
linear combination of `1, obsA .zero, notA`. -/
theorem PA_eq_pauli_combo_psi (S : SelfTestSetting ιA ιB) (α : TestAngle) (a : Bool) :
    S.PA α a * S.Ψ =
      (match α, a with
      | .zero, false => ((1 / 2 : ℝ) : ℂ) • (1 + S.obsA .zero)
      | .zero, true => ((1 / 2 : ℝ) : ℂ) • (1 - S.obsA .zero)
      | .posPi8, false =>
          ((1 / 2 : ℝ) : ℂ) • (1 + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (S.obsA .zero + S.notA))
      | .posPi8, true =>
          ((1 / 2 : ℝ) : ℂ) • (1 - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (S.obsA .zero + S.notA))
      | .negPi8, false =>
          ((1 / 2 : ℝ) : ℂ) • (1 + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (S.obsA .zero - S.notA))
      | .negPi8, true =>
          ((1 / 2 : ℝ) : ℂ) • (1 - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (S.obsA .zero - S.notA))) * S.Ψ := by
  have hAp : S.obsA .posPi8 * S.Ψ =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (S.obsA .zero + S.notA) * S.Ψ := by
    have h1 := S.obsA_pos_add_neg_psi
    have h2 : (S.obsA .posPi8 - S.obsA .negPi8) * S.Ψ = (Real.sqrt 2 : ℂ) • (S.notA * S.Ψ) := by
      rw [S.notA_eq_inv_sqrt_sub, Matrix.smul_mul, smul_smul]
      have : (Real.sqrt 2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 := by
        exact_mod_cast sqrt_two_mul_inv
      rw [this, one_smul]
    have hadd := congrArg₂ (· + ·) h1 h2
    have hhalf : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (Real.sqrt 2 : ℂ) = 1 := by
      rw [mul_comm]; exact_mod_cast sqrt_two_mul_inv
    have h2inv : (((1 / 2 : ℝ) : ℂ)) * (Real.sqrt 2 : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hreal : (1 / 2 : ℝ) * Real.sqrt 2 = (Real.sqrt 2)⁻¹ := by
        field_simp; linarith
      exact_mod_cast hreal
    calc
      S.obsA .posPi8 * S.Ψ
          = ((1 / 2 : ℝ) : ℂ) • ((S.obsA .posPi8 + S.obsA .negPi8) * S.Ψ +
              (S.obsA .posPi8 - S.obsA .negPi8) * S.Ψ) := by
            simp only [Matrix.add_mul, Matrix.sub_mul]
            ext i j
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            push_cast; ring
      _ = ((1 / 2 : ℝ) : ℂ) • ((Real.sqrt 2 : ℂ) • (S.obsA .zero * S.Ψ) +
            (Real.sqrt 2 : ℂ) • (S.notA * S.Ψ)) := by rw [hadd]
      _ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (S.obsA .zero + S.notA) * S.Ψ := by
            rw [← smul_add, smul_smul, h2inv, ← Matrix.add_mul, ← Matrix.smul_mul]
  have hAm : S.obsA .negPi8 * S.Ψ =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (S.obsA .zero - S.notA) * S.Ψ := by
    have h1 := S.obsA_pos_add_neg_psi
    have h2 : (S.obsA .posPi8 - S.obsA .negPi8) * S.Ψ = (Real.sqrt 2 : ℂ) • (S.notA * S.Ψ) := by
      rw [S.notA_eq_inv_sqrt_sub, Matrix.smul_mul, smul_smul]
      have : (Real.sqrt 2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 := by
        exact_mod_cast sqrt_two_mul_inv
      rw [this, one_smul]
    have hsub := congrArg₂ (· - ·) h1 h2
    have h2inv : (((1 / 2 : ℝ) : ℂ)) * (Real.sqrt 2 : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hreal : (1 / 2 : ℝ) * Real.sqrt 2 = (Real.sqrt 2)⁻¹ := by
        field_simp; linarith
      exact_mod_cast hreal
    calc
      S.obsA .negPi8 * S.Ψ
          = ((1 / 2 : ℝ) : ℂ) • ((S.obsA .posPi8 + S.obsA .negPi8) * S.Ψ -
              (S.obsA .posPi8 - S.obsA .negPi8) * S.Ψ) := by
            simp only [Matrix.add_mul, Matrix.sub_mul]
            ext i j
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            push_cast; ring
      _ = ((1 / 2 : ℝ) : ℂ) • ((Real.sqrt 2 : ℂ) • (S.obsA .zero * S.Ψ) -
            (Real.sqrt 2 : ℂ) • (S.notA * S.Ψ)) := by rw [hsub]
      _ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (S.obsA .zero - S.notA) * S.Ψ := by
            rw [← smul_sub, smul_smul, h2inv, ← Matrix.sub_mul, ← Matrix.smul_mul]
  have hP0 : ∀ γ : TestAngle, S.PA γ false = ((1 / 2 : ℝ) : ℂ) • (1 + S.obsA γ) := by
    intro γ
    have hsum := S.PA_sum γ
    ext i j
    have hij := congrFun (congrFun hsum i) j
    simp only [obsA, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    rw [← hij]; push_cast; ring
  have hP1 : ∀ γ : TestAngle, S.PA γ true = ((1 / 2 : ℝ) : ℂ) • (1 - S.obsA γ) := by
    intro γ
    have hsum := S.PA_sum γ
    ext i j
    have hij := congrFun (congrFun hsum i) j
    simp only [obsA, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    rw [← hij]; push_cast; ring
  cases α <;> cases a
  · rw [hP0, Matrix.smul_mul, Matrix.add_mul, hAm, ← Matrix.add_mul, ← Matrix.smul_mul]
  · rw [hP1, Matrix.smul_mul, Matrix.sub_mul, hAm, ← Matrix.sub_mul, ← Matrix.smul_mul]
  · rw [hP0]
  · rw [hP1]
  · rw [hP0, Matrix.smul_mul, Matrix.add_mul, hAp, ← Matrix.add_mul, ← Matrix.smul_mul]
  · rw [hP1, Matrix.smul_mul, Matrix.sub_mul, hAp, ← Matrix.sub_mul, ← Matrix.smul_mul]

/-- Lifting the algebra to Alice's reduced-state support `Â` via Proposition 4. -/
private lemma notA_sq_on_suppA (S : SelfTestSetting ιA ιB) {v : EuclideanSpace ℂ ιA}
    (hv : v ∈ S.suppA) : S.notA *ᵥ (S.notA *ᵥ v.ofLp) = v.ofLp := by
  have h := ((S.proposition_4_left (S.notA * S.notA) 1).1).mp
    (by simpa [Matrix.one_mul] using S.notA_sq_psi) v hv
  simpa [Matrix.mulVec_mulVec] using h

private lemma notA_obsZ_anticomm_on_suppA (S : SelfTestSetting ιA ιB) {v : EuclideanSpace ℂ ιA}
    (hv : v ∈ S.suppA) :
    S.notA *ᵥ (S.obsA .zero *ᵥ v.ofLp) = -(S.obsA .zero *ᵥ (S.notA *ᵥ v.ofLp)) := by
  have h := ((S.proposition_4_left (S.notA * S.obsA .zero + S.obsA .zero * S.notA) 0).1).mp
    (by simpa [Matrix.zero_mul] using S.notA_obsZ_anticomm_psi) v hv
  simp only [Matrix.add_mulVec, Matrix.zero_mulVec, ← Matrix.mulVec_mulVec] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma notA_swaps_P0_P1_on_suppA (S : SelfTestSetting ιA ιB) {v : EuclideanSpace ℂ ιA}
    (hv : v ∈ S.suppA) :
    S.PA .zero false *ᵥ (S.notA *ᵥ v.ofLp) = S.notA *ᵥ (S.PA .zero true *ᵥ v.ofLp) ∧
    S.PA .zero true *ᵥ (S.notA *ᵥ v.ofLp) = S.notA *ᵥ (S.PA .zero false *ᵥ v.ofLp) := by
  have hanti := S.notA_obsZ_anticomm_on_suppA hv
  have hP0 : S.PA .zero false = ((1 / 2 : ℝ) : ℂ) • (1 + S.obsA .zero) := by
    have hsum := S.PA_sum .zero
    ext i j
    have hij := congrFun (congrFun hsum i) j
    simp only [obsA, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    rw [← hij]; push_cast; ring
  have hP1 : S.PA .zero true = ((1 / 2 : ℝ) : ℂ) • (1 - S.obsA .zero) := by
    have hsum := S.PA_sum .zero
    ext i j
    have hij := congrFun (congrFun hsum i) j
    simp only [obsA, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    rw [← hij]; push_cast; ring
  constructor
  · rw [hP0, hP1]
    simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_smul, Matrix.mulVec_sub]
    ext i
    have hi := congrFun hanti i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul] at hi ⊢
    rw [hi]; ring
  · rw [hP0, hP1]
    simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_smul, Matrix.mulVec_add]
    ext i
    have hi := congrFun hanti i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul] at hi ⊢
    rw [hi]; ring

/-! ### Section 4: Theorem 1 — Local Isometries `U_{Â}` and `U_{B̂}` (§III, §V.B) -/

/-- Alice's garbage Hilbert space `E_A = { v ∈ Â | P_{(0,0)}^{Ã} v = v } = ran(P_{(0,0)}^{Â})`. -/
noncomputable def garbageA (S : SelfTestSetting ιA ιB) : Submodule ℂ (EuclideanSpace ℂ ιA) :=
  S.suppA ⊓ LinearMap.ker (Matrix.toEuclideanLin (1 - S.PA .zero false))

/-- Bob's garbage Hilbert space `E_B = { w ∈ B̂ | P_{(0,0)}^{B̃} w = w } = ran(P_{(0,0)}^{B̂})`. -/
noncomputable def garbageB (S : SelfTestSetting ιA ιB) : Submodule ℂ (EuclideanSpace ℂ ιB) :=
  S.swap.garbageA

private lemma mem_garbageA_iff (S : SelfTestSetting ιA ιB) (v : EuclideanSpace ℂ ιA) :
    v ∈ S.garbageA ↔ v ∈ S.suppA ∧ S.PA .zero false *ᵥ v.ofLp = v.ofLp := by
  simp only [garbageA, Submodule.mem_inf, LinearMap.mem_ker, toEuclideanLin_eq_toLp,
    Matrix.sub_mulVec, Matrix.one_mulVec]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have := congrArg WithLp.ofLp h2
    exact (sub_eq_zero.mp this).symm
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    ext i
    simp [h2]

private lemma PA_zero_false_mem_garbageA (S : SelfTestSetting ιA ιB) {v : EuclideanSpace ℂ ιA}
    (hv : v ∈ S.suppA) : Matrix.toEuclideanLin (S.PA .zero false) v ∈ S.garbageA := by
  rw [S.mem_garbageA_iff]
  refine ⟨S.PA_maps_suppA .zero false hv, ?_⟩
  simp [toEuclideanLin_eq_toLp, Matrix.mulVec_mulVec, S.PA_idem]

private lemma notA_PA_zero_true_mem_garbageA (S : SelfTestSetting ιA ιB) {v : EuclideanSpace ℂ ιA}
    (hv : v ∈ S.suppA) :
    Matrix.toEuclideanLin S.notA (Matrix.toEuclideanLin (S.PA .zero true) v) ∈ S.garbageA := by
  rw [S.mem_garbageA_iff]
  have h1 := S.PA_maps_suppA .zero true hv
  refine ⟨S.notA_maps_suppA h1, ?_⟩
  have hswap := (S.notA_swaps_P0_P1_on_suppA h1).1
  simp only [toEuclideanLin_eq_toLp] at hswap ⊢
  rw [hswap]
  congr 1
  rw [Matrix.mulVec_mulVec, S.PA_idem]

/-- Helper: Hermitian matrix inner product transfer `⟪M v, w⟫ = ⟪v, M w⟫`. -/
private lemma inner_toEuclideanLin_hermitian {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) (v w : EuclideanSpace ℂ n) :
    ⟪Matrix.toEuclideanLin M v, w⟫_ℂ = ⟪v, Matrix.toEuclideanLin M w⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [toEuclideanLin_eq_toLp, Matrix.mulVec, dotProduct, RCLike.inner_apply,
    map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hji : (starRingEnd ℂ) (M i j) = M j i := congrFun (congrFun hM.eq j) i
  rw [hji]; ring

/-- Dimension of Alice's garbage space `E_A`. -/
noncomputable def dimEA (S : SelfTestSetting ιA ιB) : ℕ := Module.finrank ℂ S.garbageA

/-- Dimension of Bob's garbage space `E_B`. -/
noncomputable def dimEB (S : SelfTestSetting ιA ιB) : ℕ := Module.finrank ℂ S.garbageB

/-- Chosen orthonormal basis of `E_A`. -/
noncomputable def basisEA (S : SelfTestSetting ιA ιB) :
    OrthonormalBasis (Fin S.dimEA) ℂ S.garbageA :=
  stdOrthonormalBasis ℂ S.garbageA

/-- Chosen orthonormal basis of `E_B`. -/
noncomputable def basisEB (S : SelfTestSetting ιA ιB) :
    OrthonormalBasis (Fin S.dimEB) ℂ S.garbageB :=
  stdOrthonormalBasis ℂ S.garbageB

/-- Local linear isometry equivalence `U_{Â} : Â ≃ₗᵢ[ℂ] ℂ² ⊗ E_A` (realized as
`EuclideanSpace ℂ (Fin 2 × Fin dimEA)`), corresponding to Mayers–Yao's SWAP extraction
`v ↦ |0⟩ ⊗ P_{(0,0)}^{Â} v + |1⟩ ⊗ N_{Â} P_{(0,1)}^{Â} v`. -/
noncomputable def localIsoA (S : SelfTestSetting ιA ιB) :
    S.suppA ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2 × Fin S.dimEA) where
  toFun v := WithLp.toLp 2 fun p =>
    match p.1 with
    | ⟨0, _⟩ => ⟪(S.basisEA p.2 : EuclideanSpace ℂ ιA),
        Matrix.toEuclideanLin (S.PA .zero false) v.1⟫_ℂ
    | ⟨1, _⟩ => ⟪(S.basisEA p.2 : EuclideanSpace ℂ ιA),
        Matrix.toEuclideanLin S.notA (Matrix.toEuclideanLin (S.PA .zero true) v.1)⟫_ℂ
  map_add' x y := by
    ext ⟨a, k⟩
    fin_cases a <;> simp [map_add, inner_add_right]
  map_smul' c x := by
    ext ⟨a, k⟩
    fin_cases a <;> simp [map_smul, inner_smul_right]
  invFun f :=
    ⟨∑ k : Fin S.dimEA, f (0, k) • (S.basisEA k : EuclideanSpace ℂ ιA) +
     ∑ k : Fin S.dimEA, f (1, k) • Matrix.toEuclideanLin S.notA
       (S.basisEA k : EuclideanSpace ℂ ιA),
      S.suppA.add_mem
        (S.suppA.sum_mem fun k _ => S.suppA.smul_mem _ (S.basisEA k).2.1)
        (S.suppA.sum_mem fun k _ => S.suppA.smul_mem _ (by
          have hv : (S.basisEA k : EuclideanSpace ℂ ιA) ∈ S.suppA := (S.basisEA k).2.1
          have heq : Matrix.toEuclideanLin S.notA (S.basisEA k : EuclideanSpace ℂ ιA) =
              (Real.sqrt 2 : ℂ) •
                (Matrix.toEuclideanLin (S.PA .posPi8 false) (S.basisEA k : EuclideanSpace ℂ ιA) -
                 Matrix.toEuclideanLin (S.PA .negPi8 false) (S.basisEA k : EuclideanSpace ℂ ιA)) := by
            ext i
            simp [notA, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.smul_mulVec,
              Matrix.sub_mulVec]
          rw [heq]
          exact S.suppA.smul_mem _ (S.suppA.sub_mem (S.PA_maps_suppA .posPi8 false hv)
            (S.PA_maps_suppA .negPi8 false hv))))⟩
  left_inv v := by
    apply Subtype.ext
    have hv0 : Matrix.toEuclideanLin (S.PA .zero false) v.1 =
        ∑ k : Fin S.dimEA,
          ⟪(S.basisEA k : EuclideanSpace ℂ ιA), Matrix.toEuclideanLin (S.PA .zero false) v.1⟫_ℂ •
            (S.basisEA k : EuclideanSpace ℂ ιA) := by
      let g0 : S.garbageA := ⟨Matrix.toEuclideanLin (S.PA .zero false) v.1,
        S.PA_zero_false_mem_garbageA v.2⟩
      have hrep := (S.basisEA.sum_repr' g0).symm
      simpa [g0, Submodule.coe_sum] using congrArg Subtype.val hrep
    have hv1_g : Matrix.toEuclideanLin S.notA (Matrix.toEuclideanLin (S.PA .zero true) v.1) =
        ∑ k : Fin S.dimEA,
          ⟪(S.basisEA k : EuclideanSpace ℂ ιA),
            Matrix.toEuclideanLin S.notA (Matrix.toEuclideanLin (S.PA .zero true) v.1)⟫_ℂ •
            (S.basisEA k : EuclideanSpace ℂ ιA) := by
      let g1 : S.garbageA := ⟨Matrix.toEuclideanLin S.notA
        (Matrix.toEuclideanLin (S.PA .zero true) v.1), S.notA_PA_zero_true_mem_garbageA v.2⟩
      have hrep := (S.basisEA.sum_repr' g1).symm
      simpa [g1, Submodule.coe_sum] using congrArg Subtype.val hrep
    have hv1 : Matrix.toEuclideanLin (S.PA .zero true) v.1 =
        ∑ k : Fin S.dimEA,
          ⟪(S.basisEA k : EuclideanSpace ℂ ιA),
            Matrix.toEuclideanLin S.notA (Matrix.toEuclideanLin (S.PA .zero true) v.1)⟫_ℂ •
            Matrix.toEuclideanLin S.notA (S.basisEA k : EuclideanSpace ℂ ιA) := by
      have hsq : Matrix.toEuclideanLin S.notA
          (Matrix.toEuclideanLin S.notA (Matrix.toEuclideanLin (S.PA .zero true) v.1)) =
          Matrix.toEuclideanLin (S.PA .zero true) v.1 := by
        ext i
        exact congrFun (S.notA_sq_on_suppA (S.PA_maps_suppA .zero true v.2)) i
      conv_lhs => rw [← hsq, hv1_g, map_sum]
      refine Finset.sum_congr rfl fun k _ => map_smul _ _ _
    have hsum : Matrix.toEuclideanLin (S.PA .zero false) v.1 +
        Matrix.toEuclideanLin (S.PA .zero true) v.1 = v.1 := by
      ext i
      change (S.PA .zero false *ᵥ v.1.ofLp) i + (S.PA .zero true *ᵥ v.1.ofLp) i = v.1.ofLp i
      rw [← Pi.add_apply, ← Matrix.add_mulVec, S.PA_sum, Matrix.one_mulVec]
    change ∑ k : Fin S.dimEA,
        ⟪(S.basisEA k : EuclideanSpace ℂ ιA), Matrix.toEuclideanLin (S.PA .zero false) v.1⟫_ℂ •
          (S.basisEA k : EuclideanSpace ℂ ιA) +
      ∑ k : Fin S.dimEA,
        ⟪(S.basisEA k : EuclideanSpace ℂ ιA),
          Matrix.toEuclideanLin S.notA (Matrix.toEuclideanLin (S.PA .zero true) v.1)⟫_ℂ •
          Matrix.toEuclideanLin S.notA (S.basisEA k : EuclideanSpace ℂ ιA) = v.1
    rw [← hv0, ← hv1, hsum]
  right_inv f := by
    have hPA0_basis : ∀ k : Fin S.dimEA,
        Matrix.toEuclideanLin (S.PA .zero false) (S.basisEA k : EuclideanSpace ℂ ιA) =
          (S.basisEA k : EuclideanSpace ℂ ιA) := by
      intro k
      ext i
      exact congrFun ((S.mem_garbageA_iff _).mp (S.basisEA k).2).2 i
    have hPA1_basis : ∀ k : Fin S.dimEA,
        Matrix.toEuclideanLin (S.PA .zero true) (S.basisEA k : EuclideanSpace ℂ ιA) = 0 := by
      intro k
      have hsum : Matrix.toEuclideanLin (S.PA .zero false) (S.basisEA k : EuclideanSpace ℂ ιA) +
          Matrix.toEuclideanLin (S.PA .zero true) (S.basisEA k : EuclideanSpace ℂ ιA) =
          (S.basisEA k : EuclideanSpace ℂ ιA) := by
        ext i
        change (S.PA .zero false *ᵥ (S.basisEA k : EuclideanSpace ℂ ιA).ofLp) i +
          (S.PA .zero true *ᵥ (S.basisEA k : EuclideanSpace ℂ ιA).ofLp) i =
          (S.basisEA k : EuclideanSpace ℂ ιA).ofLp i
        rw [← Pi.add_apply, ← Matrix.add_mulVec, S.PA_sum, Matrix.one_mulVec]
      rw [hPA0_basis k] at hsum
      exact add_left_cancel (a := (S.basisEA k : EuclideanSpace ℂ ιA)) (by simpa [add_zero] using hsum)
    have hPA0_not_basis : ∀ k : Fin S.dimEA,
        Matrix.toEuclideanLin (S.PA .zero false)
          (Matrix.toEuclideanLin S.notA (S.basisEA k : EuclideanSpace ℂ ιA)) = 0 := by
      intro k
      have hv := ((S.mem_garbageA_iff _).mp (S.basisEA k).2).1
      have hsw := (S.notA_swaps_P0_P1_on_suppA hv).1
      have h0 : S.PA .zero true *ᵥ (S.basisEA k : EuclideanSpace ℂ ιA).ofLp = 0 :=
        congrArg WithLp.ofLp (hPA1_basis k)
      ext i
      have hi := congrFun hsw i
      simp only [toEuclideanLin_eq_toLp] at hi ⊢
      rw [hi, h0, Matrix.mulVec_zero, Pi.zero_apply]
      rfl
    have hPA1_not_basis : ∀ k : Fin S.dimEA,
        Matrix.toEuclideanLin (S.PA .zero true)
          (Matrix.toEuclideanLin S.notA (S.basisEA k : EuclideanSpace ℂ ιA)) =
          Matrix.toEuclideanLin S.notA (S.basisEA k : EuclideanSpace ℂ ιA) := by
      intro k
      have hv := ((S.mem_garbageA_iff _).mp (S.basisEA k).2).1
      have hsw := (S.notA_swaps_P0_P1_on_suppA hv).2
      have h0 := ((S.mem_garbageA_iff _).mp (S.basisEA k).2).2
      ext i
      have hi := congrFun hsw i
      simp only [toEuclideanLin_eq_toLp] at hi ⊢
      rw [hi, h0]
    have hnot_sq_basis : ∀ k : Fin S.dimEA,
        Matrix.toEuclideanLin S.notA
          (Matrix.toEuclideanLin S.notA (S.basisEA k : EuclideanSpace ℂ ιA)) =
          (S.basisEA k : EuclideanSpace ℂ ιA) := by
      intro k
      ext i
      exact congrFun (S.notA_sq_on_suppA ((S.mem_garbageA_iff _).mp (S.basisEA k).2).1) i
    have hbasis_inner : ∀ k l : Fin S.dimEA,
        ⟪(S.basisEA k : EuclideanSpace ℂ ιA), (S.basisEA l : EuclideanSpace ℂ ιA)⟫_ℂ =
          if k = l then 1 else 0 := by
      intro k l
      change ⟪S.basisEA k, S.basisEA l⟫_ℂ = if k = l then 1 else 0
      by_cases h : k = l
      · subst h
        simp [inner_self_eq_norm_sq_to_K, S.basisEA.orthonormal.1 k]
      · simp [h, S.basisEA.orthonormal.2 h]
    ext ⟨a, k⟩
    fin_cases a
    · change ⟪(S.basisEA k : EuclideanSpace ℂ ιA),
        Matrix.toEuclideanLin (S.PA .zero false)
          (∑ j : Fin S.dimEA, f (0, j) • (S.basisEA j : EuclideanSpace ℂ ιA) +
           ∑ j : Fin S.dimEA, f (1, j) • Matrix.toEuclideanLin S.notA
             (S.basisEA j : EuclideanSpace ℂ ιA))⟫_ℂ = f (0, k)
      simp only [map_add, map_sum, map_smul, hPA0_basis, hPA0_not_basis, smul_zero,
        Finset.sum_const_zero, add_zero, inner_sum, inner_smul_right, hbasis_inner]
      simp
    · change ⟪(S.basisEA k : EuclideanSpace ℂ ιA),
        Matrix.toEuclideanLin S.notA (Matrix.toEuclideanLin (S.PA .zero true)
          (∑ j : Fin S.dimEA, f (0, j) • (S.basisEA j : EuclideanSpace ℂ ιA) +
           ∑ j : Fin S.dimEA, f (1, j) • Matrix.toEuclideanLin S.notA
             (S.basisEA j : EuclideanSpace ℂ ιA)))⟫_ℂ = f (1, k)
      simp only [map_add, map_sum, map_smul, hPA1_basis, hPA1_not_basis, hnot_sq_basis, smul_zero,
        Finset.sum_const_zero, zero_add, inner_sum, inner_smul_right, hbasis_inner]
      simp
  norm_map' v := by
    let g0 : S.garbageA := ⟨Matrix.toEuclideanLin (S.PA .zero false) v.1,
      S.PA_zero_false_mem_garbageA v.2⟩
    let g1 : S.garbageA := ⟨Matrix.toEuclideanLin S.notA
      (Matrix.toEuclideanLin (S.PA .zero true) v.1), S.notA_PA_zero_true_mem_garbageA v.2⟩
    have hsq : ‖(WithLp.toLp 2 fun p : Fin 2 × Fin S.dimEA =>
        match p.1 with
        | ⟨0, _⟩ => ⟪(S.basisEA p.2 : EuclideanSpace ℂ ιA),
            Matrix.toEuclideanLin (S.PA .zero false) v.1⟫_ℂ
        | ⟨1, _⟩ => ⟪(S.basisEA p.2 : EuclideanSpace ℂ ιA),
            Matrix.toEuclideanLin S.notA (Matrix.toEuclideanLin (S.PA .zero true) v.1)⟫_ℂ)‖ ^ 2 =
        ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two]
      have hn0 : ∑ k : Fin S.dimEA,
          ‖⟪(S.basisEA k : EuclideanSpace ℂ ιA),
            Matrix.toEuclideanLin (S.PA .zero false) v.1⟫_ℂ‖ ^ 2 = ‖g0‖ ^ 2 := by
        have hp := S.basisEA.repr.norm_map g0
        have hp2 : ‖S.basisEA.repr g0‖ ^ 2 = ‖g0‖ ^ 2 := by rw [hp]
        rw [EuclideanSpace.norm_sq_eq] at hp2
        simpa [g0, OrthonormalBasis.repr_apply_apply] using hp2
      have hn1 : ∑ k : Fin S.dimEA,
          ‖⟪(S.basisEA k : EuclideanSpace ℂ ιA),
            Matrix.toEuclideanLin S.notA (Matrix.toEuclideanLin (S.PA .zero true) v.1)⟫_ℂ‖ ^ 2 =
          ‖g1‖ ^ 2 := by
        have hp := S.basisEA.repr.norm_map g1
        have hp2 : ‖S.basisEA.repr g1‖ ^ 2 = ‖g1‖ ^ 2 := by rw [hp]
        rw [EuclideanSpace.norm_sq_eq] at hp2
        simpa [g1, OrthonormalBasis.repr_apply_apply] using hp2
      have hg1_norm : ‖(g1 : EuclideanSpace ℂ ιA)‖ ^ 2 =
          ‖Matrix.toEuclideanLin (S.PA .zero true) v.1‖ ^ 2 := by
        have hinner : ⟪(g1 : EuclideanSpace ℂ ιA), (g1 : EuclideanSpace ℂ ιA)⟫_ℂ =
            ⟪Matrix.toEuclideanLin (S.PA .zero true) v.1,
              Matrix.toEuclideanLin (S.PA .zero true) v.1⟫_ℂ := by
          dsimp only [g1]
          rw [inner_toEuclideanLin_hermitian S.notA_herm]
          congr 1
          ext i
          exact congrFun (S.notA_sq_on_suppA (S.PA_maps_suppA .zero true v.2)) i
        have hre := congrArg Complex.re hinner
        simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, Complex.ofReal_re] using hre
      have hpyth : ‖Matrix.toEuclideanLin (S.PA .zero false) v.1‖ ^ 2 +
          ‖Matrix.toEuclideanLin (S.PA .zero true) v.1‖ ^ 2 = ‖v.1‖ ^ 2 := by
        have hsum : Matrix.toEuclideanLin (S.PA .zero false) v.1 +
            Matrix.toEuclideanLin (S.PA .zero true) v.1 = v.1 := by
          ext i
          change (S.PA .zero false *ᵥ v.1.ofLp) i + (S.PA .zero true *ᵥ v.1.ofLp) i = v.1.ofLp i
          rw [← Pi.add_apply, ← Matrix.add_mulVec, S.PA_sum, Matrix.one_mulVec]
        have horth : ⟪Matrix.toEuclideanLin (S.PA .zero false) v.1,
            Matrix.toEuclideanLin (S.PA .zero true) v.1⟫_ℂ = 0 := by
          rw [inner_toEuclideanLin_hermitian (S.PA_herm .zero false)]
          have h0 : Matrix.toEuclideanLin (S.PA .zero false)
              (Matrix.toEuclideanLin (S.PA .zero true) v.1) = 0 := by
            ext i
            simp [toEuclideanLin_eq_toLp, Matrix.mulVec_mulVec,
              S.PA_ortho .zero (by decide : false ≠ true)]
          rw [h0, inner_zero_right]
        have h := congrArg Complex.re (show ⟪v.1, v.1⟫_ℂ =
            ⟪Matrix.toEuclideanLin (S.PA .zero false) v.1,
              Matrix.toEuclideanLin (S.PA .zero false) v.1⟫_ℂ +
            ⟪Matrix.toEuclideanLin (S.PA .zero true) v.1,
              Matrix.toEuclideanLin (S.PA .zero true) v.1⟫_ℂ by
          conv_lhs => rw [← hsum]
          rw [inner_add_left, inner_add_right, inner_add_right, horth]
          have horth' : ⟪Matrix.toEuclideanLin (S.PA .zero true) v.1,
              Matrix.toEuclideanLin (S.PA .zero false) v.1⟫_ℂ = 0 := by
            rw [← inner_conj_symm, horth, map_zero]
          rw [horth']; simp)
        simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, Complex.ofReal_re] using h.symm
      change ∑ k : Fin S.dimEA,
            ‖⟪(S.basisEA k : EuclideanSpace ℂ ιA),
              Matrix.toEuclideanLin (S.PA .zero false) v.1⟫_ℂ‖ ^ 2 +
          ∑ k : Fin S.dimEA,
            ‖⟪(S.basisEA k : EuclideanSpace ℂ ιA),
              Matrix.toEuclideanLin S.notA (Matrix.toEuclideanLin (S.PA .zero true) v.1)⟫_ℂ‖ ^ 2 =
          ‖v‖ ^ 2
      rw [hn0, hn1]
      exact (by simpa [g0] using hg1_norm ▸ hpyth : ‖g0‖ ^ 2 + ‖g1‖ ^ 2 = ‖v‖ ^ 2)
    have hnn1 : 0 ≤ ‖(WithLp.toLp 2 fun p : Fin 2 × Fin S.dimEA =>
        match p.1 with
        | ⟨0, _⟩ => ⟪(S.basisEA p.2 : EuclideanSpace ℂ ιA),
            Matrix.toEuclideanLin (S.PA .zero false) v.1⟫_ℂ
        | ⟨1, _⟩ => ⟪(S.basisEA p.2 : EuclideanSpace ℂ ιA),
            Matrix.toEuclideanLin S.notA (Matrix.toEuclideanLin (S.PA .zero true) v.1)⟫_ℂ)‖ :=
      norm_nonneg _
    have hnn2 : 0 ≤ ‖v‖ := norm_nonneg v
    exact sq_eq_sq₀ hnn1 hnn2 |>.mp hsq

/-- Bob's local linear isometry equivalence `U_{B̂} : B̂ ≃ₗᵢ[ℂ] ℂ² ⊗ E_B`. -/
noncomputable def localIsoB (S : SelfTestSetting ιA ιB) :
    S.suppB ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2 × Fin S.dimEB) :=
  S.swap.localIsoA

/-- Matrix representation of `U_{Â} ∘ P_{Â}` (rows indexed by `Fin 2 × Fin dimEA`, columns by `ιA`). -/
noncomputable def isoMatA (S : SelfTestSetting ιA ιB) :
    Matrix (Fin 2 × Fin S.dimEA) ιA ℂ :=
  Matrix.of fun ak i =>
    star (((S.localIsoA.symm (EuclideanSpace.single ak (1 : ℂ))) : EuclideanSpace ℂ ιA).ofLp i)

/-- Matrix representation of `U_{B̂} ∘ P_{B̂}` (rows indexed by `Fin 2 × Fin dimEB`, columns by `ιB`). -/
noncomputable def isoMatB (S : SelfTestSetting ιA ιB) :
    Matrix (Fin 2 × Fin S.dimEB) ιB ℂ :=
  S.swap.isoMatA

/-- Normalized garbage pure state `Ψ_{E_A E_B} = √2 (P_{(0,0)}^{Â} ⊗ P_{(0,0)}^{B̂}) |Ψ⟩`
in the `(basisEA, basisEB)` basis of `E_A ⊗ E_B`. -/
noncomputable def garbageState (S : SelfTestSetting ιA ιB) :
    Matrix (Fin S.dimEA) (Fin S.dimEB) ℂ :=
  Matrix.of fun k l =>
    (Real.sqrt 2 : ℂ) * ∑ i : ιA, ∑ j : ιB,
      star ((S.basisEA k : EuclideanSpace ℂ ιA).ofLp i) * S.Ψ i j *
      star ((S.basisEB l : EuclideanSpace ℂ ιB).ofLp j)

private lemma localIsoA_symm_single (S : SelfTestSetting ιA ιB) (a : Fin 2) (k : Fin S.dimEA) :
    ((S.localIsoA.symm (EuclideanSpace.single (a, k) (1 : ℂ))) : EuclideanSpace ℂ ιA) =
      match a with
      | ⟨0, _⟩ => (S.basisEA k : EuclideanSpace ℂ ιA)
      | ⟨1, _⟩ => Matrix.toEuclideanLin S.notA (S.basisEA k : EuclideanSpace ℂ ιA) := by
  change ∑ j : Fin S.dimEA, (EuclideanSpace.single (a, k) (1 : ℂ)) (0, j) •
        (S.basisEA j : EuclideanSpace ℂ ιA) +
      ∑ j : Fin S.dimEA, (EuclideanSpace.single (a, k) (1 : ℂ)) (1, j) •
        Matrix.toEuclideanLin S.notA (S.basisEA j : EuclideanSpace ℂ ιA) = _
  fin_cases a
  · simp [EuclideanSpace.single]
  · simp [EuclideanSpace.single]

private lemma isoMatA_mulVec (S : SelfTestSetting ιA ιB) (v : S.suppA)
    (ak : Fin 2 × Fin S.dimEA) :
    (S.isoMatA *ᵥ v.1.ofLp) ak = (S.localIsoA v) ak := by
  rcases ak with ⟨a, k⟩
  have hraw : (S.isoMatA *ᵥ v.1.ofLp) (a, k) =
      ⟪(S.localIsoA.symm (EuclideanSpace.single (a, k) (1 : ℂ)) : EuclideanSpace ℂ ιA), v.1⟫_ℂ := by
    rw [PiLp.inner_apply]
    simp [isoMatA, Matrix.mulVec, dotProduct, RCLike.inner_apply, mul_comm]
  rw [hraw, S.localIsoA_symm_single a k]
  have hPA0 : Matrix.toEuclideanLin (S.PA .zero false) (S.basisEA k : EuclideanSpace ℂ ιA) =
      (S.basisEA k : EuclideanSpace ℂ ιA) := by
    ext i; exact congrFun ((S.mem_garbageA_iff _).mp (S.basisEA k).2).2 i
  fin_cases a
  · change ⟪(S.basisEA k : EuclideanSpace ℂ ιA), v.1⟫_ℂ =
      ⟪(S.basisEA k : EuclideanSpace ℂ ιA), Matrix.toEuclideanLin (S.PA .zero false) v.1⟫_ℂ
    conv_lhs => rw [← hPA0]
    exact inner_toEuclideanLin_hermitian (S.PA_herm .zero false) _ _
  · change ⟪Matrix.toEuclideanLin S.notA (S.basisEA k : EuclideanSpace ℂ ιA), v.1⟫_ℂ =
      ⟪(S.basisEA k : EuclideanSpace ℂ ιA),
        Matrix.toEuclideanLin S.notA (Matrix.toEuclideanLin (S.PA .zero true) v.1)⟫_ℂ
    have hv := ((S.mem_garbageA_iff _).mp (S.basisEA k).2).1
    have hPA1_not : Matrix.toEuclideanLin (S.PA .zero true)
        (Matrix.toEuclideanLin S.notA (S.basisEA k : EuclideanSpace ℂ ιA)) =
        Matrix.toEuclideanLin S.notA (S.basisEA k : EuclideanSpace ℂ ιA) := by
      have hsw := (S.notA_swaps_P0_P1_on_suppA hv).2
      have h0 := ((S.mem_garbageA_iff _).mp (S.basisEA k).2).2
      ext i
      have hi := congrFun hsw i
      simp only [toEuclideanLin_eq_toLp] at hi ⊢
      rw [hi, h0]
    conv_lhs => rw [← hPA1_not]
    rw [inner_toEuclideanLin_hermitian (S.PA_herm .zero true),
      inner_toEuclideanLin_hermitian S.notA_herm]

/-- **Theorem 1, Bullet 1** (Mayers–Yao §III, operator form on `Â`):
for every `a = (α, x) ∈ Θ`, `U_{Â} P_a^{Â} U_{Â}† = P_a^A ⊗ I_{E_A}`. -/
theorem theorem_1_alice_projectors (S : SelfTestSetting ιA ιB) (α : TestAngle) (a : Bool)
    (x : EuclideanSpace ℂ (Fin 2 × Fin S.dimEA)) :
    S.localIsoA (S.PA_hat α a (S.localIsoA.symm x)) =
      Matrix.toEuclideanLin (idealProj α a ⊗ₖ (1 : Matrix (Fin S.dimEA) (Fin S.dimEA) ℂ)) x := by
  have hx : x = ∑ p : Fin 2 × Fin S.dimEA, x p • EuclideanSpace.single p (1 : ℂ) := by
    ext q; simp [EuclideanSpace.single, Pi.single_apply]
  rw [hx, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun ⟨b, k⟩ _ => ?_
  simp only [map_smul]
  congr 1
  let v0 : EuclideanSpace ℂ ιA := (S.basisEA k : EuclideanSpace ℂ ιA)
  let v1 : EuclideanSpace ℂ ιA := Matrix.toEuclideanLin S.notA v0
  have hv0_supp : v0 ∈ S.suppA := ((S.mem_garbageA_iff _).mp (S.basisEA k).2).1
  have hv1_supp : v1 ∈ S.suppA := S.notA_maps_suppA hv0_supp
  have hZ_v0 : Matrix.toEuclideanLin (S.obsA .zero) v0 = v0 := by
    have h0 := ((S.mem_garbageA_iff _).mp (S.basisEA k).2).2
    have hsum := S.PA_sum .zero
    ext i
    have h1 := congrFun h0 i
    have h2 : (S.PA .zero false *ᵥ v0.ofLp) i + (S.PA .zero true *ᵥ v0.ofLp) i = v0.ofLp i := by
      rw [← Pi.add_apply, ← Matrix.add_mulVec, hsum, Matrix.one_mulVec]
    simp only [obsA, toEuclideanLin_eq_toLp, Matrix.sub_mulVec, Pi.sub_apply]
    linear_combination 2 * h1 - h2
  have hZ_v1 : Matrix.toEuclideanLin (S.obsA .zero) v1 = -v1 := by
    have hzv0 : S.obsA .zero *ᵥ v0.ofLp = v0.ofLp := congrArg WithLp.ofLp hZ_v0
    ext i
    have hanti := congrFun (S.notA_obsZ_anticomm_on_suppA hv0_supp) i
    rw [hzv0, Pi.neg_apply] at hanti
    change (S.obsA .zero *ᵥ (S.notA *ᵥ v0.ofLp)) i = -(S.notA *ᵥ v0.ofLp) i
    linear_combination hanti
  have hX_v0 : Matrix.toEuclideanLin S.notA v0 = v1 := rfl
  have hX_v1 : Matrix.toEuclideanLin S.notA v1 = v0 := by
    ext i; exact congrFun (S.notA_sq_on_suppA hv0_supp) i
  have hU_v0 : S.localIsoA ⟨v0, hv0_supp⟩ = EuclideanSpace.single ((0 : Fin 2), k) (1 : ℂ) := by
    have hsub : S.localIsoA.symm (EuclideanSpace.single ((0 : Fin 2), k) (1 : ℂ)) =
        ⟨v0, hv0_supp⟩ := Subtype.ext (S.localIsoA_symm_single 0 k)
    rw [← hsub, LinearIsometryEquiv.apply_symm_apply]
  have hU_v1 : S.localIsoA ⟨v1, hv1_supp⟩ = EuclideanSpace.single ((1 : Fin 2), k) (1 : ℂ) := by
    have hsub : S.localIsoA.symm (EuclideanSpace.single ((1 : Fin 2), k) (1 : ℂ)) =
        ⟨v1, hv1_supp⟩ := Subtype.ext (S.localIsoA_symm_single 1 k)
    rw [← hsub, LinearIsometryEquiv.apply_symm_apply]
  let w0 : S.suppA := S.localIsoA.symm (EuclideanSpace.single (b, k) (1 : ℂ))
  have hw0_iso : S.localIsoA w0 = EuclideanSpace.single (b, k) (1 : ℂ) :=
    S.localIsoA.apply_symm_apply _
  have hZ_mem : Matrix.toEuclideanLin (S.obsA .zero) w0.1 ∈ S.suppA := by
    have : Matrix.toEuclideanLin (S.obsA .zero) w0.1 =
        Matrix.toEuclideanLin (S.PA .zero false) w0.1 -
          Matrix.toEuclideanLin (S.PA .zero true) w0.1 := by
      ext i; simp [obsA, toEuclideanLin_eq_toLp]
    rw [this]; exact S.suppA.sub_mem (S.PA_maps_suppA .zero false w0.2)
      (S.PA_maps_suppA .zero true w0.2)
  have hZ_iso : S.localIsoA ⟨Matrix.toEuclideanLin (S.obsA .zero) w0.1, hZ_mem⟩ =
      if b = 0 then EuclideanSpace.single ((0 : Fin 2), k) (1 : ℂ)
      else -(EuclideanSpace.single ((1 : Fin 2), k) (1 : ℂ)) := by
    fin_cases b
    · have hsub : (⟨Matrix.toEuclideanLin (S.obsA .zero) w0.1, hZ_mem⟩ : S.suppA) =
          ⟨v0, hv0_supp⟩ := Subtype.ext (by
        change Matrix.toEuclideanLin (S.obsA .zero)
          (S.localIsoA.symm (EuclideanSpace.single ((0 : Fin 2), k) (1 : ℂ))).1 = v0
        rw [S.localIsoA_symm_single 0 k, hZ_v0])
      simpa using (congrArg S.localIsoA hsub).trans hU_v0
    · have hsub : (⟨Matrix.toEuclideanLin (S.obsA .zero) w0.1, hZ_mem⟩ : S.suppA) =
          -⟨v1, hv1_supp⟩ := Subtype.ext (by
        change Matrix.toEuclideanLin (S.obsA .zero)
          (S.localIsoA.symm (EuclideanSpace.single ((1 : Fin 2), k) (1 : ℂ))).1 = -v1
        rw [S.localIsoA_symm_single 1 k, hZ_v1])
      simpa using (congrArg S.localIsoA hsub).trans (by rw [map_neg, hU_v1])
  have hX_iso : S.localIsoA ⟨Matrix.toEuclideanLin S.notA w0.1, S.notA_maps_suppA w0.2⟩ =
      if b = 0 then EuclideanSpace.single ((1 : Fin 2), k) (1 : ℂ)
      else EuclideanSpace.single ((0 : Fin 2), k) (1 : ℂ) := by
    fin_cases b
    · have hsub : (⟨Matrix.toEuclideanLin S.notA w0.1, S.notA_maps_suppA w0.2⟩ : S.suppA) =
          ⟨v1, hv1_supp⟩ := Subtype.ext (by
        change Matrix.toEuclideanLin S.notA
          (S.localIsoA.symm (EuclideanSpace.single ((0 : Fin 2), k) (1 : ℂ))).1 = v1
        rw [S.localIsoA_symm_single 0 k, hX_v0])
      simpa using (congrArg S.localIsoA hsub).trans hU_v1
    · have hsub : (⟨Matrix.toEuclideanLin S.notA w0.1, S.notA_maps_suppA w0.2⟩ : S.suppA) =
          ⟨v0, hv0_supp⟩ := Subtype.ext (by
        change Matrix.toEuclideanLin S.notA
          (S.localIsoA.symm (EuclideanSpace.single ((1 : Fin 2), k) (1 : ℂ))).1 = v0
        rw [S.localIsoA_symm_single 1 k, hX_v1])
      simpa using (congrArg S.localIsoA hsub).trans hU_v0
  -- Unified scalar-combination identity for `c0 • 1 + cZ • Z + cX • X`
  have hlin_act : ∀ (c0 cZ cX : ℂ),
      (S.PA α a * S.Ψ = (c0 • 1 + cZ • S.obsA .zero + cX • S.notA) * S.Ψ) →
      (idealProj α a = c0 • 1 + cZ • pauliZMat + cX • pauliXMat) →
      S.localIsoA (S.PA_hat α a w0) =
        Matrix.toEuclideanLin (idealProj α a ⊗ₖ (1 : Matrix (Fin S.dimEA) (Fin S.dimEA) ℂ))
          (EuclideanSpace.single (b, k) (1 : ℂ)) := by
    intro c0 cZ cX hAct hId
    have hPA_sub : S.PA_hat α a w0 =
        c0 • w0 + cZ • ⟨Matrix.toEuclideanLin (S.obsA .zero) w0.1, hZ_mem⟩ +
          cX • ⟨Matrix.toEuclideanLin S.notA w0.1, S.notA_maps_suppA w0.2⟩ := by
      apply Subtype.ext
      have hOn := ((S.proposition_4_left _ _).1).mp hAct w0.1 w0.2
      ext i
      have hi := congrFun hOn i
      simpa [PA_hat, toEuclideanLin_eq_toLp, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec] using hi
    rw [hPA_sub, hId, map_add, map_add, map_smul, map_smul, map_smul, hw0_iso, hZ_iso, hX_iso]
    ext ⟨b', l⟩
    fin_cases b <;> fin_cases b' <;>
      · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_neg, Pi.add_apply,
          Pi.smul_apply, Pi.neg_apply, toEuclideanLin_eq_toLp, Matrix.mulVec, dotProduct,
          Matrix.kroneckerMap_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          pauliZMat, pauliXMat, EuclideanSpace.single,
          Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, smul_eq_mul]
        by_cases hlk : l = k
        · subst hlk; simp
        · simp [hlk]
  have h1 := S.PA_eq_pauli_combo_psi α a
  have h2 := idealProj_eq_pauli α a
  let r : ℂ := ((1 / 2 : ℝ) : ℂ)
  let s : ℂ := ((1 / 2 : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  cases α <;> cases a
  · exact hlin_act r s (-s) (by rw [h1]; congr 1; ext i j; simp [r, s]; ring)
      (by rw [h2]; ext i j; simp [r, s]; ring)
  · exact hlin_act r (-s) s (by rw [h1]; congr 1; ext i j; simp [r, s]; ring)
      (by rw [h2]; ext i j; simp [r, s]; ring)
  · exact hlin_act r r 0 (by rw [h1]; congr 1; ext i j; simp [r]; ring)
      (by rw [h2]; ext i j; simp [r]; ring)
  · exact hlin_act r (-r) 0 (by rw [h1]; congr 1; ext i j; simp [r]; ring)
      (by rw [h2]; ext i j; simp [r]; ring)
  · exact hlin_act r s s (by rw [h1]; congr 1; ext i j; simp [r, s]; ring)
      (by rw [h2]; ext i j; simp [r, s]; ring)
  · exact hlin_act r (-s) (-s) (by rw [h1]; congr 1; ext i j; simp [r, s]; ring)
      (by rw [h2]; ext i j; simp [r, s]; ring)

/-- **Theorem 1, Bullet 2** (Mayers–Yao §III, operator form on `B̂`):
for every `b = (β, y) ∈ Θ`, `U_{B̂} P_b^{B̂} U_{B̂}† = P_b^B ⊗ I_{E_B}`. -/
theorem theorem_1_bob_projectors (S : SelfTestSetting ιA ιB) (β : TestAngle) (b : Bool)
    (y : EuclideanSpace ℂ (Fin 2 × Fin S.dimEB)) :
    S.localIsoB (S.PB_hat β b (S.localIsoB.symm y)) =
      Matrix.toEuclideanLin (idealProj β b ⊗ₖ (1 : Matrix (Fin S.dimEB) (Fin S.dimEB) ℂ)) y :=
  S.swap.theorem_1_alice_projectors β b y

/-- Matrix-form Bullet 1: `U_{Â} P_a^{Ã} U_{Â}† = P_a^A ⊗ I_{E_A}` and `U_{Â} U_{Â}† = I`. -/
theorem theorem_1_alice_matrix (S : SelfTestSetting ιA ιB) (α : TestAngle) (a : Bool) :
    S.isoMatA * S.isoMatAᴴ = 1 ∧
      S.isoMatA * S.PA α a * S.isoMatAᴴ =
        idealProj α a ⊗ₖ (1 : Matrix (Fin S.dimEA) (Fin S.dimEA) ℂ) := by
  have hcol : ∀ (M : Matrix ιA ιA ℂ) (ak ak' : Fin 2 × Fin S.dimEA),
      (S.isoMatA * M * S.isoMatAᴴ) ak ak' =
        (S.isoMatA *ᵥ (M *ᵥ (S.localIsoA.symm (EuclideanSpace.single ak' (1 : ℂ))).1.ofLp)) ak := by
    intro M ak ak'
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      isoMatA, Matrix.of_apply, star_star, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  constructor
  · ext ak ak'
    have h := hcol 1 ak ak'
    rw [Matrix.mul_one, Matrix.one_mulVec] at h
    rw [h, S.isoMatA_mulVec, LinearIsometryEquiv.apply_symm_apply]
    simp [EuclideanSpace.single, Matrix.one_apply]
  · ext ak ak'
    rw [hcol]
    let v : S.suppA := S.PA_hat α a (S.localIsoA.symm (EuclideanSpace.single ak' (1 : ℂ)))
    change (S.isoMatA *ᵥ v.1.ofLp) ak = _
    rw [S.isoMatA_mulVec v ak]
    have h1 := congrFun (congrArg WithLp.ofLp
      (S.theorem_1_alice_projectors α a (EuclideanSpace.single ak' (1 : ℂ)))) ak
    simpa [v, toEuclideanLin_eq_toLp, Matrix.mulVec, dotProduct,
      EuclideanSpace.single, Pi.single_apply] using h1

/-- Matrix-form Bullet 2: `U_{B̂} P_b^{B̃} U_{B̂}† = P_b^B ⊗ I_{E_B}` and `U_{B̂} U_{B̂}† = I`. -/
theorem theorem_1_bob_matrix (S : SelfTestSetting ιA ιB) (β : TestAngle) (b : Bool) :
    S.isoMatB * S.isoMatBᴴ = 1 ∧
      S.isoMatB * S.PB β b * S.isoMatBᴴ =
        idealProj β b ⊗ₖ (1 : Matrix (Fin S.dimEB) (Fin S.dimEB) ℂ) :=
  S.swap.theorem_1_alice_matrix β b

/-- **Theorem 1, Bullet 3** (Mayers–Yao §III):
`(U_{Â} ⊗ U_{B̂}) |Ψ_{ÃB̃}⟩ = |Φ⁺_{AB}⟩ ⊗ |Ψ_{E_A E_B}⟩` and `‖Ψ_{E_A E_B}‖_F² = 1`. -/
theorem theorem_1_state (S : SelfTestSetting ιA ιB) :
    S.isoMatA * S.Ψ * S.isoMatBᵀ = idealBell ⊗ₖ S.garbageState ∧
      frobNormSq S.garbageState = 1 := by
  have hmat_entry : ∀ (a : Fin 2) (k : Fin S.dimEA) (b : Fin 2) (l : Fin S.dimEB),
      (S.isoMatA * S.Ψ * S.isoMatBᵀ) (a, k) (b, l) =
        ∑ i : ιA, ∑ j : ιB,
          star ((S.localIsoA.symm (EuclideanSpace.single (a, k) (1 : ℂ))).1.ofLp i) *
          S.Ψ i j *
          star ((S.localIsoB.symm (EuclideanSpace.single (b, l) (1 : ℂ))).1.ofLp j) := by
    intro a k b l
    have hB : ∀ j, S.isoMatBᵀ j (b, l) =
        star ((S.localIsoB.symm (EuclideanSpace.single (b, l) (1 : ℂ))).1.ofLp j) := fun _ => rfl
    simp only [Matrix.mul_apply, hB, isoMatA, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have htransfer : ∀ (M : Matrix ιA ιA ℂ) (N : Matrix ιB ιB ℂ),
      M.IsHermitian → N.IsHermitian →
      ∀ (u : EuclideanSpace ℂ ιA) (w : EuclideanSpace ℂ ιB),
      ∑ i : ιA, ∑ j : ιB,
        star ((Matrix.toEuclideanLin M u).ofLp i) * S.Ψ i j *
        star ((Matrix.toEuclideanLin N w).ofLp j) =
      ∑ i : ιA, ∑ j : ιB,
        star (u.ofLp i) * (M * S.Ψ * Nᵀ) i j * star (w.ofLp j) := by
    intro M N hM hN u w
    have hstep1 : ∀ (y : ιB → ℂ),
        ∑ i : ιA, ∑ j : ιB, star ((M *ᵥ u.ofLp) i) * S.Ψ i j * y j =
        ∑ i' : ιA, ∑ j : ιB, star (u.ofLp i') * (M * S.Ψ) i' j * y j := by
      intro y
      calc
        ∑ i : ιA, ∑ j : ιB, star ((M *ᵥ u.ofLp) i) * S.Ψ i j * y j
            = ∑ i : ιA, ∑ i' : ιA, ∑ j : ιB,
                star (u.ofLp i') * (M i' i * S.Ψ i j) * y j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j _ => ?_
              have hMi : star (M i i') = M i' i := congrFun (congrFun hM.eq i') i
              rw [hMi]; ring
        _ = ∑ i' : ιA, ∑ j : ιB, star (u.ofLp i') * (M * S.Ψ) i' j * y j := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i' _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    have hstep2 : ∀ (i' : ιA),
        ∑ j : ιB, star (u.ofLp i') * (M * S.Ψ) i' j * star ((N *ᵥ w.ofLp) j) =
        ∑ j' : ιB, star (u.ofLp i') * (M * S.Ψ * Nᵀ) i' j' * star (w.ofLp j') := by
      intro i'
      calc
        ∑ j : ιB, star (u.ofLp i') * (M * S.Ψ) i' j * star ((N *ᵥ w.ofLp) j)
            = ∑ j : ιB, ∑ j' : ιB,
                star (u.ofLp i') * ((M * S.Ψ) i' j * N j' j) * star (w.ofLp j') := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.mul_sum]
              refine Finset.sum_congr rfl fun j' _ => ?_
              have hNj : star (N j j') = N j' j := congrFun (congrFun hN.eq j') j
              rw [hNj]; ring
        _ = ∑ j' : ιB, star (u.ofLp i') * (M * S.Ψ * Nᵀ) i' j' * star (w.ofLp j') := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j' _ => ?_
              simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    calc
      ∑ i : ιA, ∑ j : ιB,
          star ((Matrix.toEuclideanLin M u).ofLp i) * S.Ψ i j *
          star ((Matrix.toEuclideanLin N w).ofLp j)
          = ∑ i' : ιA, ∑ j : ιB,
              star (u.ofLp i') * (M * S.Ψ) i' j * star ((N *ᵥ w.ofLp) j) :=
            hstep1 (fun j => star ((N *ᵥ w.ofLp) j))
      _ = ∑ i' : ιA, ∑ j' : ιB,
            star (u.ofLp i') * (M * S.Ψ * Nᵀ) i' j' * star (w.ofLp j') :=
            Finset.sum_congr rfl fun i' _ => hstep2 i'
  have hstate : S.isoMatA * S.Ψ * S.isoMatBᵀ = idealBell ⊗ₖ S.garbageState := by
    ext ⟨a, k⟩ ⟨b, l⟩
    rw [hmat_entry, S.localIsoA_symm_single a k]
    have hBsymm := S.swap.localIsoA_symm_single b l
    change ∑ i : ιA, ∑ j : ιB,
        star ((match a with
          | ⟨0, _⟩ => (S.basisEA k : EuclideanSpace ℂ ιA)
          | ⟨1, _⟩ => Matrix.toEuclideanLin S.notA (S.basisEA k : EuclideanSpace ℂ ιA)).ofLp i) *
        S.Ψ i j *
        star ((S.swap.localIsoA.symm (EuclideanSpace.single (b, l) (1 : ℂ))).1.ofLp j) = _
    rw [hBsymm]
    have hinv2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (Real.sqrt 2 : ℂ) = 1 := by
      rw [mul_comm]; exact_mod_cast sqrt_two_mul_inv
    fin_cases a <;> fin_cases b
    · simp only [idealBell, garbageState, Matrix.kroneckerMap_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.of_apply, Fin.zero_eta, ↓reduceIte, smul_eq_mul, mul_one,
        ← mul_assoc, hinv2, one_mul]
      rfl
    · have h0A : (S.basisEA k : EuclideanSpace ℂ ιA) =
          Matrix.toEuclideanLin (S.PA .zero false) (S.basisEA k : EuclideanSpace ℂ ιA) := by
        ext i; exact (congrFun ((S.mem_garbageA_iff _).mp (S.basisEA k).2).2 i).symm
      have h1B : Matrix.toEuclideanLin S.notB (S.basisEB l : EuclideanSpace ℂ ιB) =
          Matrix.toEuclideanLin (S.PB .zero true)
            (Matrix.toEuclideanLin S.notB (S.basisEB l : EuclideanSpace ℂ ιB)) := by
        have hw := ((S.swap.mem_garbageA_iff _).mp (S.basisEB l).2).1
        have hsw := (S.swap.notA_swaps_P0_P1_on_suppA hw).2
        ext j
        have hj : (S.PB .zero true *ᵥ (S.notB *ᵥ (S.basisEB l : EuclideanSpace ℂ ιB).ofLp)) j =
            (S.notB *ᵥ (S.PB .zero false *ᵥ (S.basisEB l : EuclideanSpace ℂ ιB).ofLp)) j :=
          congrFun hsw j
        have h0 : S.PB .zero false *ᵥ (S.basisEB l : EuclideanSpace ℂ ιB).ofLp =
            (S.basisEB l : EuclideanSpace ℂ ιB).ofLp :=
          ((S.swap.mem_garbageA_iff _).mp (S.basisEB l).2).2
        change (S.notB *ᵥ (S.basisEB l : EuclideanSpace ℂ ιB).ofLp) j =
          (S.PB .zero true *ᵥ (S.notB *ᵥ (S.basisEB l : EuclideanSpace ℂ ιB).ofLp)) j
        rw [hj, h0]
      change ∑ i : ιA, ∑ j : ιB,
          star ((S.basisEA k : EuclideanSpace ℂ ιA).ofLp i) * S.Ψ i j *
          star ((Matrix.toEuclideanLin S.notB (S.basisEB l : EuclideanSpace ℂ ιB)).ofLp j) = _
      conv_lhs =>
        arg 2; ext i; arg 2; ext j
        rw [h0A, h1B]
      rw [htransfer (S.PA .zero false) (S.PB .zero true) (S.PA_herm _ _) (S.PB_herm _ _),
        S.same_angle_opposite_zero .zero (by decide)]
      simp [idealBell, Matrix.kroneckerMap_apply]
    · have h1A : Matrix.toEuclideanLin S.notA (S.basisEA k : EuclideanSpace ℂ ιA) =
          Matrix.toEuclideanLin (S.PA .zero true)
            (Matrix.toEuclideanLin S.notA (S.basisEA k : EuclideanSpace ℂ ιA)) := by
        have hv := ((S.mem_garbageA_iff _).mp (S.basisEA k).2).1
        have hsw := (S.notA_swaps_P0_P1_on_suppA hv).2
        ext i
        have hi := congrFun hsw i
        have h0 := ((S.mem_garbageA_iff _).mp (S.basisEA k).2).2
        simp only [toEuclideanLin_eq_toLp] at hi ⊢
        rw [hi, h0]
      have h0B : (S.basisEB l : EuclideanSpace ℂ ιB) =
          Matrix.toEuclideanLin (S.PB .zero false) (S.basisEB l : EuclideanSpace ℂ ιB) := by
        ext j; exact (congrFun ((S.swap.mem_garbageA_iff _).mp (S.basisEB l).2).2 j).symm
      change ∑ i : ιA, ∑ j : ιB,
          star ((Matrix.toEuclideanLin S.notA (S.basisEA k : EuclideanSpace ℂ ιA)).ofLp i) *
          S.Ψ i j * star ((S.basisEB l : EuclideanSpace ℂ ιB).ofLp j) = _
      conv_lhs =>
        arg 2; ext i; arg 2; ext j
        rw [h1A, h0B]
      rw [htransfer (S.PA .zero true) (S.PB .zero false) (S.PA_herm _ _) (S.PB_herm _ _),
        S.same_angle_opposite_zero .zero (by decide)]
      simp [idealBell, Matrix.kroneckerMap_apply]
    · change ∑ i : ιA, ∑ j : ιB,
          star ((Matrix.toEuclideanLin S.notA (S.basisEA k : EuclideanSpace ℂ ιA)).ofLp i) *
          S.Ψ i j *
          star ((Matrix.toEuclideanLin S.notB (S.basisEB l : EuclideanSpace ℂ ιB)).ofLp j) = _
      rw [htransfer S.notA S.notB S.notA_herm S.notB_herm]
      have hXX : S.notA * S.Ψ * S.notBᵀ = S.Ψ := by
        rw [Matrix.mul_assoc, ← S.notA_eq_notB_on_psi, ← Matrix.mul_assoc, S.notA_sq_psi]
      rw [hXX]
      simp only [idealBell, garbageState, Matrix.kroneckerMap_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.of_apply, Fin.mk_one, ↓reduceIte, smul_eq_mul, mul_one,
        ← mul_assoc, hinv2, one_mul]
  refine ⟨hstate, ?_⟩
  -- Norm preservation: `‖(U_A ⊗ U_B) Ψ‖_F² = ‖Ψ‖_F² = 1`
  have hnorm_iso : frobNormSq (S.isoMatA * S.Ψ * S.isoMatBᵀ) = frobNormSq S.Ψ := by
    have hPA_proj : S.isoMatAᴴ * S.isoMatA * S.Ψ = S.Ψ := by
      conv_rhs => rw [← Matrix.one_mul S.Ψ]
      rw [(S.proposition_4_left (S.isoMatAᴴ * S.isoMatA) 1).1]
      intro v hv
      have hrecon : ∑ ak : Fin 2 × Fin S.dimEA,
          (S.localIsoA ⟨v, hv⟩) ak •
            (S.localIsoA.symm (EuclideanSpace.single ak (1 : ℂ)) : EuclideanSpace ℂ ιA) = v := by
        have hx : S.localIsoA ⟨v, hv⟩ =
            ∑ ak : Fin 2 × Fin S.dimEA, (S.localIsoA ⟨v, hv⟩) ak • EuclideanSpace.single ak (1 : ℂ) := by
          ext q; simp [EuclideanSpace.single, Pi.single_apply]
        have h := congrArg (fun x => (S.localIsoA.symm x : EuclideanSpace ℂ ιA)) hx
        simpa [map_sum, map_smul, Submodule.coe_sum] using h.symm
      ext i
      have hi := congrFun (congrArg WithLp.ofLp hrecon) i
      rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, isoMatA, Matrix.of_apply,
        star_star, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul] at hi ⊢
      calc
        ∑ ak, ((S.localIsoA.symm (EuclideanSpace.single ak 1)).1.ofLp i) * (S.isoMatA *ᵥ v.ofLp) ak
            = ∑ ak, (S.localIsoA ⟨v, hv⟩) ak *
                (S.localIsoA.symm (EuclideanSpace.single ak 1)).1.ofLp i := by
              refine Finset.sum_congr rfl fun ak _ => by rw [S.isoMatA_mulVec ⟨v, hv⟩ ak, mul_comm]
        _ = v.ofLp i := hi
    have hPB_proj : S.Ψ * S.isoMatBᵀ * S.isoMatBᵀᴴ = S.Ψ := by
      have hB : S.isoMatBᴴ * S.isoMatB * S.Ψᵀ = S.Ψᵀ := by
        change S.swap.isoMatAᴴ * S.swap.isoMatA * S.swap.Ψ = S.swap.Ψ
        conv_rhs => rw [← Matrix.one_mul S.swap.Ψ]
        rw [(S.swap.proposition_4_left (S.swap.isoMatAᴴ * S.swap.isoMatA) 1).1]
        intro w hw
        have hrecon : ∑ bl : Fin 2 × Fin S.swap.dimEA,
            (S.swap.localIsoA ⟨w, hw⟩) bl •
              (S.swap.localIsoA.symm (EuclideanSpace.single bl (1 : ℂ)) : EuclideanSpace ℂ ιB) = w := by
          have hx : S.swap.localIsoA ⟨w, hw⟩ =
              ∑ bl : Fin 2 × Fin S.swap.dimEA,
                (S.swap.localIsoA ⟨w, hw⟩) bl • EuclideanSpace.single bl (1 : ℂ) := by
            ext q; simp [EuclideanSpace.single, Pi.single_apply]
          have h2 := congrArg (fun x => (S.swap.localIsoA.symm x : EuclideanSpace ℂ ιB)) hx
          simpa [map_sum, map_smul, Submodule.coe_sum] using h2.symm
        ext j
        have hj := congrFun (congrArg WithLp.ofLp hrecon) j
        rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, isoMatA,
          Matrix.of_apply, star_star, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
          Pi.smul_apply, smul_eq_mul] at hj ⊢
        calc
          ∑ bl, ((S.swap.localIsoA.symm (EuclideanSpace.single bl 1)).1.ofLp j) *
              (S.swap.isoMatA *ᵥ w.ofLp) bl
              = ∑ bl, (S.swap.localIsoA ⟨w, hw⟩) bl *
                  (S.swap.localIsoA.symm (EuclideanSpace.single bl 1)).1.ofLp j := by
                refine Finset.sum_congr rfl fun bl _ => by
                  rw [S.swap.isoMatA_mulVec ⟨w, hw⟩ bl, mul_comm]
          _ = w.ofLp j := hj
      have hBT := congrArg Matrix.transpose hB
      have hconj : (S.isoMatBᴴ)ᵀ = S.isoMatBᵀᴴ := by
        ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
      simpa [Matrix.transpose_mul, Matrix.mul_assoc, hconj] using hBT
    unfold frobNormSq
    rw [frobInner_mul_right, frobInner_mul_left]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S.isoMatAᴴ S.isoMatA, ← Matrix.mul_assoc (S.isoMatAᴴ * S.isoMatA) S.Ψ,
      hPA_proj, ← Matrix.mul_assoc S.Ψ, hPB_proj]
  rw [hstate] at hnorm_iso
  have hkron_norm : frobNormSq (idealBell ⊗ₖ S.garbageState) = frobNormSq S.garbageState := by
    rw [frobNormSq_eq_sum, frobNormSq_eq_sum, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply,
      idealBell, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, map_zero, Finset.sum_const_zero,
      add_zero, zero_add, map_mul, Complex.normSq_ofReal, Complex.normSq_one]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hk2 := inv_sqrt_two_mul_self
    rw [hk2]
    ring
  rw [hkron_norm, S.psi_normSq] at hnorm_iso
  exact hnorm_iso

/-- **Theorem 1** (Mayers–Yao 2003, `arXiv:quant-ph/0307205v3`, §III):
every unknown bipartite apparatus matching the nine three-angle ideal probability
distributions admits garbage spaces `E_A, E_B`, a normalized pure state `Ψ_{E_A E_B}`,
and local linear isometries `U_{Â} : Â ≃ₗᵢ[ℂ] ℂ² ⊗ E_A` and `U_{B̂} : B̂ ≃ₗᵢ[ℂ] ℂ² ⊗ E_B`
mapping the restricted test projectors to `P_a^A ⊗ I_{E_A}`, `P_b^B ⊗ I_{E_B}` and the
source state to `Φ⁺_{AB} ⊗ Ψ_{E_A E_B}`. -/
theorem theorem_1_self_testing (S : SelfTestSetting ιA ιB) :
    ∃ (dA dB : ℕ)
      (UA : S.suppA ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2 × Fin dA))
      (UB : S.suppB ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2 × Fin dB))
      (UA_mat : Matrix (Fin 2 × Fin dA) ιA ℂ)
      (UB_mat : Matrix (Fin 2 × Fin dB) ιB ℂ)
      (ΨE : Matrix (Fin dA) (Fin dB) ℂ),
      (∀ α a x, UA (S.PA_hat α a (UA.symm x)) =
        Matrix.toEuclideanLin (idealProj α a ⊗ₖ (1 : Matrix (Fin dA) (Fin dA) ℂ)) x) ∧
      (∀ β b y, UB (S.PB_hat β b (UB.symm y)) =
        Matrix.toEuclideanLin (idealProj β b ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ)) y) ∧
      (∀ α a, UA_mat * S.PA α a * UA_matᴴ =
        idealProj α a ⊗ₖ (1 : Matrix (Fin dA) (Fin dA) ℂ)) ∧
      (∀ β b, UB_mat * S.PB β b * UB_matᴴ =
        idealProj β b ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ)) ∧
      UA_mat * S.Ψ * UB_matᵀ = idealBell ⊗ₖ ΨE ∧
      frobNormSq ΨE = 1 :=
  ⟨S.dimEA, S.dimEB, S.localIsoA, S.localIsoB, S.isoMatA, S.isoMatB, S.garbageState,
    S.theorem_1_alice_projectors, S.theorem_1_bob_projectors,
    fun α a => (S.theorem_1_alice_matrix α a).2,
    fun β b => (S.theorem_1_bob_matrix β b).2,
    S.theorem_1_state.1, S.theorem_1_state.2⟩

/-! ### Section 5: Definition 2 (Inner-Product Isomorphism on `S`) & Proposition 3 (§V.A) -/

/-- Canonical four orthonormal basis matrices `E_{ij}` spanning `S = span { P_a^{Ã} P_b^{B̃} Ψ }`. -/
noncomputable def spanBasis (S : SelfTestSetting ιA ιB) (i j : Fin 2) : Matrix ιA ιB ℂ :=
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => (Real.sqrt 2 : ℂ) • (S.PA .zero false * S.Ψ)
  | ⟨1, _⟩, ⟨1, _⟩ => (Real.sqrt 2 : ℂ) • (S.PA .zero true * S.Ψ)
  | ⟨0, _⟩, ⟨1, _⟩ => (Real.sqrt 2 : ℂ) • (S.PA .zero false * S.notA * S.Ψ)
  | ⟨1, _⟩, ⟨0, _⟩ => (Real.sqrt 2 : ℂ) • (S.PA .zero true * S.notA * S.Ψ)

/-- The canonical basis matrices `E_{ij}` are pairwise Frobenius-orthonormal. -/
theorem spanBasis_orthonormal (S : SelfTestSetting ιA ιB) (i j i' j' : Fin 2) :
    frobInner (S.spanBasis i j) (S.spanBasis i' j') =
      if (i, j) = (i', j') then 1 else 0 := by
  have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h01 : S.PA .zero false * S.notA * S.Ψ = S.notA * S.PA .zero true * S.Ψ := by
    rw [(S.proposition_4_left _ _).1]
    intro v hv
    simpa [Matrix.mulVec_mulVec] using (S.notA_swaps_P0_P1_on_suppA hv).1
  have h10 : S.PA .zero true * S.notA * S.Ψ = S.notA * S.PA .zero false * S.Ψ := by
    rw [(S.proposition_4_left _ _).1]
    intro v hv
    simpa [Matrix.mulVec_mulVec] using (S.notA_swaps_P0_P1_on_suppA hv).2
  have h00_norm : frobInner (S.PA .zero false * S.Ψ) (S.PA .zero false * S.Ψ) = (1 / 2 : ℂ) := by
    have hre := S.PA_psi_normSq .zero false
    have him : (frobInner (S.PA .zero false * S.Ψ) (S.PA .zero false * S.Ψ)).im = 0 := by
      rw [frobInner_eq_sum]
      simp [Complex.im_sum, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
    apply Complex.ext
    · simpa [frobNormSq] using hre
    · simp [him]
  have h11_norm : frobInner (S.PA .zero true * S.Ψ) (S.PA .zero true * S.Ψ) = (1 / 2 : ℂ) := by
    have hre := S.PA_psi_normSq .zero true
    have him : (frobInner (S.PA .zero true * S.Ψ) (S.PA .zero true * S.Ψ)).im = 0 := by
      rw [frobInner_eq_sum]
      simp [Complex.im_sum, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
    apply Complex.ext
    · simpa [frobNormSq] using hre
    · simp [him]
  have hnot_PA_ortho : ∀ a : Bool,
      frobInner (S.PA .zero a * S.Ψ) (S.PA .zero a * S.notA * S.Ψ) = 0 := by
    intro a
    have hL : S.PA .zero a * S.Ψ = S.PA .zero a * S.Ψ * (S.PB .zero a)ᵀ :=
      (S.proposition_1 .zero a).1.symm
    have hR : S.PA .zero a * S.notA * S.Ψ = S.notA * S.Ψ * (S.PB .zero (!a))ᵀ := by
      have hsw : S.PA .zero a * S.notA * S.Ψ = S.notA * (S.PA .zero (!a) * S.Ψ) := by
        cases a
        · simpa [Matrix.mul_assoc] using h01
        · simpa [Matrix.mul_assoc] using h10
      rw [hsw, (S.proposition_1 .zero (!a)).2, Matrix.mul_assoc]
    rw [hL, hR, frobInner_mul_right, Matrix.mul_assoc, (S.PB_transpose_herm .zero a).eq,
      S.PB_transpose_ortho .zero (by cases a <;> decide), Matrix.mul_zero]
    simp [frobInner]
  have hnot_PA_ortho' : ∀ a : Bool,
      frobInner (S.PA .zero a * S.notA * S.Ψ) (S.PA .zero a * S.Ψ) = 0 := by
    intro a
    have := congrArg star (hnot_PA_ortho a)
    simpa [frobInner_conj_symm] using this
  have hnot_norm : ∀ a : Bool,
      frobInner (S.PA .zero a * S.notA * S.Ψ) (S.PA .zero a * S.notA * S.Ψ) = (1 / 2 : ℂ) := by
    intro a
    have hswap : S.PA .zero a * S.notA * S.Ψ = S.notA * (S.PA .zero (!a) * S.Ψ) := by
      cases a
      · simpa [Matrix.mul_assoc] using h01
      · simpa [Matrix.mul_assoc] using h10
    rw [hswap, frobInner_mul_left, ← Matrix.mul_assoc, S.notA_herm.eq]
    have hsq : S.notA * S.notA * (S.PA .zero (!a) * S.Ψ) = S.PA .zero (!a) * S.Ψ := by
      rw [← Matrix.mul_assoc, (S.proposition_4_left (S.notA * S.notA * S.PA .zero (!a))
        (S.PA .zero (!a))).1]
      intro v hv
      simpa [Matrix.mulVec_mulVec, Matrix.mul_assoc] using
        S.notA_sq_on_suppA (S.PA_maps_suppA .zero (!a) hv)
    rw [hsq]
    cases a
    · exact h11_norm
    · exact h00_norm
  have hnot_cross : ∀ a b : Bool, a ≠ b →
      frobInner (S.PA .zero a * S.notA * S.Ψ) (S.PA .zero b * S.notA * S.Ψ) = 0 := by
    intro a b hab
    rw [Matrix.mul_assoc (S.PA .zero a), Matrix.mul_assoc (S.PA .zero b),
      frobInner_mul_left, ← Matrix.mul_assoc, (S.PA_herm .zero a).eq,
      S.PA_ortho .zero hab, Matrix.zero_mul]
    simp [frobInner]
  have hmixed_cross : ∀ a b : Bool, a ≠ b →
      frobInner (S.PA .zero a * S.Ψ) (S.PA .zero b * S.notA * S.Ψ) = 0 ∧
      frobInner (S.PA .zero a * S.notA * S.Ψ) (S.PA .zero b * S.Ψ) = 0 := by
    intro a b hab
    constructor
    · rw [Matrix.mul_assoc (S.PA .zero b), frobInner_mul_left, ← Matrix.mul_assoc,
        (S.PA_herm .zero a).eq, S.PA_ortho .zero hab, Matrix.zero_mul]
      simp [frobInner]
    · rw [Matrix.mul_assoc (S.PA .zero a), frobInner_mul_left, ← Matrix.mul_assoc,
        (S.PA_herm .zero a).eq, S.PA_ortho .zero hab, Matrix.zero_mul]
      simp [frobInner]
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
    simp only [spanBasis, frobInner_smul_left, frobInner_smul_right, Complex.star_def,
      Complex.conj_ofReal, ← mul_assoc, hsq2, Fin.zero_eta, Fin.mk_one, Prod.mk.injEq,
      Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
  all_goals first
    | (rw [h00_norm]; norm_num)
    | (rw [h11_norm]; norm_num)
    | (rw [hnot_norm]; norm_num)
    | (rw [hnot_PA_ortho]; ring)
    | (rw [hnot_PA_ortho']; ring)
    | (rw [hnot_cross _ _ (by decide)]; ring)
    | (rw [(hmixed_cross _ _ (by decide)).1]; ring)
    | (rw [(hmixed_cross _ _ (by decide)).2]; ring)
    | (rw [frobInner_mul_left, ← Matrix.mul_assoc, (S.PA_herm .zero _).eq,
          S.PA_ortho .zero (by decide), Matrix.zero_mul];
       simp [frobInner])

/-- Linear map `idealToSpan : M_{2×2}(ℂ) → M_{ιA × ιB}(ℂ)` sending `|i⟩⟨j| ↦ E_{ij}`
(the inverse of Mayers–Yao's Definition 2 inner-product isomorphism `U`). -/
noncomputable def idealToSpan (S : SelfTestSetting ιA ιB) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix ιA ιB ℂ :=
  ∑ i : Fin 2, ∑ j : Fin 2, M i j • S.spanBasis i j

/-- `idealToSpan` preserves Frobenius inner products (`⟪idealToSpan M, idealToSpan N⟫_F = ⟪M, N⟫_F`). -/
theorem idealToSpan_frobInner (S : SelfTestSetting ιA ιB) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    frobInner (S.idealToSpan M) (S.idealToSpan N) = frobInner M N := by
  simp only [idealToSpan, Fin.sum_univ_two, frobInner_add_left, frobInner_add_right,
    frobInner_smul_left, frobInner_smul_right, S.spanBasis_orthonormal]
  rw [frobInner_eq_sum]
  simp only [Fin.sum_univ_two, Prod.mk.injEq, Fin.isValue, Fin.reduceEq, and_self, and_false,
    false_and, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
  ring

/-- `idealToSpan` maps the ideal Bell state `Φ⁺` to the actual state `Ψ` (Definition 2, A2). -/
theorem idealToSpan_idealBell (S : SelfTestSetting ιA ιB) :
    S.idealToSpan idealBell = S.Ψ := by
  simp only [idealToSpan, idealBell, spanBasis, Fin.sum_univ_two, Matrix.smul_apply,
    Matrix.one_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, smul_eq_mul, mul_one, mul_zero,
    smul_smul, zero_mul, zero_smul, add_zero, zero_add]
  have h1 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (Real.sqrt 2 : ℂ) = 1 := by
    rw [mul_comm]; exact_mod_cast sqrt_two_mul_inv
  rw [h1, one_smul, one_smul, ← Matrix.add_mul, S.PA_sum, Matrix.one_mul]

/-- `idealToSpan` intertwines every test projector pair `P_a^A ⊗ P_b^B` with `P_a^{Ã} ⊗ P_b^{B̃}`
(Definition 2, A1). -/
theorem idealToSpan_intertwines (S : SelfTestSetting ιA ιB) (α β : TestAngle) (a b : Bool)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    S.PA α a * S.idealToSpan M * (S.PB β b)ᵀ =
      S.idealToSpan (idealProj α a * M * (idealProj β b)ᵀ) := by
  have hZ_act : ∀ i j : Fin 2,
      S.obsA .zero * S.spanBasis i j = (if i = 0 then (1 : ℂ) else -1) • S.spanBasis i j := by
    intro i j
    have hZ0 : S.obsA .zero * S.PA .zero false = S.PA .zero false := by
      simp [obsA, Matrix.sub_mul, S.PA_idem, S.PA_ortho .zero (by decide : true ≠ false)]
    have hZ1 : S.obsA .zero * S.PA .zero true = -S.PA .zero true := by
      simp [obsA, Matrix.sub_mul, S.PA_idem, S.PA_ortho .zero (by decide : false ≠ true)]
    fin_cases i <;> fin_cases j <;>
      simp [spanBasis, Matrix.mul_smul, ← Matrix.mul_assoc, hZ0, hZ1]
  have hX_act : ∀ i j : Fin 2,
      S.notA * S.spanBasis i j = S.spanBasis (1 - i) j := by
    intro i j
    have h01 : S.notA * (S.PA .zero false * S.Ψ) = S.PA .zero true * S.notA * S.Ψ := by
      rw [← Matrix.mul_assoc, (S.proposition_4_left _ _).1]
      intro v hv
      simpa [Matrix.mulVec_mulVec] using (S.notA_swaps_P0_P1_on_suppA hv).2.symm
    have h10 : S.notA * (S.PA .zero true * S.Ψ) = S.PA .zero false * S.notA * S.Ψ := by
      rw [← Matrix.mul_assoc, (S.proposition_4_left _ _).1]
      intro v hv
      simpa [Matrix.mulVec_mulVec] using (S.notA_swaps_P0_P1_on_suppA hv).1.symm
    have h01' : S.notA * (S.PA .zero false * S.notA * S.Ψ) = S.PA .zero true * S.Ψ := by
      rw [← Matrix.mul_assoc, (S.proposition_4_left _ _).1]
      intro v hv
      have hv1 := S.notA_maps_suppA hv
      have h1 := (S.notA_swaps_P0_P1_on_suppA hv1).2
      have h2 := S.notA_sq_on_suppA hv
      simp only [toEuclideanLin_eq_toLp] at h1
      simp only [← Matrix.mulVec_mulVec]
      change S.notA *ᵥ (S.PA .zero false *ᵥ (S.notA *ᵥ v.ofLp)) = S.PA .zero true *ᵥ v.ofLp
      rw [← h1, h2]
    have h10' : S.notA * (S.PA .zero true * S.notA * S.Ψ) = S.PA .zero false * S.Ψ := by
      rw [← Matrix.mul_assoc, (S.proposition_4_left _ _).1]
      intro v hv
      have hv1 := S.notA_maps_suppA hv
      have h1 := (S.notA_swaps_P0_P1_on_suppA hv1).1
      have h2 := S.notA_sq_on_suppA hv
      simp only [toEuclideanLin_eq_toLp] at h1
      simp only [← Matrix.mulVec_mulVec]
      change S.notA *ᵥ (S.PA .zero true *ᵥ (S.notA *ᵥ v.ofLp)) = S.PA .zero false *ᵥ v.ofLp
      rw [← h1, h2]
    fin_cases i <;> fin_cases j <;>
      simp [spanBasis, Matrix.mul_smul, h01, h10, h01', h10']
  have hZB_act : ∀ i j : Fin 2,
      S.spanBasis i j * (S.obsB .zero)ᵀ = (if j = 0 then (1 : ℂ) else -1) • S.spanBasis i j := by
    intro i j
    have h0 : S.PA .zero false * S.Ψ * (S.obsB .zero)ᵀ = S.PA .zero false * S.Ψ := by
      rw [Matrix.mul_assoc, ← S.obsA_eq_obsB_on_psi .zero, ← Matrix.mul_assoc]
      have : S.PA .zero false * S.obsA .zero = S.PA .zero false := by
        simp [obsA, Matrix.mul_sub, S.PA_idem, S.PA_ortho .zero (by decide : false ≠ true)]
      rw [this]
    have h1 : S.PA .zero true * S.Ψ * (S.obsB .zero)ᵀ = -(S.PA .zero true * S.Ψ) := by
      rw [Matrix.mul_assoc, ← S.obsA_eq_obsB_on_psi .zero, ← Matrix.mul_assoc]
      have : S.PA .zero true * S.obsA .zero = -S.PA .zero true := by
        simp [obsA, Matrix.mul_sub, S.PA_idem, S.PA_ortho .zero (by decide : true ≠ false)]
      rw [this, Matrix.neg_mul]
    have h0' : S.PA .zero false * S.notA * S.Ψ * (S.obsB .zero)ᵀ =
        -(S.PA .zero false * S.notA * S.Ψ) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← S.obsA_eq_obsB_on_psi .zero,
        ← Matrix.mul_assoc S.notA]
      have hanti : S.notA * S.obsA .zero * S.Ψ = -(S.obsA .zero * S.notA * S.Ψ) :=
        eq_neg_of_add_eq_zero_left (by simpa [Matrix.add_mul] using S.notA_obsZ_anticomm_psi)
      rw [hanti, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      have : S.PA .zero false * S.obsA .zero = S.PA .zero false := by
        simp [obsA, Matrix.mul_sub, S.PA_idem, S.PA_ortho .zero (by decide : false ≠ true)]
      rw [this]
    have h1' : S.PA .zero true * S.notA * S.Ψ * (S.obsB .zero)ᵀ =
        S.PA .zero true * S.notA * S.Ψ := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← S.obsA_eq_obsB_on_psi .zero,
        ← Matrix.mul_assoc S.notA]
      have hanti : S.notA * S.obsA .zero * S.Ψ = -(S.obsA .zero * S.notA * S.Ψ) :=
        eq_neg_of_add_eq_zero_left (by simpa [Matrix.add_mul] using S.notA_obsZ_anticomm_psi)
      rw [hanti, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      have : S.PA .zero true * S.obsA .zero = -S.PA .zero true := by
        simp [obsA, Matrix.mul_sub, S.PA_idem, S.PA_ortho .zero (by decide : true ≠ false)]
      rw [this, Matrix.neg_mul, Matrix.neg_mul, neg_neg]
    fin_cases i <;> fin_cases j <;>
      simp [spanBasis, Matrix.smul_mul, h0, h1, h0', h1']
  have hXB_act : ∀ i j : Fin 2,
      S.spanBasis i j * S.notBᵀ = S.spanBasis i (1 - j) := by
    intro i j
    have h00 : S.PA .zero false * S.Ψ * S.notBᵀ = S.PA .zero false * S.notA * S.Ψ := by
      rw [Matrix.mul_assoc, ← S.notA_eq_notB_on_psi, Matrix.mul_assoc]
    have h11 : S.PA .zero true * S.Ψ * S.notBᵀ = S.PA .zero true * S.notA * S.Ψ := by
      rw [Matrix.mul_assoc, ← S.notA_eq_notB_on_psi, Matrix.mul_assoc]
    have h01 : S.PA .zero false * S.notA * S.Ψ * S.notBᵀ = S.PA .zero false * S.Ψ := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← S.notA_eq_notB_on_psi,
        ← Matrix.mul_assoc S.notA, S.notA_sq_psi]
    have h10 : S.PA .zero true * S.notA * S.Ψ * S.notBᵀ = S.PA .zero true * S.Ψ := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← S.notA_eq_notB_on_psi,
        ← Matrix.mul_assoc S.notA, S.notA_sq_psi]
    fin_cases i <;> fin_cases j <;>
      simp [spanBasis, Matrix.smul_mul, h00, h11, h01, h10]
  have hPA_on_basis : ∀ i j : Fin 2,
      S.PA α a * S.spanBasis i j =
        ∑ i' : Fin 2, idealProj α a i' i • S.spanBasis i' j := by
    intro i j
    have hcombo_mat : ∀ (Q : Matrix ιA ιA ℂ),
        Q * S.Ψ = (match α, a with
          | .zero, false => ((1 / 2 : ℝ) : ℂ) • (1 + S.obsA .zero)
          | .zero, true => ((1 / 2 : ℝ) : ℂ) • (1 - S.obsA .zero)
          | .posPi8, false =>
              ((1 / 2 : ℝ) : ℂ) • (1 + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (S.obsA .zero + S.notA))
          | .posPi8, true =>
              ((1 / 2 : ℝ) : ℂ) • (1 - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (S.obsA .zero + S.notA))
          | .negPi8, false =>
              ((1 / 2 : ℝ) : ℂ) • (1 + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (S.obsA .zero - S.notA))
          | .negPi8, true =>
              ((1 / 2 : ℝ) : ℂ) • (1 - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (S.obsA .zero - S.notA))) * S.Ψ →
        Q * S.spanBasis i j =
          (match α, a with
          | .zero, false => ((1 / 2 : ℝ) : ℂ) • (1 + S.obsA .zero)
          | .zero, true => ((1 / 2 : ℝ) : ℂ) • (1 - S.obsA .zero)
          | .posPi8, false =>
              ((1 / 2 : ℝ) : ℂ) • (1 + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (S.obsA .zero + S.notA))
          | .posPi8, true =>
              ((1 / 2 : ℝ) : ℂ) • (1 - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (S.obsA .zero + S.notA))
          | .negPi8, false =>
              ((1 / 2 : ℝ) : ℂ) • (1 + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (S.obsA .zero - S.notA))
          | .negPi8, true =>
              ((1 / 2 : ℝ) : ℂ) • (1 - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (S.obsA .zero - S.notA))) *
          S.spanBasis i j := by
      intro Q hQ
      have hOn := ((S.proposition_4_left Q _).1).mp hQ
      have hcol_supp : ∀ c : ιB,
          WithLp.toLp 2 (fun r => S.spanBasis i j r c) ∈ S.suppA := by
        intro c
        have hbase : WithLp.toLp 2 (fun r => S.Ψ r c) ∈ S.suppA := by
          rw [S.suppA_eq_range]
          refine ⟨EuclideanSpace.single c (1 : ℂ), ?_⟩
          ext r; simp [toEuclideanLin_eq_toLp, EuclideanSpace.single]
        fin_cases i <;> fin_cases j
        · change WithLp.toLp 2 (fun r => S.spanBasis 0 0 r c) ∈ S.suppA
          have heq : WithLp.toLp 2 (fun r => S.spanBasis 0 0 r c) =
              (Real.sqrt 2 : ℂ) • Matrix.toEuclideanLin (S.PA .zero false)
                (WithLp.toLp 2 (fun r => S.Ψ r c)) := by
            ext r; simp [spanBasis, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.mul_apply]
          rw [heq]; exact S.suppA.smul_mem _ (S.PA_maps_suppA .zero false hbase)
        · change WithLp.toLp 2 (fun r => S.spanBasis 0 1 r c) ∈ S.suppA
          have heq : WithLp.toLp 2 (fun r => S.spanBasis 0 1 r c) =
              (Real.sqrt 2 : ℂ) • Matrix.toEuclideanLin (S.PA .zero false)
                (Matrix.toEuclideanLin S.notA (WithLp.toLp 2 (fun r => S.Ψ r c))) := by
            ext r; simp [spanBasis, Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct,
              Matrix.smul_apply, Matrix.mul_apply]
          rw [heq]; exact S.suppA.smul_mem _ (S.PA_maps_suppA .zero false (S.notA_maps_suppA hbase))
        · change WithLp.toLp 2 (fun r => S.spanBasis 1 0 r c) ∈ S.suppA
          have heq : WithLp.toLp 2 (fun r => S.spanBasis 1 0 r c) =
              (Real.sqrt 2 : ℂ) • Matrix.toEuclideanLin (S.PA .zero true)
                (Matrix.toEuclideanLin S.notA (WithLp.toLp 2 (fun r => S.Ψ r c))) := by
            ext r; simp [spanBasis, Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct,
              Matrix.smul_apply, Matrix.mul_apply]
          rw [heq]; exact S.suppA.smul_mem _ (S.PA_maps_suppA .zero true (S.notA_maps_suppA hbase))
        · change WithLp.toLp 2 (fun r => S.spanBasis 1 1 r c) ∈ S.suppA
          have heq : WithLp.toLp 2 (fun r => S.spanBasis 1 1 r c) =
              (Real.sqrt 2 : ℂ) • Matrix.toEuclideanLin (S.PA .zero true)
                (WithLp.toLp 2 (fun r => S.Ψ r c)) := by
            ext r; simp [spanBasis, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.mul_apply]
          rw [heq]; exact S.suppA.smul_mem _ (S.PA_maps_suppA .zero true hbase)
      ext r c
      exact congrFun (hOn _ (hcol_supp c)) r
    rw [hcombo_mat (S.PA α a) (S.PA_eq_pauli_combo_psi α a), idealProj_eq_pauli α a]
    have hsub0 : (1 : Fin 2) - 0 = 1 := by decide
    have hsub1 : (1 : Fin 2) - 1 = 0 := by decide
    cases α <;> cases a <;> fin_cases i <;>
      · simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, hZ_act, hX_act,
          hsub0, hsub1, Fin.sum_univ_two, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
          Matrix.one_apply, pauliZMat, pauliXMat, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, smul_eq_mul]
        ext r c
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
        ring
  have hPB_on_basis : ∀ i j : Fin 2,
      S.spanBasis i j * (S.PB β b)ᵀ =
        ∑ j' : Fin 2, idealProj β b j' j • S.spanBasis i j' := by
    intro i j
    have hcombo_B : S.Ψ * (S.PB β b)ᵀ = S.Ψ *
        (match β, b with
        | .zero, false => ((1 / 2 : ℝ) : ℂ) • (1 + S.obsB .zero)
        | .zero, true => ((1 / 2 : ℝ) : ℂ) • (1 - S.obsB .zero)
        | .posPi8, false =>
            ((1 / 2 : ℝ) : ℂ) • (1 + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (S.obsB .zero + S.notB))
        | .posPi8, true =>
            ((1 / 2 : ℝ) : ℂ) • (1 - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (S.obsB .zero + S.notB))
        | .negPi8, false =>
            ((1 / 2 : ℝ) : ℂ) • (1 + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (S.obsB .zero - S.notB))
        | .negPi8, true =>
            ((1 / 2 : ℝ) : ℂ) • (1 - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (S.obsB .zero - S.notB)))ᵀ := by
      have h := congrArg Matrix.transpose (S.swap.PA_eq_pauli_combo_psi β b)
      have hobs : S.swap.obsA .zero = S.obsB .zero := rfl
      have hnot : S.swap.notA = S.notB := rfl
      rw [hobs, hnot] at h
      cases β <;> cases b <;> simpa [SelfTestSetting.swap, Matrix.transpose_mul] using h
    have hrow_eq : S.spanBasis i j * (S.PB β b)ᵀ = S.spanBasis i j *
        (match β, b with
        | .zero, false => ((1 / 2 : ℝ) : ℂ) • (1 + S.obsB .zero)
        | .zero, true => ((1 / 2 : ℝ) : ℂ) • (1 - S.obsB .zero)
        | .posPi8, false =>
            ((1 / 2 : ℝ) : ℂ) • (1 + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (S.obsB .zero + S.notB))
        | .posPi8, true =>
            ((1 / 2 : ℝ) : ℂ) • (1 - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (S.obsB .zero + S.notB))
        | .negPi8, false =>
            ((1 / 2 : ℝ) : ℂ) • (1 + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (S.obsB .zero - S.notB))
        | .negPi8, true =>
            ((1 / 2 : ℝ) : ℂ) • (1 - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (S.obsB .zero - S.notB)))ᵀ := by
      fin_cases i <;> fin_cases j <;>
        simp only [spanBasis, Matrix.smul_mul, Matrix.mul_assoc, hcombo_B]
    rw [hrow_eq, idealProj_eq_pauli β b]
    have hsub0 : (1 : Fin 2) - 0 = 1 := by decide
    have hsub1 : (1 : Fin 2) - 1 = 0 := by decide
    cases β <;> cases b <;> fin_cases j <;>
      · simp only [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_sub,
          Matrix.transpose_one, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one,
          hZB_act, hXB_act, hsub0, hsub1, Fin.sum_univ_two, Matrix.smul_apply, Matrix.add_apply,
          Matrix.sub_apply, Matrix.one_apply, pauliZMat, pauliXMat, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta,
          Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, smul_eq_mul]
        ext r c
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
        ring
  calc
    S.PA α a * S.idealToSpan M * (S.PB β b)ᵀ
        = ∑ i : Fin 2, ∑ j : Fin 2, M i j • (S.PA α a * S.spanBasis i j * (S.PB β b)ᵀ) := by
            simp only [idealToSpan, Fin.sum_univ_two, Matrix.mul_add, Matrix.add_mul,
              Matrix.mul_smul, Matrix.smul_mul]
    _ = ∑ i : Fin 2, ∑ j : Fin 2,
          M i j • (∑ i' : Fin 2, idealProj α a i' i •
            (∑ j' : Fin 2, idealProj β b j' j • S.spanBasis i' j')) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hPA_on_basis]
            congr 1
            simp only [Fin.sum_univ_two, Matrix.add_mul, Matrix.smul_mul, hPB_on_basis]
    _ = S.idealToSpan (idealProj α a * M * (idealProj β b)ᵀ) := by
            ext r c
            simp only [idealToSpan, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
              Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
            ring

/-- **Proposition 3** (Mayers–Yao §V.A): any linear relation holding among the ideal
post-measurement states `(P_a^A ⊗ P_b^B) Φ⁺` holds with the exact same scalar coefficients
for the actual states `(P_a^{Ã} ⊗ P_b^{B̃}) Ψ`. -/
theorem proposition_3 (S : SelfTestSetting ιA ιB) (α β α' β' : TestAngle) (x y : Bool)
    (T : Bool → Bool → ℂ)
    (hIdeal : idealProj α x * idealBell * (idealProj β y)ᵀ =
      ∑ x' : Bool, ∑ y' : Bool, T x' y' • (idealProj α' x' * idealBell * (idealProj β' y')ᵀ)) :
    S.PA α x * S.Ψ * (S.PB β y)ᵀ =
      ∑ x' : Bool, ∑ y' : Bool, T x' y' • (S.PA α' x' * S.Ψ * (S.PB β' y')ᵀ) := by
  have hlin_add : ∀ (M N : Matrix (Fin 2) (Fin 2) ℂ),
      S.idealToSpan (M + N) = S.idealToSpan M + S.idealToSpan N := fun M N => by
    simp only [idealToSpan, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  have hlin_smul : ∀ (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ),
      S.idealToSpan (c • M) = c • S.idealToSpan M := fun c M => by
    simp only [idealToSpan, Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
  have h1 := congrArg S.idealToSpan hIdeal
  rw [← S.idealToSpan_intertwines α β x y idealBell, S.idealToSpan_idealBell] at h1
  rw [h1]
  simp only [Fintype.sum_bool, hlin_add, hlin_smul,
    ← S.idealToSpan_intertwines α' β' _ _ idealBell, S.idealToSpan_idealBell]

end SelfTestSetting

end QatlibQuantumEntanglement.Papers.ApparatusSelf03
