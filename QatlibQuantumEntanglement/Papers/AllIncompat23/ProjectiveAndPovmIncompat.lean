module

public import QatlibQuantumEntanglement.Papers.AllIncompat23.BilateralSharpness
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Measurement incompatibility and Bell nonlocality (projective, POVM, and fixed-resource criteria)

Formalizes the full theoretical content of Priya Ghosh, Chirag Srivastava, Swati Choudhary,
and Ujjwal Sen, *Measurement incompatibility at all remote parties do not always permit
Bell nonlocality* (`arXiv:2312.15705v2`, Phys. Rev. A 111, 052208):
- **Observation 1 (§III.A)**: for arbitrary finite dimensions, any pair of incompatible
  projective dichotomic observables on Alice and any pair on Bob admit a pure bipartite
  state violating the CHSH inequality (`|⟨ψ | S | ψ⟩| > 2`), proved via Landau's identity;
- **Observation 2 (§III.B, Eqs. (6)–(7))**: explicit unsharp qubit POVMs with sharpness
  `λ ∈ (1/√2, 2^{-1/4}]` are provably incompatible (non-jointly-measurable) on both parties,
  yet satisfy `|Tr(ρ S_k)| ≤ 2√2 λ² ≤ 2` for every bipartite density matrix `ρ` and all
  four CHSH operators `S_0, S_1, S_2, S_3` (with `2√2 λ²` attained at `|Φ⁺⟩`);
- **Observation 3, Corollary 1, and Corollary 2 (§IV.A, Eqs. (8)–(16))**: for pure two-qubit
  states `|ψ⟩ = √E |00⟩ + √(1 - E) |11⟩` (`X = 1 - 2√(E(1 - E))`) and projective qubit
  observables with incompatibility `Δ = sin θ sin φ`, the exact maximum CHSH value over all
  local unitaries `U₁ ⊗ U₂` is `F₁(X, Δ) = (2 - X)√(1 + Δ) + X√(1 - Δ)`, yielding the
  Corollary 1 threshold `E > (1 - √(2√2 - 2)) / 2` and Corollary 2 non-monotonicity for
  `0 < E < 1/2` versus strict monotonicity at `E = 1/2`;
- **Observation 4 (§IV.B, Eqs. (17)–(18))**: exact optimization of `F₁(X, λ sin φ)` over
  `φ ∈ [0, π/2]`, yielding `T₁(X, λ)` for `X ≤ X_c(λ)` and `T₂(X) = 2√(2 - 2X + X²)` for
  `X ≥ X_c(λ)`, while refuting the two false monotonicity/boundary bullet claims in the
  printed proof on p. 6;
- **Corollary 3 — Confirmed Counterexample (`e001`) + Fixed-State Characterization**:
  under Observation 4's local-unitary-optimized model, EVERY entangled pure two-qubit state
  `E ∈ (0, 1/2]` and EVERY Alice incompatibility `λ ∈ (0, 1]` strictly violates CHSH
  (refuting Corollary 3's "if and only if `E = 1/2`" under Observation 4's model); whereas
  in the fixed-state (no local unitary on Alice) model, universal violation over all
  incompatible Alice pairs holds if and only if `E = 1/2`.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.AllIncompat23

open Matrix
open scoped ComplexOrder

private lemma toEuclideanLin_eq_toLp {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) (v : EuclideanSpace ℂ n) :
    Matrix.toEuclideanLin A v = WithLp.toLp 2 (A *ᵥ v.ofLp) := rfl

/-! ### Section 1: Observation 1 — Incompatible projective measurements always violate CHSH -/

/-- The CHSH Bell operator `S = A₀ ⊗ (B₀ + B₁) + A₁ ⊗ (B₀ - B₁)` (Eq. (4)). -/
def chshOp {ιA ιB : Type*} (A₀ A₁ : Matrix ιA ιA ℂ) (B₀ B₁ : Matrix ιB ιB ℂ) :
    Matrix (ιA × ιB) (ιA × ιB) ℂ :=
  Matrix.kroneckerMap (· * ·) A₀ (B₀ + B₁) + Matrix.kroneckerMap (· * ·) A₁ (B₀ - B₁)

/-- Landau's identity: for dichotomic projective observables (`Aᵢ² = I, Bⱼ² = I`),
`S² = 4 I - [A₀, A₁] ⊗ [B₀, B₁]`. -/
theorem chshOp_sq {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    {A₀ A₁ : Matrix ιA ιA ℂ} {B₀ B₁ : Matrix ιB ιB ℂ}
    (hA₀ : A₀ * A₀ = 1) (hA₁ : A₁ * A₁ = 1) (hB₀ : B₀ * B₀ = 1) (hB₁ : B₁ * B₁ = 1) :
    chshOp A₀ A₁ B₀ B₁ * chshOp A₀ A₁ B₀ B₁ =
      (4 : ℂ) • (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) -
        Matrix.kroneckerMap (· * ·) (A₀ * A₁ - A₁ * A₀) (B₀ * B₁ - B₁ * B₀) := by
  have hBsum : (B₀ + B₁) * (B₀ + B₁) = (2 : ℂ) • 1 + (B₀ * B₁ + B₁ * B₀) := by
    simp only [Matrix.add_mul, Matrix.mul_add, hB₀, hB₁, two_smul]
    abel
  have hBdiff : (B₀ - B₁) * (B₀ - B₁) = (2 : ℂ) • 1 - (B₀ * B₁ + B₁ * B₀) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, hB₀, hB₁, two_smul]
    abel
  have hBcross1 : (B₀ + B₁) * (B₀ - B₁) = -(B₀ * B₁ - B₁ * B₀) := by
    simp only [Matrix.add_mul, Matrix.mul_sub, hB₀, hB₁]
    abel
  have hBcross2 : (B₀ - B₁) * (B₀ + B₁) = B₀ * B₁ - B₁ * B₀ := by
    simp only [Matrix.sub_mul, Matrix.mul_add, hB₀, hB₁]
    abel
  have hkron_add_right : ∀ (X : Matrix ιA ιA ℂ) (Y Z : Matrix ιB ιB ℂ),
      Matrix.kroneckerMap (· * ·) X (Y + Z) =
        Matrix.kroneckerMap (· * ·) X Y + Matrix.kroneckerMap (· * ·) X Z := by
    intro X Y Z; ext ⟨i, j⟩ ⟨k, l⟩; simp [Matrix.kroneckerMap_apply, mul_add]
  have hkron_sub_right : ∀ (X : Matrix ιA ιA ℂ) (Y Z : Matrix ιB ιB ℂ),
      Matrix.kroneckerMap (· * ·) X (Y - Z) =
        Matrix.kroneckerMap (· * ·) X Y - Matrix.kroneckerMap (· * ·) X Z := by
    intro X Y Z; ext ⟨i, j⟩ ⟨k, l⟩; simp [Matrix.kroneckerMap_apply, mul_sub]
  have hkron_sub_left : ∀ (X Y : Matrix ιA ιA ℂ) (Z : Matrix ιB ιB ℂ),
      Matrix.kroneckerMap (· * ·) (X - Y) Z =
        Matrix.kroneckerMap (· * ·) X Z - Matrix.kroneckerMap (· * ·) Y Z := by
    intro X Y Z; ext ⟨i, j⟩ ⟨k, l⟩; simp [Matrix.kroneckerMap_apply, sub_mul]
  have hkron_neg_right : ∀ (X : Matrix ιA ιA ℂ) (Y : Matrix ιB ιB ℂ),
      Matrix.kroneckerMap (· * ·) X (-Y) = -Matrix.kroneckerMap (· * ·) X Y := by
    intro X Y; ext ⟨i, j⟩ ⟨k, l⟩; simp [Matrix.kroneckerMap_apply]
  have hkron_smul_right : ∀ (c : ℂ) (X : Matrix ιA ιA ℂ) (Y : Matrix ιB ιB ℂ),
      Matrix.kroneckerMap (· * ·) X (c • Y) = c • Matrix.kroneckerMap (· * ·) X Y := by
    intro c X Y; ext ⟨i, j⟩ ⟨k, l⟩; simp [Matrix.kroneckerMap_apply]; ring
  have hkron_one : Matrix.kroneckerMap (· * ·) (1 : Matrix ιA ιA ℂ) (1 : Matrix ιB ιB ℂ) = 1 := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : i = k <;> by_cases h2 : j = l <;> simp [h1, h2]
  unfold chshOp
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    hA₀, hA₁, hBsum, hBdiff, hBcross1, hBcross2,
    hkron_add_right, hkron_sub_right, hkron_neg_right, hkron_sub_left,
    hkron_smul_right, hkron_one]
  have h4 : (2 : ℂ) • (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) + (2 : ℂ) • 1 = (4 : ℂ) • 1 := by
    rw [← add_smul]; norm_num
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, Matrix.kroneckerMap_apply, Prod.mk.injEq]
  by_cases h1 : i = k <;> by_cases h2 : j = l <;> simp [h1, h2] <;> ring

private theorem hermitian_traceless_nonzero_pos_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (hne : H ≠ 0) (htr : Matrix.trace H = 0) :
    ∃ (μ : ℝ) (u : ι → ℂ), 0 < μ ∧ (∑ i : ι, Complex.normSq (u i) = 1) ∧ H *ᵥ u = (μ : ℂ) • u := by
  have hsum : ∑ i : ι, hH.eigenvalues i = 0 := by
    have h1 := hH.trace_eq_sum_eigenvalues
    rw [htr] at h1
    exact Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using h1.symm)
  have hex_ne : ∃ i : ι, hH.eigenvalues i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) = (0 : Matrix ι ι ℂ) := by
      ext a b
      simp only [Matrix.diagonal_apply, Function.comp_apply, Matrix.zero_apply]
      by_cases hab : a = b
      · subst hab; simp [hall a]
      · simp [hab]
    have h0 : H = (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
        star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := hH.spectral_theorem
    rw [h0, hdiag, Matrix.mul_zero, Matrix.zero_mul]
  have hex_pos : ∃ i : ι, 0 < hH.eigenvalues i := by
    by_contra hle
    push Not at hle
    rcases hex_ne with ⟨i0, hi0⟩
    have hlt : hH.eigenvalues i0 < 0 := lt_of_le_of_ne (hle i0) hi0
    have hsum_neg : ∑ i : ι, hH.eigenvalues i < 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have hrest : ∑ i ∈ Finset.univ.erase i0, hH.eigenvalues i ≤ 0 :=
        Finset.sum_nonpos fun i _ => hle i
      linarith
    linarith
  rcases hex_pos with ⟨i0, hi0⟩
  let u : ι → ℂ := fun k => (hH.eigenvectorBasis i0).ofLp k
  refine ⟨hH.eigenvalues i0, u, hi0, ?_, ?_⟩
  · have hnorm := hH.eigenvectorBasis.orthonormal.1 i0
    have h1 : ∑ k : ι, Complex.normSq (u k) = ‖hH.eigenvectorBasis i0‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.normSq_eq_norm_sq]
    rw [h1, hnorm]; norm_num
  · exact hH.mulVec_eigenvectorBasis i0

/-- **Observation 1** (Ghosh et al., §III.A): for arbitrary finite dimensions, any pair of
non-commuting projective dichotomic observables `A₀, A₁` on Alice and any pair `B₀, B₁` on
Bob admit a normalized pure bipartite state `ψ` strictly violating the CHSH inequality:
`|⟨ψ | S | ψ⟩| > 2`. -/
theorem observation_1_projective_violation
    {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    {A₀ A₁ : Matrix ιA ιA ℂ} {B₀ B₁ : Matrix ιB ιB ℂ}
    (hA₀_h : A₀.IsHermitian) (hA₁_h : A₁.IsHermitian)
    (hA₀_sq : A₀ * A₀ = 1) (hA₁_sq : A₁ * A₁ = 1) (hA_inc : A₀ * A₁ ≠ A₁ * A₀)
    (hB₀_h : B₀.IsHermitian) (hB₁_h : B₁.IsHermitian)
    (hB₀_sq : B₀ * B₀ = 1) (hB₁_sq : B₁ * B₁ = 1) (hB_inc : B₀ * B₁ ≠ B₁ * B₀) :
    ∃ ψ : ιA × ιB → ℂ,
      (∑ p : ιA × ιB, Complex.normSq (ψ p) = 1) ∧
      2 < |(star ψ ⬝ᵥ (chshOp A₀ A₁ B₀ B₁ *ᵥ ψ)).re| := by
  let HA : Matrix ιA ιA ℂ := Complex.I • (A₀ * A₁ - A₁ * A₀)
  let HB : Matrix ιB ιB ℂ := Complex.I • (B₀ * B₁ - B₁ * B₀)
  have hHA_herm : HA.IsHermitian := by
    simp only [Matrix.IsHermitian, HA, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, hA₀_h.eq, hA₁_h.eq, Complex.star_def, Complex.conj_I]
    ext i j; simp; ring
  have hHB_herm : HB.IsHermitian := by
    simp only [Matrix.IsHermitian, HB, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, hB₀_h.eq, hB₁_h.eq, Complex.star_def, Complex.conj_I]
    ext i j; simp; ring
  have hHA_ne : HA ≠ 0 := by
    intro h
    apply hA_inc
    have h0 : A₀ * A₁ - A₁ * A₀ = 0 := by
      have := congrArg (fun M => (-Complex.I) • M) h
      simpa [HA, smul_smul] using this
    exact sub_eq_zero.mp h0
  have hHB_ne : HB ≠ 0 := by
    intro h
    apply hB_inc
    have h0 : B₀ * B₁ - B₁ * B₀ = 0 := by
      have := congrArg (fun M => (-Complex.I) • M) h
      simpa [HB, smul_smul] using this
    exact sub_eq_zero.mp h0
  have hHA_tr : Matrix.trace HA = 0 := by
    simp only [HA, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm A₀ A₁, sub_self,
      smul_zero]
  have hHB_tr : Matrix.trace HB = 0 := by
    simp only [HB, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm B₀ B₁, sub_self,
      smul_zero]
  rcases hermitian_traceless_nonzero_pos_eigenvector hHA_herm hHA_ne hHA_tr with
    ⟨α, u, hα_pos, hu_norm, hu_eig⟩
  rcases hermitian_traceless_nonzero_pos_eigenvector hHB_herm hHB_ne hHB_tr with
    ⟨β, v, hβ_pos, hv_norm, hv_eig⟩
  let S : Matrix (ιA × ιB) (ιA × ιB) ℂ := chshOp A₀ A₁ B₀ B₁
  have hS_herm : S.IsHermitian := by
    have hkron_h : ∀ (X : Matrix ιA ιA ℂ) (Y : Matrix ιB ιB ℂ),
        X.IsHermitian → Y.IsHermitian → (Matrix.kroneckerMap (· * ·) X Y).IsHermitian := by
      intro X Y hX hY
      ext ⟨i, j⟩ ⟨k, l⟩
      simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul]
      have h1 := congrArg (fun M => M i k) hX.eq
      have h2 := congrArg (fun M => M j l) hY.eq
      simp only [Matrix.conjTranspose_apply] at h1 h2
      rw [h1, h2, mul_comm]
    have hBp : (B₀ + B₁).IsHermitian := hB₀_h.add hB₁_h
    have hBm : (B₀ - B₁).IsHermitian := hB₀_h.sub hB₁_h
    exact (hkron_h A₀ (B₀ + B₁) hA₀_h hBp).add (hkron_h A₁ (B₀ - B₁) hA₁_h hBm)
  -- Product test vector w = u ⊗ v satisfies S² w = (4 + α β) w
  let w : ιA × ιB → ℂ := fun p => u p.1 * v p.2
  have hw_norm : ∑ p : ιA × ιB, Complex.normSq (w p) = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [w, map_mul, ← Finset.mul_sum, hv_norm, mul_one]
    exact hu_norm
  have hS2_w : (S * S) *ᵥ w = ((4 + α * β : ℝ) : ℂ) • w := by
    have hsq := chshOp_sq hA₀_sq hA₁_sq hB₀_sq hB₁_sq
    have hcomm : -(Matrix.kroneckerMap (· * ·) (A₀ * A₁ - A₁ * A₀) (B₀ * B₁ - B₁ * B₀)) =
        Matrix.kroneckerMap (· * ·) HA HB := by
      ext ⟨i, j⟩ ⟨k, l⟩
      simp only [Matrix.neg_apply, Matrix.kroneckerMap_apply, HA, HB, Matrix.smul_apply,
        smul_eq_mul]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -(A₀ * A₁ - A₁ * A₀) i k * (B₀ * B₁ - B₁ * B₀) j l * hI2
    have hsq' : S * S = (4 : ℂ) • 1 + Matrix.kroneckerMap (· * ·) HA HB := by
      change chshOp A₀ A₁ B₀ B₁ * chshOp A₀ A₁ B₀ B₁ = _
      rw [hsq, sub_eq_add_neg, hcomm]
    rw [hsq', Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hkron_mv : Matrix.kroneckerMap (· * ·) HA HB *ᵥ w = ((α * β : ℝ) : ℂ) • w := by
      ext ⟨i, j⟩
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        w, Pi.smul_apply, smul_eq_mul]
      have hlhs : ∑ k : ιA, ∑ l : ιB, HA i k * HB j l * (u k * v l) =
          (∑ k : ιA, HA i k * u k) * (∑ l : ιB, HB j l * v l) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hlhs]
      have h1 : ∑ k : ιA, HA i k * u k = (α : ℂ) * u i := congrFun hu_eig i
      have h2 : ∑ l : ιB, HB j l * v l = (β : ℂ) * v j := congrFun hv_eig j
      rw [h1, h2]
      push_cast; ring
    rw [hkron_mv, ← add_smul]
    push_cast; rfl
  -- If all eigenvalues of S satisfied |s_k| ≤ 2, then ‖S w‖² = ⟨w | S² | w⟩ ≤ 4, contradiction!
  have hex_eig : ∃ k : ιA × ιB, 2 < |hS_herm.eigenvalues k| := by
    by_contra hle
    push Not at hle
    -- Expand w in S's eigenbasis b_k = hS_herm.eigenvectorBasis k
    let wE : EuclideanSpace ℂ (ιA × ιB) := WithLp.toLp 2 w
    have hwE_norm : ‖wE‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa only [wE, Complex.normSq_eq_norm_sq] using hw_norm
    have hparseval : ∑ k : ιA × ιB, Complex.normSq (inner ℂ (hS_herm.eigenvectorBasis k) wE) = 1 := by
      have h := hS_herm.eigenvectorBasis.sum_sq_norm_inner_right wE
      simp only [← Complex.normSq_eq_norm_sq] at h
      rw [h, hwE_norm]
    have hSw_norm : ∑ k : ιA × ιB,
        (hS_herm.eigenvalues k) ^ 2 *
          Complex.normSq (inner ℂ (hS_herm.eigenvectorBasis k) wE) = 4 + α * β := by
      -- Compute ‖S wE‖² in two ways: via Parseval and via ⟨w | S² | w⟩ = 4 + α β
      have h1 : ‖Matrix.toEuclideanLin S wE‖ ^ 2 =
          ∑ k : ιA × ιB,
            (hS_herm.eigenvalues k) ^ 2 *
              Complex.normSq (inner ℂ (hS_herm.eigenvectorBasis k) wE) := by
        rw [← hS_herm.eigenvectorBasis.sum_sq_norm_inner_right (Matrix.toEuclideanLin S wE)]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hinner : inner ℂ (hS_herm.eigenvectorBasis k) (Matrix.toEuclideanLin S wE) =
            (hS_herm.eigenvalues k : ℂ) * inner ℂ (hS_herm.eigenvectorBasis k) wE := by
          have hSk : Matrix.toEuclideanLin S (hS_herm.eigenvectorBasis k) =
              (hS_herm.eigenvalues k : ℂ) • hS_herm.eigenvectorBasis k := by
            ext p; exact congrFun (hS_herm.mulVec_eigenvectorBasis k) p
          have hadj : inner ℂ (hS_herm.eigenvectorBasis k) (Matrix.toEuclideanLin S wE) =
              inner ℂ (Matrix.toEuclideanLin S (hS_herm.eigenvectorBasis k)) wE := by
            simp only [PiLp.inner_apply, RCLike.inner_apply, toEuclideanLin_eq_toLp,
              Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, map_sum, map_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            have hpq := congrArg (fun M => M q p) hS_herm.eq
            simp only [Matrix.conjTranspose_apply, Complex.star_def] at hpq
            rw [← hpq]; ring
          rw [hadj, hSk, inner_smul_left, Complex.conj_ofReal]
        rw [hinner, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          Complex.normSq_eq_norm_sq]
      have h2 : ‖Matrix.toEuclideanLin S wE‖ ^ 2 = 4 + α * β := by
        apply Complex.ofReal_injective
        have hnorm_inner : ((‖Matrix.toEuclideanLin S wE‖ ^ 2 : ℝ) : ℂ) =
            star (S *ᵥ w) ⬝ᵥ (S *ᵥ w) := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [← Complex.normSq_eq_norm_sq, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
          rfl
        have hS_star : star (S *ᵥ w) ⬝ᵥ (S *ᵥ w) = star w ⬝ᵥ ((S * S) *ᵥ w) := by
          have : star (S *ᵥ w) ⬝ᵥ (S *ᵥ w) = star w ⬝ᵥ (Sᴴ *ᵥ (S *ᵥ w)) := by
            calc
              star (S *ᵥ w) ⬝ᵥ (S *ᵥ w)
                = ∑ q, (∑ p, star (w p) * star (S q p)) * (∑ r, S q r * w r) := by
                    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul,
                      mul_comm]
              _ = ∑ q, ∑ p, ∑ r, star (w p) * star (S q p) * (S q r * w r) := by
                    refine Finset.sum_congr rfl fun q _ => ?_
                    rw [Finset.sum_mul]
                    exact Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
              _ = ∑ p, ∑ q, ∑ r, star (w p) * star (S q p) * (S q r * w r) := Finset.sum_comm
              _ = star w ⬝ᵥ (Sᴴ *ᵥ (S *ᵥ w)) := by
                    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
                      Finset.mul_sum]
                    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
                      Finset.sum_congr rfl fun r _ => by ring
          rw [this, hS_herm.eq, Matrix.mulVec_mulVec]
        rw [hnorm_inner, hS_star, hS2_w, dotProduct_smul, smul_eq_mul]
        have hw1 : star w ⬝ᵥ w = 1 := by
          have : star w ⬝ᵥ w = ((∑ p : ιA × ιB, Complex.normSq (w p) : ℝ) : ℂ) := by
            push_cast
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Complex.normSq_eq_conj_mul_self, starRingEnd_apply]; rfl
          rw [this, hw_norm]; simp
        rw [hw1, mul_one]
      linarith
    have hbound : ∑ k : ιA × ιB,
        (hS_herm.eigenvalues k) ^ 2 *
          Complex.normSq (inner ℂ (hS_herm.eigenvectorBasis k) wE) ≤ 4 := by
      calc
        ∑ k : ιA × ιB, (hS_herm.eigenvalues k) ^ 2 *
            Complex.normSq (inner ℂ (hS_herm.eigenvectorBasis k) wE)
          ≤ ∑ k : ιA × ιB, 4 * Complex.normSq (inner ℂ (hS_herm.eigenvectorBasis k) wE) := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hsqk : (hS_herm.eigenvalues k) ^ 2 ≤ 4 := by
                have := hle k
                nlinarith [sq_abs (hS_herm.eigenvalues k), abs_nonneg (hS_herm.eigenvalues k)]
              exact mul_le_mul_of_nonneg_right hsqk (Complex.normSq_nonneg _)
        _ = 4 * ∑ k : ιA × ιB, Complex.normSq (inner ℂ (hS_herm.eigenvectorBasis k) wE) :=
              (Finset.mul_sum _ _ _).symm
        _ = 4 := by rw [hparseval, mul_one]
    nlinarith [mul_pos hα_pos hβ_pos]
  rcases hex_eig with ⟨k, hk⟩
  let ψ : ιA × ιB → ℂ := fun p => (hS_herm.eigenvectorBasis k).ofLp p
  have hψ_norm : ∑ p : ιA × ιB, Complex.normSq (ψ p) = 1 := by
    have hnorm := hS_herm.eigenvectorBasis.orthonormal.1 k
    have h1 : ∑ p : ιA × ιB, Complex.normSq (ψ p) = ‖hS_herm.eigenvectorBasis k‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Complex.normSq_eq_norm_sq]
    rw [h1, hnorm]; norm_num
  have hψ_val : (star ψ ⬝ᵥ (S *ᵥ ψ)).re = hS_herm.eigenvalues k := by
    have heig : S *ᵥ ψ = (hS_herm.eigenvalues k : ℂ) • ψ := hS_herm.mulVec_eigenvectorBasis k
    rw [heig, dotProduct_smul, smul_eq_mul]
    have h1 : star ψ ⬝ᵥ ψ = 1 := by
      have : star ψ ⬝ᵥ ψ = ((∑ p : ιA × ιB, Complex.normSq (ψ p) : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Complex.normSq_eq_conj_mul_self, starRingEnd_apply]; rfl
      rw [this, hψ_norm]; simp
    rw [h1, mul_one, Complex.ofReal_re]
  exact ⟨ψ, hψ_norm, by rw [hψ_val]; exact hk⟩

/-! ### Section 2: Observation 2 — Incompatible qubit POVMs with zero CHSH violation -/

/-- Pauli `σ_x` matrix. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli `σ_y` matrix. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Pauli `σ_z` matrix. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Joint measurability of two binary qubit POVMs `{M0p, M0m}` and `{M1p, M1m}`:
existence of a 4-outcome positive-semidefinite parent POVM `{Gpp, Gpm, Gmp, Gmm}`
reproducing both marginals. -/
def IsJointlyMeasurable (M0p M0m M1p M1m : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ Gpp Gpm Gmp Gmm : Matrix (Fin 2) (Fin 2) ℂ,
    Gpp.PosSemidef ∧ Gpm.PosSemidef ∧ Gmp.PosSemidef ∧ Gmm.PosSemidef ∧
    Gpp + Gpm = M0p ∧ Gmp + Gmm = M0m ∧ Gpp + Gmp = M1p ∧ Gpm + Gmm = M1m

/-- Alice's binary POVM effects in Observation 2: `M_{±|0} = (I ± λ σ_z)/2`,
`M_{±|1} = (I ± λ σ_x)/2`. -/
noncomputable def obs2Alice0 (lam : ℝ) (sgn : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 + ((sgn * lam : ℝ) : ℂ) • pauliZ)

noncomputable def obs2Alice1 (lam : ℝ) (sgn : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 + ((sgn * lam : ℝ) : ℂ) • pauliX)

/-- Bob's binary POVM effects in Observation 2: `N_{±|0} = (I ± (λ/√2)(σ_z + σ_x))/2`,
`N_{±|1} = (I ± (λ/√2)(σ_z - σ_x))/2`. -/
noncomputable def obs2Bob0 (lam : ℝ) (sgn : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 + ((sgn * lam / Real.sqrt 2 : ℝ) : ℂ) • (pauliZ + pauliX))

noncomputable def obs2Bob1 (lam : ℝ) (sgn : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 + ((sgn * lam / Real.sqrt 2 : ℝ) : ℂ) • (pauliZ - pauliX))

private theorem posSemidef_two_quad_le_trace {G : Matrix (Fin 2) (Fin 2) ℂ}
    (hG : G.PosSemidef) (w : Fin 2 → ℂ) :
    (star w ⬝ᵥ (G *ᵥ w)).re ≤ (Complex.normSq (w 0) + Complex.normSq (w 1)) * (Matrix.trace G).re := by
  let wPerp : Fin 2 → ℂ := ![-(star (w 1)), star (w 0)]
  have hnn : 0 ≤ (star wPerp ⬝ᵥ (G *ᵥ wPerp)).re :=
    (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hG).2 wPerp)).1
  have hsum : star w ⬝ᵥ (G *ᵥ w) + star wPerp ⬝ᵥ (G *ᵥ wPerp) =
      ((Complex.normSq (w 0) + Complex.normSq (w 1) : ℝ) : ℂ) * Matrix.trace G := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two, wPerp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.trace, Matrix.diag,
      star_neg, star_star, Complex.ofReal_add, Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
    ring
  have hre_sum := congrArg Complex.re hsum
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at hre_sum
  linarith

/-- Alice's unsharp POVMs in Observation 2 are incompatible whenever `λ > 1 / √2`. -/
theorem obs2Alice_incompatible {lam : ℝ} (hlam : 1 / Real.sqrt 2 < lam) :
    ¬ IsJointlyMeasurable (obs2Alice0 lam 1) (obs2Alice0 lam (-1))
        (obs2Alice1 lam 1) (obs2Alice1 lam (-1)) := by
  rintro ⟨Gpp, Gpm, Gmp, Gmm, hpp, hpm, hmp, hmm, h0p, h0m, h1p, h1m⟩
  have hsum_all : Gpp + Gpm + Gmp + Gmm = 1 := by
    have h0 : obs2Alice0 lam 1 + obs2Alice0 lam (-1) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [obs2Alice0, pauliZ, Matrix.of_apply] <;> ring
    calc
      Gpp + Gpm + Gmp + Gmm = (Gpp + Gpm) + (Gmp + Gmm) := by abel
      _ = obs2Alice0 lam 1 + obs2Alice0 lam (-1) := by rw [h0p, h0m]
      _ = 1 := h0
  have htr_sum : (Matrix.trace Gpp).re + (Matrix.trace Gpm).re +
      (Matrix.trace Gmp).re + (Matrix.trace Gmm).re = 2 := by
    have h := congrArg (fun M => (Matrix.trace M).re) hsum_all
    simp only [Matrix.trace_add, Complex.add_re, Matrix.trace_one, Fintype.card_fin,
      Complex.natCast_re] at h
    exact h
  have hdiff1 : (2 : ℂ) • (Gpp - Gmm) = (lam : ℂ) • (pauliZ + pauliX) := by
    have h1 : (Gpp + Gpm) - (Gmp + Gmm) = (lam : ℂ) • pauliZ := by
      rw [h0p, h0m]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [obs2Alice0, pauliZ, Matrix.of_apply] <;> ring
    have h2 : (Gpp + Gmp) - (Gpm + Gmm) = (lam : ℂ) • pauliX := by
      rw [h1p, h1m]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [obs2Alice1, pauliX, Matrix.of_apply] <;> ring
    have h3 : ((Gpp + Gpm) - (Gmp + Gmm)) + ((Gpp + Gmp) - (Gpm + Gmm)) =
        (lam : ℂ) • pauliZ + (lam : ℂ) • pauliX := by rw [h1, h2]
    rw [← smul_add] at h3
    convert h3 using 1
    ext i j; simp; ring
  have hdiff2 : (2 : ℂ) • (Gpm - Gmp) = (lam : ℂ) • (pauliZ - pauliX) := by
    have h1 : (Gpp + Gpm) - (Gmp + Gmm) = (lam : ℂ) • pauliZ := by
      rw [h0p, h0m]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [obs2Alice0, pauliZ, Matrix.of_apply] <;> ring
    have h2 : (Gpp + Gmp) - (Gpm + Gmm) = (lam : ℂ) • pauliX := by
      rw [h1p, h1m]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [obs2Alice1, pauliX, Matrix.of_apply] <;> ring
    have h3 : ((Gpp + Gpm) - (Gmp + Gmm)) - ((Gpp + Gmp) - (Gpm + Gmm)) =
        (lam : ℂ) • pauliZ - (lam : ℂ) • pauliX := by rw [h1, h2]
    rw [← smul_sub] at h3
    convert h3 using 1
    ext i j; simp; ring
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  set c : ℝ := 1 + Real.sqrt 2
  have hc_sq : c ^ 2 + 1 = 4 + 2 * Real.sqrt 2 := by simp only [c]; nlinarith [hs2]
  have hc_pos : 0 < c ^ 2 + 1 := by positivity
  -- Helper: real quadratic form ≥ 0 for PSD
  have hpsd_re : ∀ {G : Matrix (Fin 2) (Fin 2) ℂ}, G.PosSemidef → ∀ w : Fin 2 → ℂ,
      0 ≤ (star w ⬝ᵥ (G *ᵥ w)).re := fun hG w =>
        (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hG).2 w)).1
  have hbound : ∀ (G1 G2 : Matrix (Fin 2) (Fin 2) ℂ) (w : Fin 2 → ℂ) (s : ℝ),
      G1.PosSemidef → G2.PosSemidef →
      (star w ⬝ᵥ (((2 : ℂ) • (G1 - G2)) *ᵥ w)).re =
        s * (Complex.normSq (w 0) + Complex.normSq (w 1)) →
      0 < Complex.normSq (w 0) + Complex.normSq (w 1) →
      s ≤ 2 * (Matrix.trace G1).re := by
    intro G1 G2 w s h1 h2 heq hwpos
    have hlin : (star w ⬝ᵥ (((2 : ℂ) • (G1 - G2)) *ᵥ w)).re =
        2 * (star w ⬝ᵥ (G1 *ᵥ w)).re - 2 * (star w ⬝ᵥ (G2 *ᵥ w)).re := by
      simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub,
        smul_eq_mul, Complex.mul_re, Complex.sub_re, Complex.re_ofNat, Complex.im_ofNat]
      ring
    have hle1 := posSemidef_two_quad_le_trace h1 w
    have hnn2 := hpsd_re h2 w
    nlinarith
  have htr_pp : Real.sqrt 2 * lam ≤ 2 * (Matrix.trace Gpp).re := by
    let w : Fin 2 → ℂ := ![(c : ℂ), 1]
    refine hbound Gpp Gmm w (Real.sqrt 2 * lam) hpp hmm ?_ ?_
    · rw [hdiff1]
      simp [w, pauliZ, pauliX, c, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Complex.mul_re,
        Complex.normSq_apply]
      linear_combination -lam * (1 + Real.sqrt 2) * hs2
    · simp [w, Complex.normSq_apply]; positivity
  have htr_mm : Real.sqrt 2 * lam ≤ 2 * (Matrix.trace Gmm).re := by
    let w : Fin 2 → ℂ := ![1, -(c : ℂ)]
    have hneg : (2 : ℂ) • (Gmm - Gpp) = -((lam : ℂ) • (pauliZ + pauliX)) := by
      rw [← hdiff1]; ext i j; simp; ring
    refine hbound Gmm Gpp w (Real.sqrt 2 * lam) hmm hpp ?_ ?_
    · rw [hneg]
      simp [w, pauliZ, pauliX, c, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Complex.mul_re,
        Complex.normSq_apply]
      linear_combination -lam * (1 + Real.sqrt 2) * hs2
    · simp [w, Complex.normSq_apply]; positivity
  have htr_pm : Real.sqrt 2 * lam ≤ 2 * (Matrix.trace Gpm).re := by
    let w : Fin 2 → ℂ := ![(c : ℂ), -1]
    refine hbound Gpm Gmp w (Real.sqrt 2 * lam) hpm hmp ?_ ?_
    · rw [hdiff2]
      simp [w, pauliZ, pauliX, c, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Complex.mul_re,
        Complex.normSq_apply]
      linear_combination -lam * (1 + Real.sqrt 2) * hs2
    · simp [w, Complex.normSq_apply]; positivity
  have htr_mp : Real.sqrt 2 * lam ≤ 2 * (Matrix.trace Gmp).re := by
    let w : Fin 2 → ℂ := ![1, (c : ℂ)]
    have hneg : (2 : ℂ) • (Gmp - Gpm) = -((lam : ℂ) • (pauliZ - pauliX)) := by
      rw [← hdiff2]; ext i j; simp; ring
    refine hbound Gmp Gpm w (Real.sqrt 2 * lam) hmp hpm ?_ ?_
    · rw [hneg]
      simp [w, pauliZ, pauliX, c, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Complex.mul_re,
        Complex.normSq_apply]
      linear_combination -lam * (1 + Real.sqrt 2) * hs2
    · simp [w, Complex.normSq_apply]; positivity
  have hsum4 : 4 * (Real.sqrt 2 * lam) ≤ 4 := by linarith
  have hlam_le : lam ≤ 1 / Real.sqrt 2 := by
    rw [le_div_iff₀ hs2_pos]; linarith
  linarith

/-- Bob's unsharp POVMs in Observation 2 are incompatible whenever `λ > 1 / √2`. -/
theorem obs2Bob_incompatible {lam : ℝ} (hlam : 1 / Real.sqrt 2 < lam) :
    ¬ IsJointlyMeasurable (obs2Bob0 lam 1) (obs2Bob0 lam (-1))
        (obs2Bob1 lam 1) (obs2Bob1 lam (-1)) := by
  rintro ⟨Gpp, Gpm, Gmp, Gmm, hpp, hpm, hmp, hmm, h0p, h0m, h1p, h1m⟩
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsum_all : Gpp + Gpm + Gmp + Gmm = 1 := by
    have h0 : obs2Bob0 lam 1 + obs2Bob0 lam (-1) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [obs2Bob0, pauliZ, pauliX, Matrix.of_apply] <;> ring
    calc
      Gpp + Gpm + Gmp + Gmm = (Gpp + Gpm) + (Gmp + Gmm) := by abel
      _ = obs2Bob0 lam 1 + obs2Bob0 lam (-1) := by rw [h0p, h0m]
      _ = 1 := h0
  have htr_sum : (Matrix.trace Gpp).re + (Matrix.trace Gpm).re +
      (Matrix.trace Gmp).re + (Matrix.trace Gmm).re = 2 := by
    have h := congrArg (fun M => (Matrix.trace M).re) hsum_all
    simp only [Matrix.trace_add, Complex.add_re, Matrix.trace_one, Fintype.card_fin,
      Complex.natCast_re] at h
    exact h
  have h2div : (2 : ℝ) * (lam / Real.sqrt 2) = Real.sqrt 2 * lam := by
    field_simp [hs2_pos.ne']; linear_combination -lam * hs2
  have hdiff1 : (2 : ℂ) • (Gpp - Gmm) = ((Real.sqrt 2 * lam : ℝ) : ℂ) • pauliZ := by
    have h1 : (Gpp + Gpm) - (Gmp + Gmm) = ((lam / Real.sqrt 2 : ℝ) : ℂ) • (pauliZ + pauliX) := by
      rw [h0p, h0m]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [obs2Bob0, pauliZ, pauliX, Matrix.of_apply] <;> ring
    have h2 : (Gpp + Gmp) - (Gpm + Gmm) = ((lam / Real.sqrt 2 : ℝ) : ℂ) • (pauliZ - pauliX) := by
      rw [h1p, h1m]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [obs2Bob1, pauliZ, pauliX, Matrix.of_apply] <;> ring
    have h3 : ((Gpp + Gpm) - (Gmp + Gmm)) + ((Gpp + Gmp) - (Gpm + Gmm)) =
        ((lam / Real.sqrt 2 : ℝ) : ℂ) • (pauliZ + pauliX) +
        ((lam / Real.sqrt 2 : ℝ) : ℂ) • (pauliZ - pauliX) := by rw [h1, h2]
    ext i j
    have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j) h3
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    have h2c : (2 : ℂ) * ((lam / Real.sqrt 2 : ℝ) : ℂ) = ((Real.sqrt 2 * lam : ℝ) : ℂ) := by
      exact_mod_cast h2div
    linear_combination hij + h2c * pauliZ i j
  have hdiff2 : (2 : ℂ) • (Gpm - Gmp) = ((Real.sqrt 2 * lam : ℝ) : ℂ) • pauliX := by
    have h1 : (Gpp + Gpm) - (Gmp + Gmm) = ((lam / Real.sqrt 2 : ℝ) : ℂ) • (pauliZ + pauliX) := by
      rw [h0p, h0m]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [obs2Bob0, pauliZ, pauliX, Matrix.of_apply] <;> ring
    have h2 : (Gpp + Gmp) - (Gpm + Gmm) = ((lam / Real.sqrt 2 : ℝ) : ℂ) • (pauliZ - pauliX) := by
      rw [h1p, h1m]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [obs2Bob1, pauliZ, pauliX, Matrix.of_apply] <;> ring
    have h3 : ((Gpp + Gpm) - (Gmp + Gmm)) - ((Gpp + Gmp) - (Gpm + Gmm)) =
        ((lam / Real.sqrt 2 : ℝ) : ℂ) • (pauliZ + pauliX) -
        ((lam / Real.sqrt 2 : ℝ) : ℂ) • (pauliZ - pauliX) := by rw [h1, h2]
    ext i j
    have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j) h3
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    have h2c : (2 : ℂ) * ((lam / Real.sqrt 2 : ℝ) : ℂ) = ((Real.sqrt 2 * lam : ℝ) : ℂ) := by
      exact_mod_cast h2div
    linear_combination hij + h2c * pauliX i j
  have hpsd_re : ∀ {G : Matrix (Fin 2) (Fin 2) ℂ}, G.PosSemidef → ∀ w : Fin 2 → ℂ,
      0 ≤ (star w ⬝ᵥ (G *ᵥ w)).re := fun hG w =>
        (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hG).2 w)).1
  have hbound : ∀ (G1 G2 : Matrix (Fin 2) (Fin 2) ℂ) (w : Fin 2 → ℂ) (s : ℝ),
      G1.PosSemidef → G2.PosSemidef →
      (star w ⬝ᵥ (((2 : ℂ) • (G1 - G2)) *ᵥ w)).re =
        s * (Complex.normSq (w 0) + Complex.normSq (w 1)) →
      0 < Complex.normSq (w 0) + Complex.normSq (w 1) →
      s ≤ 2 * (Matrix.trace G1).re := by
    intro G1 G2 w s h1 h2 heq hwpos
    have hlin : (star w ⬝ᵥ (((2 : ℂ) • (G1 - G2)) *ᵥ w)).re =
        2 * (star w ⬝ᵥ (G1 *ᵥ w)).re - 2 * (star w ⬝ᵥ (G2 *ᵥ w)).re := by
      simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub,
        smul_eq_mul, Complex.mul_re, Complex.sub_re, Complex.re_ofNat, Complex.im_ofNat]
      ring
    have hle1 := posSemidef_two_quad_le_trace h1 w
    have hnn2 := hpsd_re h2 w
    nlinarith
  have htr_pp : Real.sqrt 2 * lam ≤ 2 * (Matrix.trace Gpp).re := by
    refine hbound Gpp Gmm ![1, 0] (Real.sqrt 2 * lam) hpp hmm ?_ (by simp)
    rw [hdiff1]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, pauliZ, Matrix.of_apply]
  have htr_mm : Real.sqrt 2 * lam ≤ 2 * (Matrix.trace Gmm).re := by
    have hneg : (2 : ℂ) • (Gmm - Gpp) = -(((Real.sqrt 2 * lam : ℝ) : ℂ) • pauliZ) := by
      rw [← hdiff1]; ext i j; simp; ring
    refine hbound Gmm Gpp ![0, 1] (Real.sqrt 2 * lam) hmm hpp ?_ (by simp)
    rw [hneg]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, pauliZ, Matrix.of_apply]
  have htr_pm : Real.sqrt 2 * lam ≤ 2 * (Matrix.trace Gpm).re := by
    refine hbound Gpm Gmp ![1, 1] (Real.sqrt 2 * lam) hpm hmp ?_ (by simp)
    rw [hdiff2]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, pauliX, Complex.mul_re]
    ring
  have htr_mp : Real.sqrt 2 * lam ≤ 2 * (Matrix.trace Gmp).re := by
    have hneg : (2 : ℂ) • (Gmp - Gpm) = -(((Real.sqrt 2 * lam : ℝ) : ℂ) • pauliX) := by
      rw [← hdiff2]; ext i j; simp; ring
    refine hbound Gmp Gpm ![1, -1] (Real.sqrt 2 * lam) hmp hpm ?_ (by simp)
    rw [hneg]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, pauliX, Complex.mul_re]
    ring
  have hsum4 : 4 * (Real.sqrt 2 * lam) ≤ 4 := by linarith
  have hlam_le : lam ≤ 1 / Real.sqrt 2 := by rw [le_div_iff₀ hs2_pos]; linarith
  linarith

/-- The four unsharp CHSH Bell operators for Observation 2 (swapping settings `(A₀, A₁)`
and `(B₀, B₁)` in Eq. (4)). -/
noncomputable def obs2ChshOp (lam : ℝ) (k : Fin 4) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  let A₀ := obs2Alice0 lam 1 - obs2Alice0 lam (-1)
  let A₁ := obs2Alice1 lam 1 - obs2Alice1 lam (-1)
  let B₀ := obs2Bob0 lam 1 - obs2Bob0 lam (-1)
  let B₁ := obs2Bob1 lam 1 - obs2Bob1 lam (-1)
  match k with
  | ⟨0, _⟩ => chshOp A₀ A₁ B₀ B₁
  | ⟨1, _⟩ => chshOp A₁ A₀ B₀ B₁
  | ⟨2, _⟩ => chshOp A₀ A₁ B₁ B₀
  | ⟨3, _⟩ => chshOp A₁ A₀ B₁ B₀

private theorem trace_mul_hermitian_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ M : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1)
    {C : ℝ} (_hC : 0 ≤ C)
    (hupper : ∀ v : ι → ℂ, (star v ⬝ᵥ (M *ᵥ v)).re ≤ C * ∑ i : ι, Complex.normSq (v i))
    (hlower : ∀ v : ι → ℂ, -C * ∑ i : ι, Complex.normSq (v i) ≤ (star v ⬝ᵥ (M *ᵥ v)).re) :
    |(Matrix.trace (ρ * M)).re| ≤ C := by
  -- Expand ρ in its spectral basis ρ = ∑ i, λ_i |e_i⟩⟨e_i| with λ_i ≥ 0, ∑ λ_i = 1
  have hspec : ρ = (hρ.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues) *
      star (hρ.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) := hρ.isHermitian.spectral_theorem
  have heig_nn : ∀ i : ι, 0 ≤ hρ.isHermitian.eigenvalues i := hρ.eigenvalues_nonneg
  have heig_sum : ∑ i : ι, hρ.isHermitian.eigenvalues i = 1 := by
    have h1 := hρ.isHermitian.trace_eq_sum_eigenvalues
    rw [htr] at h1
    exact Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using h1.symm)
  have htr_exp : (Matrix.trace (ρ * M)).re =
      ∑ i : ι, hρ.isHermitian.eigenvalues i *
        (star (fun p => (hρ.isHermitian.eigenvectorBasis i).ofLp p) ⬝ᵥ
          (M *ᵥ fun p => (hρ.isHermitian.eigenvectorBasis i).ofLp p)).re := by
    have hρ_eq : ∀ p q : ι, ρ p q =
        ∑ i : ι, (hρ.isHermitian.eigenvalues i : ℂ) *
          (hρ.isHermitian.eigenvectorBasis i).ofLp p *
          star ((hρ.isHermitian.eigenvectorBasis i).ofLp q) := by
      intro p q
      have h1 := congrArg (fun X : Matrix ι ι ℂ => X p q) hspec
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Function.comp_apply,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (hρ.isHermitian.eigenvectorBasis i).ofLp p * (hρ.isHermitian.eigenvalues i : ℂ) *
        star ((hρ.isHermitian.eigenvectorBasis i).ofLp q) = _
      ring
    have hCeq : Matrix.trace (ρ * M) =
        ∑ i : ι, (hρ.isHermitian.eigenvalues i : ℂ) *
          (star (fun p => (hρ.isHermitian.eigenvectorBasis i).ofLp p) ⬝ᵥ
            (M *ᵥ fun p => (hρ.isHermitian.eigenvectorBasis i).ofLp p)) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, Matrix.mulVec,
        Pi.star_apply, hρ_eq, Finset.sum_mul, Finset.mul_sum]
      calc
        ∑ p : ι, ∑ q : ι, ∑ i : ι,
            (hρ.isHermitian.eigenvalues i : ℂ) * (hρ.isHermitian.eigenvectorBasis i).ofLp p *
              star ((hρ.isHermitian.eigenvectorBasis i).ofLp q) * M q p
          = ∑ p : ι, ∑ i : ι, ∑ q : ι,
              (hρ.isHermitian.eigenvalues i : ℂ) * (hρ.isHermitian.eigenvectorBasis i).ofLp p *
                star ((hρ.isHermitian.eigenvectorBasis i).ofLp q) * M q p :=
              Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ i : ι, ∑ p : ι, ∑ q : ι,
              (hρ.isHermitian.eigenvalues i : ℂ) * (hρ.isHermitian.eigenvectorBasis i).ofLp p *
                star ((hρ.isHermitian.eigenvectorBasis i).ofLp q) * M q p := Finset.sum_comm
        _ = ∑ i : ι, ∑ q : ι, ∑ p : ι,
              (hρ.isHermitian.eigenvalues i : ℂ) *
                (star ((hρ.isHermitian.eigenvectorBasis i).ofLp q) *
                  (M q p * (hρ.isHermitian.eigenvectorBasis i).ofLp p)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
    rw [hCeq, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Complex.mul_re]
  have hunit : ∀ i : ι, ∑ p : ι, Complex.normSq ((hρ.isHermitian.eigenvectorBasis i).ofLp p) = 1 := by
    intro i
    have hnorm := hρ.isHermitian.eigenvectorBasis.orthonormal.1 i
    have h1 : ∑ p : ι, Complex.normSq ((hρ.isHermitian.eigenvectorBasis i).ofLp p) =
        ‖hρ.isHermitian.eigenvectorBasis i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Complex.normSq_eq_norm_sq]
    rw [h1, hnorm]; norm_num
  rw [htr_exp, abs_le]
  constructor
  · calc
      -C = ∑ i : ι, hρ.isHermitian.eigenvalues i * (-C) := by
            rw [← Finset.sum_mul, heig_sum, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
            have hlo := hlower (fun p => (hρ.isHermitian.eigenvectorBasis i).ofLp p)
            rw [hunit i, mul_one] at hlo
            exact mul_le_mul_of_nonneg_left hlo (heig_nn i)
  · calc
      _ ≤ ∑ i : ι, hρ.isHermitian.eigenvalues i * C := Finset.sum_le_sum fun i _ => by
            have hup := hupper (fun p => (hρ.isHermitian.eigenvectorBasis i).ofLp p)
            rw [hunit i, mul_one] at hup
            exact mul_le_mul_of_nonneg_left hup (heig_nn i)
      _ = C := by rw [← Finset.sum_mul, heig_sum, one_mul]

/-- **Observation 2** (Ghosh et al., §III.B, Eqs. (6)–(7)):
1. For every sharpness `lam ∈ [0, 1]`, every bipartite density matrix `ρ`, and all four
   CHSH operators `k : Fin 4`, `|(Tr(ρ * S_k)).re| ≤ 2√2 lam²` (attained at `|Φ⁺⟩` for `k = 0`).
2. Whenever `1 / √2 < lam` and `2√2 * lam² ≤ 2` (i.e. `lam ∈ (1/√2, 2^{-1/4}]`, e.g. `lam = 3/4`),
   BOTH Alice's and Bob's POVMs are incompatible, yet NO shared state `ρ` violates any of the
   four CHSH inequalities. -/
theorem observation_2_povm_bound {lam : ℝ} (_hlam0 : 0 ≤ lam)
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) (k : Fin 4) :
    |(Matrix.trace (ρ * obs2ChshOp lam k)).re| ≤ 2 * Real.sqrt 2 * lam ^ 2 := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hscale : (lam : ℂ) * ((2 * (lam / Real.sqrt 2) : ℝ) : ℂ) =
      ((Real.sqrt 2 * lam ^ 2 : ℝ) : ℂ) := by
    have : lam * (2 * (lam / Real.sqrt 2)) = Real.sqrt 2 * lam ^ 2 := by
      field_simp [hs2_pos.ne']; nlinarith [hs2]
    exact_mod_cast this
  -- Rewrite each of the 4 CHSH operators as (√2 lam²) • M_k
  let M : Fin 4 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
    | ⟨0, _⟩ => Matrix.kroneckerMap (· * ·) pauliZ pauliZ + Matrix.kroneckerMap (· * ·) pauliX pauliX
    | ⟨1, _⟩ => Matrix.kroneckerMap (· * ·) pauliX pauliZ + Matrix.kroneckerMap (· * ·) pauliZ pauliX
    | ⟨2, _⟩ => Matrix.kroneckerMap (· * ·) pauliZ pauliZ - Matrix.kroneckerMap (· * ·) pauliX pauliX
    | ⟨3, _⟩ => Matrix.kroneckerMap (· * ·) pauliX pauliZ - Matrix.kroneckerMap (· * ·) pauliZ pauliX
  have hS_eq : obs2ChshOp lam k = ((Real.sqrt 2 * lam ^ 2 : ℝ) : ℂ) • M k := by
    have hA0 : obs2Alice0 lam 1 - obs2Alice0 lam (-1) = (lam : ℂ) • pauliZ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [obs2Alice0, pauliZ, Matrix.of_apply] <;> ring
    have hA1 : obs2Alice1 lam 1 - obs2Alice1 lam (-1) = (lam : ℂ) • pauliX := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [obs2Alice1, pauliX, Matrix.of_apply] <;> ring
    have hB0 : obs2Bob0 lam 1 - obs2Bob0 lam (-1) =
        ((lam / Real.sqrt 2 : ℝ) : ℂ) • (pauliZ + pauliX) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [obs2Bob0, pauliZ, pauliX, Matrix.of_apply] <;> ring
    have hB1 : obs2Bob1 lam 1 - obs2Bob1 lam (-1) =
        ((lam / Real.sqrt 2 : ℝ) : ℂ) • (pauliZ - pauliX) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [obs2Bob1, pauliZ, pauliX, Matrix.of_apply] <;> ring
    have hBsum : (obs2Bob0 lam 1 - obs2Bob0 lam (-1)) + (obs2Bob1 lam 1 - obs2Bob1 lam (-1)) =
        ((2 * (lam / Real.sqrt 2) : ℝ) : ℂ) • pauliZ := by
      rw [hB0, hB1]; ext i j; simp; ring
    have hBdiff : (obs2Bob0 lam 1 - obs2Bob0 lam (-1)) - (obs2Bob1 lam 1 - obs2Bob1 lam (-1)) =
        ((2 * (lam / Real.sqrt 2) : ℝ) : ℂ) • pauliX := by
      rw [hB0, hB1]; ext i j; simp; ring
    have hBdiff' : (obs2Bob1 lam 1 - obs2Bob1 lam (-1)) - (obs2Bob0 lam 1 - obs2Bob0 lam (-1)) =
        -((2 * (lam / Real.sqrt 2) : ℝ) : ℂ) • pauliX := by
      rw [hB0, hB1]; ext i j; simp; ring
    have hBsum' : (obs2Bob1 lam 1 - obs2Bob1 lam (-1)) + (obs2Bob0 lam 1 - obs2Bob0 lam (-1)) =
        ((2 * (lam / Real.sqrt 2) : ℝ) : ℂ) • pauliZ := by
      rw [add_comm, hBsum]
    have h2l : (lam : ℂ) * ((2 * (lam / Real.sqrt 2) : ℝ) : ℂ) =
        ((Real.sqrt 2 * lam ^ 2 : ℝ) : ℂ) := hscale
    fin_cases k <;>
      · ext ⟨i, j⟩ ⟨p, q⟩
        simp only [obs2ChshOp, chshOp, hA0, hA1, hBsum, hBdiff, hBsum', hBdiff', M,
          Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.kroneckerMap_apply, smul_eq_mul]
        rw [← h2l]; ring
  -- Actually let's check M_k quadratic form bounds directly: -2 ‖v‖² ≤ ⟨v | M_k | v⟩ ≤ 2 ‖v‖²
  have hM_bound : ∀ v : Fin 2 × Fin 2 → ℂ,
      -2 * ∑ p : Fin 2 × Fin 2, Complex.normSq (v p) ≤ (star v ⬝ᵥ (M k *ᵥ v)).re ∧
      (star v ⬝ᵥ (M k *ᵥ v)).re ≤ 2 * ∑ p : Fin 2 × Fin 2, Complex.normSq (v p) := by
    intro v
    set v00 := v (0, 0); set v01 := v (0, 1); set v10 := v (1, 0); set v11 := v (1, 1)
    have hnorm : ∑ p : Fin 2 × Fin 2, Complex.normSq (v p) =
        Complex.normSq v00 + Complex.normSq v01 + Complex.normSq v10 + Complex.normSq v11 := by
      rw [Fintype.sum_prod_type]
      simp [Fin.sum_univ_two, v00, v01, v10, v11]; ring
    rw [hnorm]
    have hre_cross : ∀ x y : ℂ,
        Complex.normSq (x - y) = Complex.normSq x + Complex.normSq y - 2 * (star x * y).re := by
      intro x y
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have hre_add : ∀ x y : ℂ,
        Complex.normSq (x + y) = Complex.normSq x + Complex.normSq y + 2 * (star x * y).re := by
      intro x y
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    fin_cases k
    · have hq : (star v ⬝ᵥ (M 0 *ᵥ v)).re =
          Complex.normSq (v00 + v11) - Complex.normSq (v01 - v10) := by
        simp [M, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, pauliZ,
          pauliX, v00, v01, v10, v11, hre_add, hre_cross, Complex.mul_re, Complex.normSq_apply]
        ring
      rw [hq]
      constructor <;>
        nlinarith [Complex.normSq_nonneg (v00 - v11), Complex.normSq_nonneg (v00 + v11),
          Complex.normSq_nonneg (v01 - v10), Complex.normSq_nonneg (v01 + v10),
          hre_add v00 v11, hre_cross v00 v11, hre_add v01 v10, hre_cross v01 v10]
    · have hq : (star v ⬝ᵥ (M 1 *ᵥ v)).re =
          2 * (star v00 * v01).re + 2 * (star v00 * v10).re -
          2 * (star v11 * v10).re - 2 * (star v11 * v01).re := by
        simp [M, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, pauliZ,
          pauliX, v00, v01, v10, v11, Complex.mul_re]
        ring
      rw [hq]
      constructor
      · nlinarith [Complex.normSq_nonneg (v00 + v01), Complex.normSq_nonneg (v00 + v10),
          Complex.normSq_nonneg (v11 - v10), Complex.normSq_nonneg (v11 - v01),
          hre_add v00 v01, hre_add v00 v10, hre_cross v11 v10, hre_cross v11 v01]
      · nlinarith [Complex.normSq_nonneg (v00 - v01), Complex.normSq_nonneg (v00 - v10),
          Complex.normSq_nonneg (v11 + v10), Complex.normSq_nonneg (v11 + v01),
          hre_cross v00 v01, hre_cross v00 v10, hre_add v11 v10, hre_add v11 v01]
    · have hq : (star v ⬝ᵥ (M 2 *ᵥ v)).re =
          Complex.normSq (v00 - v11) - Complex.normSq (v01 + v10) := by
        simp [M, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, pauliZ,
          pauliX, v00, v01, v10, v11, hre_add, hre_cross, Complex.mul_re, Complex.normSq_apply]
        ring
      rw [hq]
      constructor <;>
        nlinarith [Complex.normSq_nonneg (v00 - v11), Complex.normSq_nonneg (v00 + v11),
          Complex.normSq_nonneg (v01 - v10), Complex.normSq_nonneg (v01 + v10),
          hre_add v00 v11, hre_cross v00 v11, hre_add v01 v10, hre_cross v01 v10]
    · have hq : (star v ⬝ᵥ (M 3 *ᵥ v)).re =
          -2 * (star v00 * v01).re + 2 * (star v00 * v10).re +
          2 * (star v11 * v10).re - 2 * (star v11 * v01).re := by
        simp [M, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, pauliZ,
          pauliX, v00, v01, v10, v11, Complex.mul_re]
        ring
      rw [hq]
      constructor
      · nlinarith [Complex.normSq_nonneg (v00 - v01), Complex.normSq_nonneg (v00 + v10),
          Complex.normSq_nonneg (v11 + v10), Complex.normSq_nonneg (v11 - v01),
          hre_cross v00 v01, hre_add v00 v10, hre_add v11 v10, hre_cross v11 v01]
      · nlinarith [Complex.normSq_nonneg (v00 + v01), Complex.normSq_nonneg (v00 - v10),
          Complex.normSq_nonneg (v11 - v10), Complex.normSq_nonneg (v11 + v01),
          hre_add v00 v01, hre_cross v00 v10, hre_cross v11 v10, hre_add v11 v01]
  rw [hS_eq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, abs_mul, abs_of_nonneg (by positivity)]
  have htrM := trace_mul_hermitian_bound hρ htr (by norm_num : (0 : ℝ) ≤ 2)
    (fun v => (hM_bound v).2) (fun v => (hM_bound v).1)
  have hnn : 0 ≤ Real.sqrt 2 * lam ^ 2 := by positivity
  nlinarith

/-- Complete Observation 2 witness (e.g., at `lam = 3 / 4 ∈ (1/√2, 2^{-1/4}]`):
both Alice's and Bob's POVMs are incompatible, yet no bipartite state violates any of the
four CHSH inequalities. -/
theorem observation_2_incompatible_no_violation :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧
      ¬ IsJointlyMeasurable (obs2Alice0 lam 1) (obs2Alice0 lam (-1))
          (obs2Alice1 lam 1) (obs2Alice1 lam (-1)) ∧
      ¬ IsJointlyMeasurable (obs2Bob0 lam 1) (obs2Bob0 lam (-1))
          (obs2Bob1 lam 1) (obs2Bob1 lam (-1)) ∧
      ∀ (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
        ρ.PosSemidef → Matrix.trace ρ = 1 → ∀ k : Fin 4,
          |(Matrix.trace (ρ * obs2ChshOp lam k)).re| ≤ 2 := by
  refine ⟨3 / 4, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · apply obs2Alice_incompatible
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have : (4 / 3 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  · apply obs2Bob_incompatible
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have : (4 / 3 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  · intro ρ hρ htr k
    have hle := observation_2_povm_bound (by norm_num : (0 : ℝ) ≤ 3 / 4) hρ htr k
    have hs2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith

/-! ### Section 3: Observation 3, Corollaries 1 & 2 — Fixed-entanglement & incompatibility CHSH max -/

/-- The canonical pure two-qubit state `|ψ(E)⟩ = √E |00⟩ + √(1 - E) |11⟩` (Eq. (8)). -/
noncomputable def pureTwoQubit (E : ℝ) : Fin 2 × Fin 2 → ℂ := fun p =>
  if p = (0, 0) then (Real.sqrt E : ℂ)
  else if p = (1, 1) then (Real.sqrt (1 - E) : ℂ)
  else 0

/-- Entanglement parameter `X(E) = 1 - 2√(E(1 - E))` used in Observations 3 and 4. -/
noncomputable def entParamX (E : ℝ) : ℝ := 1 - 2 * Real.sqrt (E * (1 - E))

/-- The maximal CHSH function `F₁(X, Δ) = (2 - X)√(1 + Δ) + X√(1 - Δ)` (Eq. (16)). -/
noncomputable def F1 (X Δ : ℝ) : ℝ :=
  (2 - X) * Real.sqrt (1 + Δ) + X * Real.sqrt (1 - Δ)

/-- Pauli observable `a · σ` for `a : Fin 3 → ℝ`. -/
def pauliVec (a : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (a 0 : ℂ) • pauliX + (a 1 : ℂ) • pauliY + (a 2 : ℂ) • pauliZ

/-- Standard Pauli basis `σ_0 = σ_x, σ_1 = σ_y, σ_2 = σ_z`. -/
def pauliBasis : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => pauliX
  | ⟨1, _⟩ => pauliY
  | ⟨2, _⟩ => pauliZ

/-- Bloch rotation matrix `R(U)_{i j} = (1/2) Re Tr(σ_i U σ_j Uᴴ)` induced by `U ∈ U(2)`. -/
noncomputable def blochRot (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ((1 / 2 : ℝ) * (Matrix.trace (pauliBasis i * U * pauliBasis j * Uᴴ)).re)

/-- Real `2×2` rotation unitary `R_y(α) = [[cos(α/2), -sin(α/2)], [sin(α/2), cos(α/2)]]`. -/
noncomputable def rotYUnitary (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (α / 2) : ℂ), -(Real.sin (α / 2) : ℂ);
     (Real.sin (α / 2) : ℂ), (Real.cos (α / 2) : ℂ)]

/-- Canonical projective measurement observables of Observation 3 (§IV.A, p. 5):
`a₀ = ẑ`, `a₁ = cos φ ẑ + sin φ x̂`, `b₀ = cos(θ/2) ẑ + sin(θ/2) x̂`,
`b₁ = cos(θ/2) ẑ - sin(θ/2) x̂`. -/
noncomputable def obs3ChshOp (θ φ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  chshOp
    (pauliVec ![0, 0, 1])
    (pauliVec ![Real.sin φ, 0, Real.cos φ])
    (pauliVec ![Real.sin (θ / 2), 0, Real.cos (θ / 2)])
    (pauliVec ![-Real.sin (θ / 2), 0, Real.cos (θ / 2)])

private theorem traceless_hermitian_pauli_decomp
    (X : Matrix (Fin 2) (Fin 2) ℂ) (hXh : X.IsHermitian) (hXt : Matrix.trace X = 0) :
    X = ∑ i : Fin 3,
      (((1 / 2 : ℝ) * (Matrix.trace (pauliBasis i * X)).re : ℝ) : ℂ) • pauliBasis i := by
  have h00 : (X 0 0).im = 0 := by
    have h := congrArg (fun M => (M 0 0).im) hXh.eq
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith
  have h11 : X 1 1 = -X 0 0 := by
    have h : X 0 0 + X 1 1 = 0 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hXt
    linear_combination h
  have h10 : X 1 0 = star (X 0 1) := by
    have h := congrArg (fun M => M 1 0) hXh.eq
    simpa [Matrix.conjTranspose_apply] using h.symm
  ext a b
  fin_cases a <;> fin_cases b <;>
    · apply Complex.ext <;>
        simp [Fin.sum_univ_three, pauliBasis, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.diag,
          Fin.sum_univ_two, Matrix.mul_apply, h11, h10, h00, Complex.mul_re, Complex.mul_im] <;>
        ring

private theorem blochRot_orthogonal {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : Uᴴ * U = 1) :
    (blochRot U)ᵀ * blochRot U = 1 := by
  -- Use Hilbert-Schmidt inner product of Pauli matrices: Tr((U σ_j Uᴴ)ᴴ (U σ_k Uᴴ)) = Tr(σ_j σ_k) = 2 δ_{j,k}
  -- and completeness of {I, σ_x, σ_y, σ_z}/√2 on 2×2 Hermitian traceless matrices!
  have htrace_zero : ∀ j : Fin 3, Matrix.trace (U * pauliBasis j * Uᴴ) = 0 := by
    intro j
    rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul]
    fin_cases j <;> simp [pauliBasis, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.diag,
      Fin.sum_univ_two, Matrix.of_apply]
  have hherm : ∀ j : Fin 3, (U * pauliBasis j * Uᴴ).IsHermitian := by
    intro j
    have hP : (pauliBasis j).IsHermitian := by
      fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
        simp [pauliBasis, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply, Matrix.of_apply]
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hP.eq, Matrix.mul_assoc]
  have htr_pauli : ∀ i k : Fin 3, Matrix.trace (pauliBasis i * pauliBasis k) =
      if i = k then 2 else 0 := by
    intro i k
    fin_cases i <;> fin_cases k <;>
      simp [pauliBasis, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
        Matrix.mul_apply, Matrix.of_apply] <;> norm_num
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, blochRot]
  have h1 : Matrix.trace ((U * pauliBasis j * Uᴴ) * (U * pauliBasis k * Uᴴ)) =
      if j = k then 2 else 0 := by
    have hsimp : (U * pauliBasis j * Uᴴ) * (U * pauliBasis k * Uᴴ) =
        U * (pauliBasis j * pauliBasis k) * Uᴴ := by
      calc
        (U * pauliBasis j * Uᴴ) * (U * pauliBasis k * Uᴴ)
          = U * pauliBasis j * (Uᴴ * U) * pauliBasis k * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (pauliBasis j * pauliBasis k) * Uᴴ := by rw [hU]; simp only [Matrix.mul_assoc, Matrix.mul_one]
    rw [hsimp, Matrix.trace_mul_cycle, hU, Matrix.one_mul, htr_pauli]
  have h2 : Matrix.trace ((U * pauliBasis j * Uᴴ) * (U * pauliBasis k * Uᴴ)) =
      2 * ∑ i : Fin 3, (((1 / 2 : ℝ) * (Matrix.trace (pauliBasis i * U * pauliBasis j * Uᴴ)).re : ℝ) : ℂ) *
        (((1 / 2 : ℝ) * (Matrix.trace (pauliBasis i * U * pauliBasis k * Uᴴ)).re : ℝ) : ℂ) := by
    conv_lhs =>
      rw [traceless_hermitian_pauli_decomp (U * pauliBasis j * Uᴴ) (hherm j) (htrace_zero j),
        traceless_hermitian_pauli_decomp (U * pauliBasis k * Uᴴ) (hherm k) (htrace_zero k)]
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, htr_pauli, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.mul_assoc]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hre := congrArg Complex.re (h1.symm.trans h2)
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at hre
  by_cases hjk : j = k
  · subst hjk
    simp only [ite_true, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hre ⊢
    linarith
  · simp only [hjk, ite_false, Complex.zero_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero] at hre ⊢
    linarith

private theorem unitary_pauli_expectation {E : ℝ} (hE0 : 0 ≤ E) (hE1 : E ≤ 1)
    {U₁ U₂ : Matrix (Fin 2) (Fin 2) ℂ} (hU₁ : U₁ᴴ * U₁ = 1) (hU₂ : U₂ᴴ * U₂ = 1)
    (a b : Fin 3 → ℝ) :
    let ψU := Matrix.kroneckerMap (· * ·) U₁ U₂ *ᵥ pureTwoQubit E
    let c := 2 * Real.sqrt (E * (1 - E))
    let p := (blochRot U₁)ᵀ *ᵥ a
    let q := (blochRot U₂)ᵀ *ᵥ b
    (star ψU ⬝ᵥ (Matrix.kroneckerMap (· * ·) (pauliVec a) (pauliVec b) *ᵥ ψU)).re =
      c * (p 0 * q 0 - p 1 * q 1) + p 2 * q 2 := by
  intro ψU c p q
  -- First prove Uᴴ (pauliVec a) U = pauliVec ((blochRot U)ᵀ *ᵥ a)
  have hconj_pauli : ∀ {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : Uᴴ * U = 1) (v : Fin 3 → ℝ),
      Uᴴ * pauliVec v * U = pauliVec ((blochRot U)ᵀ *ᵥ v) := by
    intro U hU v
    have hU_right : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
    have hbasis : ∀ i : Fin 3, Uᴴ * pauliBasis i * U =
        ∑ j : Fin 3, (blochRot U i j : ℂ) • pauliBasis j := by
      intro i
      have hXh : (Uᴴ * pauliBasis i * U).IsHermitian := by
        have hP : (pauliBasis i).IsHermitian := by
          fin_cases i <;> ext x y <;> fin_cases x <;> fin_cases y <;>
            simp [pauliBasis, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply, Matrix.of_apply]
        simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          hP.eq, Matrix.mul_assoc]
      have hXt : Matrix.trace (Uᴴ * pauliBasis i * U) = 0 := by
        rw [Matrix.trace_mul_cycle, hU_right, Matrix.one_mul]
        fin_cases i <;> simp [pauliBasis, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.diag,
          Fin.sum_univ_two, Matrix.of_apply]
      have hcoef : ∀ j : Fin 3,
          (Matrix.trace (pauliBasis j * (Uᴴ * pauliBasis i * U))).re =
          (Matrix.trace (pauliBasis i * U * pauliBasis j * Uᴴ)).re := by
        intro j
        have htr : Matrix.trace (pauliBasis j * (Uᴴ * pauliBasis i * U)) =
            Matrix.trace (pauliBasis i * U * pauliBasis j * Uᴴ) := by
          calc
            Matrix.trace (pauliBasis j * (Uᴴ * pauliBasis i * U))
              = Matrix.trace ((pauliBasis j * Uᴴ) * (pauliBasis i * U)) := by
                  simp only [Matrix.mul_assoc]
            _ = Matrix.trace ((pauliBasis i * U) * (pauliBasis j * Uᴴ)) :=
                  Matrix.trace_mul_comm _ _
            _ = Matrix.trace (pauliBasis i * U * pauliBasis j * Uᴴ) := by
                  simp only [Matrix.mul_assoc]
        rw [htr]
      rw [traceless_hermitian_pauli_decomp (Uᴴ * pauliBasis i * U) hXh hXt]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [blochRot, hcoef j]
    have hv_sum : pauliVec v = ∑ i : Fin 3, (v i : ℂ) • pauliBasis i := by
      simp [pauliVec, Fin.sum_univ_three, pauliBasis]
    rw [hv_sum, Matrix.mul_sum, Matrix.sum_mul]
    have hterm : ∀ i : Fin 3, Uᴴ * ((v i : ℂ) • pauliBasis i) * U =
        ∑ j : Fin 3, ((v i * blochRot U i j : ℝ) : ℂ) • pauliBasis j := by
      intro i
      rw [Matrix.mul_smul, Matrix.smul_mul, hbasis i, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [smul_smul, Complex.ofReal_mul]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    simp only [pauliVec, Fin.sum_univ_three, pauliBasis, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, ← Finset.sum_smul]
    congr 1 <;> [congr 1; skip] <;>
      · push_cast; simp [mul_comm]
  -- Now transfer U₁ ⊗ U₂ onto the observables and evaluate directly on pureTwoQubit E!
  have hquad : star ψU ⬝ᵥ (Matrix.kroneckerMap (· * ·) (pauliVec a) (pauliVec b) *ᵥ ψU) =
      star (pureTwoQubit E) ⬝ᵥ
        (Matrix.kroneckerMap (· * ·) (pauliVec p) (pauliVec q) *ᵥ pureTwoQubit E) := by
    have hleft : star ψU ⬝ᵥ (Matrix.kroneckerMap (· * ·) (pauliVec a) (pauliVec b) *ᵥ ψU) =
        star (pureTwoQubit E) ⬝ᵥ
          (((Matrix.kroneckerMap (· * ·) U₁ U₂)ᴴ *
            Matrix.kroneckerMap (· * ·) (pauliVec a) (pauliVec b) *
            Matrix.kroneckerMap (· * ·) U₁ U₂) *ᵥ pureTwoQubit E) := by
      have hadj : ∀ (W X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (v : Fin 2 × Fin 2 → ℂ),
          star (W *ᵥ v) ⬝ᵥ (X *ᵥ (W *ᵥ v)) = star v ⬝ᵥ ((Wᴴ * X * W) *ᵥ v) := by
        intro W X v
        have hstep1 : star (W *ᵥ v) ⬝ᵥ (X *ᵥ (W *ᵥ v)) =
            star v ⬝ᵥ (Wᴴ *ᵥ (X *ᵥ (W *ᵥ v))) := by
          calc
            star (W *ᵥ v) ⬝ᵥ (X *ᵥ (W *ᵥ v))
              = ∑ r, (∑ s, star (v s) * star (W r s)) * (X *ᵥ (W *ᵥ v)) r := by
                  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul, mul_comm]
            _ = ∑ r, ∑ s, star (v s) * star (W r s) * (X *ᵥ (W *ᵥ v)) r := by
                  refine Finset.sum_congr rfl fun r _ => Finset.sum_mul _ _ _
            _ = ∑ s, ∑ r, star (v s) * star (W r s) * (X *ᵥ (W *ᵥ v)) r := Finset.sum_comm
            _ = star v ⬝ᵥ (Wᴴ *ᵥ (X *ᵥ (W *ᵥ v))) := by
                  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
                    Finset.mul_sum]
                  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ =>
                    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ =>
                      mul_assoc _ _ _
        rw [hstep1, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      exact hadj _ _ _
    have hkron_conj : (Matrix.kroneckerMap (· * ·) U₁ U₂)ᴴ =
        Matrix.kroneckerMap (· * ·) U₁ᴴ U₂ᴴ := by
      ext ⟨i, j⟩ ⟨k, l⟩
      simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul, mul_comm]
    rw [hleft, hkron_conj, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      hconj_pauli hU₁ a, hconj_pauli hU₂ b]
  rw [hquad]
  have hsE : Real.sqrt E * Real.sqrt E = E := Real.mul_self_sqrt hE0
  have hs1E : Real.sqrt (1 - E) * Real.sqrt (1 - E) = 1 - E := Real.mul_self_sqrt (by linarith)
  have hsProd : Real.sqrt E * Real.sqrt (1 - E) = Real.sqrt (E * (1 - E)) :=
    (Real.sqrt_mul hE0 (1 - E)).symm
  have hpure_quad : ∀ (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      star (pureTwoQubit E) ⬝ᵥ (M *ᵥ pureTwoQubit E) =
        (E : ℂ) * M (0, 0) (0, 0) +
        (Real.sqrt (E * (1 - E)) : ℂ) * (M (0, 0) (1, 1) + M (1, 1) (0, 0)) +
        ((1 - E : ℝ) : ℂ) * M (1, 1) (1, 1) := by
    intro M
    simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, pureTwoQubit]
    have hE_c : (Real.sqrt E : ℂ) * (Real.sqrt E : ℂ) = (E : ℂ) := by exact_mod_cast hsE
    have h1E_c : (Real.sqrt (1 - E) : ℂ) * (Real.sqrt (1 - E) : ℂ) = 1 - (E : ℂ) := by
      have h : (Real.sqrt (1 - E) : ℂ) * (Real.sqrt (1 - E) : ℂ) = ((1 - E : ℝ) : ℂ) := by
        exact_mod_cast hs1E
      simpa only [Complex.ofReal_sub, Complex.ofReal_one] using h
    have hP_c : (Real.sqrt E : ℂ) * (Real.sqrt (1 - E) : ℂ) = (Real.sqrt (E * (1 - E)) : ℂ) := by
      exact_mod_cast hsProd
    linear_combination M (0, 0) (0, 0) * hE_c + M (1, 1) (1, 1) * h1E_c +
      (M (0, 0) (1, 1) + M (1, 1) (0, 0)) * hP_c
  rw [hpure_quad]
  simp [Matrix.kroneckerMap_apply, pauliVec, pauliX, pauliY, pauliZ, c, Complex.mul_re]
  ring

private theorem rank2_chsh_svd_bound {s₁ s₂ c : ℝ} (hs1 : s₂ ≤ s₁) (hs2 : 0 ≤ s₂)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {p₁ p₂ q₁ q₂ : Fin 3 → ℝ}
    (hp1 : p₁ ⬝ᵥ p₁ = 1) (hp2 : p₂ ⬝ᵥ p₂ = 1) (hp12 : p₁ ⬝ᵥ p₂ = 0)
    (hq1 : q₁ ⬝ᵥ q₁ = 1) (hq2 : q₂ ⬝ᵥ q₂ = 1) (hq12 : q₁ ⬝ᵥ q₂ = 0) :
    |s₁ * (c * (p₁ 0 * q₁ 0 - p₁ 1 * q₁ 1) + p₁ 2 * q₁ 2) +
     s₂ * (c * (p₂ 0 * q₂ 0 - p₂ 1 * q₂ 1) + p₂ 2 * q₂ 2)| ≤ s₁ + c * s₂ := by
  -- Use T = c • diag(1, -1, 1) + (1 - c) • e₃ e₃ᵀ!
  have hD : ∀ (u v : Fin 3 → ℝ), u ⬝ᵥ u = 1 → v ⬝ᵥ v = 1 →
      |u 0 * v 0 - u 1 * v 1 + u 2 * v 2| ≤ 1 := by
    intro u v hu hv
    simp only [dotProduct, Fin.sum_univ_three] at hu hv
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (u 0 + v 0), sq_nonneg (u 1 - v 1), sq_nonneg (u 2 + v 2)]
    · nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 + v 1), sq_nonneg (u 2 - v 2)]
  -- Orthonormal pair in ℝ³ satisfies (p₁ 2)² + (p₂ 2)² ≤ 1 (Bessel's inequality!)
  have hbessel : ∀ (u v : Fin 3 → ℝ), u ⬝ᵥ u = 1 → v ⬝ᵥ v = 1 → u ⬝ᵥ v = 0 →
      (u 2) ^ 2 + (v 2) ^ 2 ≤ 1 := by
    intro u v hu hv huv
    -- ‖e₃ - (u 2) u - (v 2) v‖² = 1 - (u 2)² - (v 2)² ≥ 0
    have h0 := sq_nonneg (-(u 2) * u 0 - (v 2) * v 0)
    have h1 := sq_nonneg (-(u 2) * u 1 - (v 2) * v 1)
    have h2 := sq_nonneg (1 - (u 2) * u 2 - (v 2) * v 2)
    simp only [dotProduct, Fin.sum_univ_three] at hu hv huv
    have hexp : (-(u 2) * u 0 - (v 2) * v 0) ^ 2 + (-(u 2) * u 1 - (v 2) * v 1) ^ 2 +
        (1 - (u 2) * u 2 - (v 2) * v 2) ^ 2 =
        1 - (u 2) ^ 2 - (v 2) ^ 2 +
        (u 2) ^ 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 - 1) +
        (v 2) ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - 1) +
        2 * u 2 * v 2 * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) := by ring
    have hu' : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by linarith
    have hv' : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by linarith
    rw [hu', hv', huv] at hexp
    nlinarith
  have hD1 := hD p₁ q₁ hp1 hq1
  have hD2 := hD p₂ q₂ hp2 hq2
  have hpz := hbessel p₁ p₂ hp1 hp2 hp12
  have hqz := hbessel q₁ q₂ hq1 hq2 hq12
  have hzz : |p₁ 2 * q₁ 2| + |p₂ 2 * q₂ 2| ≤ 1 := by
    have h1 : |p₁ 2 * q₁ 2| ≤ ((p₁ 2) ^ 2 + (q₁ 2) ^ 2) / 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|p₁ 2| - |q₁ 2|), sq_abs (p₁ 2), sq_abs (q₁ 2)]
    have h2 : |p₂ 2 * q₂ 2| ≤ ((p₂ 2) ^ 2 + (q₂ 2) ^ 2) / 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|p₂ 2| - |q₂ 2|), sq_abs (p₂ 2), sq_abs (q₂ 2)]
    linarith
  have hsplit : s₁ * (c * (p₁ 0 * q₁ 0 - p₁ 1 * q₁ 1) + p₁ 2 * q₁ 2) +
      s₂ * (c * (p₂ 0 * q₂ 0 - p₂ 1 * q₂ 1) + p₂ 2 * q₂ 2) =
      c * (s₁ * (p₁ 0 * q₁ 0 - p₁ 1 * q₁ 1 + p₁ 2 * q₁ 2) +
           s₂ * (p₂ 0 * q₂ 0 - p₂ 1 * q₂ 1 + p₂ 2 * q₂ 2)) +
      (1 - c) * (s₁ * (p₁ 2 * q₁ 2) + s₂ * (p₂ 2 * q₂ 2)) := by ring
  rw [hsplit]
  have hA : |s₁ * (p₁ 0 * q₁ 0 - p₁ 1 * q₁ 1 + p₁ 2 * q₁ 2) +
      s₂ * (p₂ 0 * q₂ 0 - p₂ 1 * q₂ 1 + p₂ 2 * q₂ 2)| ≤ s₁ + s₂ := by
    calc
      _ ≤ |s₁ * (p₁ 0 * q₁ 0 - p₁ 1 * q₁ 1 + p₁ 2 * q₁ 2)| +
          |s₂ * (p₂ 0 * q₂ 0 - p₂ 1 * q₂ 1 + p₂ 2 * q₂ 2)| := abs_add_le _ _
      _ = s₁ * |p₁ 0 * q₁ 0 - p₁ 1 * q₁ 1 + p₁ 2 * q₁ 2| +
          s₂ * |p₂ 0 * q₂ 0 - p₂ 1 * q₂ 1 + p₂ 2 * q₂ 2| := by
            rw [abs_mul s₁, abs_mul s₂, abs_of_nonneg (by linarith), abs_of_nonneg hs2]
      _ ≤ s₁ * 1 + s₂ * 1 := by nlinarith
      _ = s₁ + s₂ := by ring
  have hB : |s₁ * (p₁ 2 * q₁ 2) + s₂ * (p₂ 2 * q₂ 2)| ≤ s₁ := by
    calc
      _ ≤ |s₁ * (p₁ 2 * q₁ 2)| + |s₂ * (p₂ 2 * q₂ 2)| := abs_add_le _ _
      _ = s₁ * |p₁ 2 * q₁ 2| + s₂ * |p₂ 2 * q₂ 2| := by
            rw [abs_mul s₁, abs_mul s₂, abs_of_nonneg (by linarith), abs_of_nonneg hs2]
      _ ≤ s₁ * |p₁ 2 * q₁ 2| + s₁ * |p₂ 2 * q₂ 2| := by
            nlinarith [abs_nonneg (p₂ 2 * q₂ 2)]
      _ = s₁ * (|p₁ 2 * q₁ 2| + |p₂ 2 * q₂ 2|) := by ring
      _ ≤ s₁ * 1 := by nlinarith
      _ = s₁ := mul_one _
  calc
    |c * (s₁ * (p₁ 0 * q₁ 0 - p₁ 1 * q₁ 1 + p₁ 2 * q₁ 2) +
          s₂ * (p₂ 0 * q₂ 0 - p₂ 1 * q₂ 1 + p₂ 2 * q₂ 2)) +
     (1 - c) * (s₁ * (p₁ 2 * q₁ 2) + s₂ * (p₂ 2 * q₂ 2))|
      ≤ |c * (s₁ * (p₁ 0 * q₁ 0 - p₁ 1 * q₁ 1 + p₁ 2 * q₁ 2) +
              s₂ * (p₂ 0 * q₂ 0 - p₂ 1 * q₂ 1 + p₂ 2 * q₂ 2))| +
        |(1 - c) * (s₁ * (p₁ 2 * q₁ 2) + s₂ * (p₂ 2 * q₂ 2))| := abs_add_le _ _
    _ = c * |s₁ * (p₁ 0 * q₁ 0 - p₁ 1 * q₁ 1 + p₁ 2 * q₁ 2) +
             s₂ * (p₂ 0 * q₂ 0 - p₂ 1 * q₂ 1 + p₂ 2 * q₂ 2)| +
        (1 - c) * |s₁ * (p₁ 2 * q₁ 2) + s₂ * (p₂ 2 * q₂ 2)| := by
          rw [abs_mul c, abs_mul (1 - c), abs_of_nonneg hc0,
            abs_of_nonneg (show 0 ≤ 1 - c by linarith)]
    _ ≤ c * (s₁ + s₂) + (1 - c) * s₁ := by nlinarith
    _ = s₁ + c * s₂ := by ring

private theorem rotYUnitary_unitary (α : ℝ) : (rotYUnitary α)ᴴ * rotYUnitary α = 1 := by
  have h1 : Real.cos (α / 2) ^ 2 + Real.sin (α / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (α / 2)
  ext i j
  fin_cases i <;> fin_cases j <;>
    · apply Complex.ext <;>
        (simp [rotYUnitary, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im,
          -Complex.ofReal_cos, -Complex.ofReal_sin]; try nlinarith [h1])

private theorem blochRot_rotY (α : ℝ) :
    blochRot (rotYUnitary α) =
      !![Real.cos α, 0, Real.sin α;
         0, 1, 0;
         -Real.sin α, 0, Real.cos α] := by
  have hcos : Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2 = Real.cos α := by
    have h := Real.cos_two_mul (α / 2)
    have h2 : 2 * (α / 2) = α := by ring
    rw [h2] at h
    nlinarith [Real.cos_sq_add_sin_sq (α / 2)]
  have hsin : 2 * Real.sin (α / 2) * Real.cos (α / 2) = Real.sin α := by
    have h := Real.sin_two_mul (α / 2)
    have h2 : 2 * (α / 2) = α := by ring
    rw [h2] at h
    linarith
  have h1 : Real.cos (α / 2) ^ 2 + Real.sin (α / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (α / 2)
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp [blochRot, rotYUnitary, pauliBasis, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.diag,
        Fin.sum_univ_two, Matrix.mul_apply, Complex.mul_re, -Complex.ofReal_cos,
        -Complex.ofReal_sin]
      try nlinarith [hcos, hsin, h1]

private theorem blochRot_one : blochRot (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  have h := blochRot_rotY 0
  have hr0 : rotYUnitary 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rotYUnitary, Matrix.of_apply]
  rw [hr0, Real.cos_zero, Real.sin_zero, neg_zero] at h
  rw [h]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply]

private theorem exists_angle_cos_sin {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ α : ℝ, Real.cos α = x ∧ Real.sin α = y := by
  have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y]
  by_cases hy : 0 ≤ y
  · refine ⟨Real.arccos x, Real.cos_arccos hx1 hx2, ?_⟩
    rw [Real.sin_arccos]
    have : 1 - x ^ 2 = y ^ 2 := by linarith
    rw [this, Real.sqrt_sq hy]
  · push Not at hy
    refine ⟨-Real.arccos x, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos hx1 hx2]
    · rw [Real.sin_neg, Real.sin_arccos]
      have : 1 - x ^ 2 = (-y) ^ 2 := by linarith
      rw [this, Real.sqrt_sq (by linarith)]
      ring

private theorem obs3_chsh_svd_angles {θ φ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ Real.pi / 2) :
    let Δ := Real.sin θ * Real.sin φ
    let s₁ := Real.sqrt (1 + Δ) + Real.sqrt (1 - Δ)
    let s₂ := Real.sqrt (1 + Δ) - Real.sqrt (1 - Δ)
    ∃ β γ : ℝ,
      s₁ * Real.cos β * Real.cos γ + s₂ * Real.sin β * Real.sin γ = 2 * Real.cos (θ / 2) ∧
      -s₁ * Real.cos β * Real.sin γ + s₂ * Real.sin β * Real.cos γ = 2 * Real.sin (θ / 2) * Real.cos φ ∧
      s₁ * Real.sin β * Real.cos γ - s₂ * Real.cos β * Real.sin γ = 0 ∧
      -s₁ * Real.sin β * Real.sin γ - s₂ * Real.cos β * Real.cos γ = -2 * Real.sin (θ / 2) * Real.sin φ := by
  intro Δ s₁ s₂
  have hsinθ_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  have hsinφ_nn : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [Real.pi_pos])
  have hΔ_nn : 0 ≤ Δ := mul_nonneg hsinθ_nn hsinφ_nn
  have hΔ_le : Δ ≤ 1 := by
    have h1 := Real.sin_le_one θ
    have h2 := Real.sin_le_one φ
    nlinarith
  have hsin_half : 2 * Real.sin (θ / 2) * Real.cos (θ / 2) = Real.sin θ := by
    have h := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h; linarith
  have hcs_half : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
  have hcs_φ : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  by_cases hΔ1 : Δ = 1
  · -- At Δ = 1, sin θ = 1 and sin φ = 1, so cos φ = 0 and cos(θ/2) = sin(θ/2) = 1/√2, s₁ = s₂ = √2
    have hsinφ1 : Real.sin φ = 1 := by
      have h1 := Real.sin_le_one θ
      have h2 := Real.sin_le_one φ
      nlinarith
    have hsinθ1 : Real.sin θ = 1 := by nlinarith
    have hcosφ0 : Real.cos φ = 0 := by nlinarith [hcs_φ]
    have hsc_eq : Real.cos (θ / 2) = Real.sin (θ / 2) := by
      nlinarith [sq_nonneg (Real.cos (θ / 2) - Real.sin (θ / 2)), hsin_half, hcs_half]
    have hcos_nn : 0 ≤ Real.cos (θ / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have h2cos : 2 * Real.cos (θ / 2) = Real.sqrt 2 := by
      have hsq : (2 * Real.cos (θ / 2)) ^ 2 = 2 := by nlinarith [hcs_half, hsc_eq]
      have : Real.sqrt ((2 * Real.cos (θ / 2)) ^ 2) = Real.sqrt 2 := by rw [hsq]
      rwa [Real.sqrt_sq (by linarith)] at this
    refine ⟨0, 0, ?_, ?_, ?_, ?_⟩
    · simp only [s₁, s₂, hΔ1, Real.cos_zero, Real.sin_zero, sub_self, Real.sqrt_zero, add_zero,
        mul_one, mul_zero]; norm_num; linarith [h2cos]
    · simp only [Real.cos_zero, Real.sin_zero, hcosφ0, mul_zero]; norm_num
    · simp only [Real.cos_zero, Real.sin_zero, mul_zero, sub_zero]; norm_num
    · simp only [s₁, s₂, hΔ1, Real.cos_zero, Real.sin_zero, sub_self, Real.sqrt_zero, sub_zero,
        hsinφ1, mul_one, mul_zero, zero_sub]; norm_num; linarith [h2cos, hsc_eq]
  · have h1m_pos : 0 < 1 - Δ := lt_of_le_of_ne (by linarith) (fun h => hΔ1 (by linarith))
    have h1p_pos : 0 < 1 + Δ := by linarith
    have hs1p : Real.sqrt (1 + Δ) ^ 2 = 1 + Δ := Real.sq_sqrt h1p_pos.le
    have hs1m : Real.sqrt (1 - Δ) ^ 2 = 1 - Δ := Real.sq_sqrt h1m_pos.le
    let cm : ℝ := (Real.cos (θ / 2) + Real.sin (θ / 2) * Real.sin φ) / Real.sqrt (1 + Δ)
    let sm : ℝ := (Real.sin (θ / 2) * Real.cos φ) / Real.sqrt (1 + Δ)
    let cp : ℝ := (Real.cos (θ / 2) - Real.sin (θ / 2) * Real.sin φ) / Real.sqrt (1 - Δ)
    let sp : ℝ := -(Real.sin (θ / 2) * Real.cos φ) / Real.sqrt (1 - Δ)
    have hcm_sq : cm ^ 2 + sm ^ 2 = 1 := by
      simp only [cm, sm]
      have hne : Real.sqrt (1 + Δ) ≠ 0 := (Real.sqrt_pos.mpr h1p_pos).ne'
      field_simp [hne]
      nlinarith [hs1p, hcs_half, hcs_φ, hsin_half]
    have hcp_sq : cp ^ 2 + sp ^ 2 = 1 := by
      simp only [cp, sp]
      have hne : Real.sqrt (1 - Δ) ≠ 0 := (Real.sqrt_pos.mpr h1m_pos).ne'
      field_simp [hne]
      nlinarith [hs1m, hcs_half, hcs_φ, hsin_half]
    rcases exists_angle_cos_sin hcm_sq with ⟨αm, hcam, hsam⟩
    rcases exists_angle_cos_sin hcp_sq with ⟨αp, hcap, hsap⟩
    let β : ℝ := (αp + αm) / 2
    let γ : ℝ := (αp - αm) / 2
    have hbp : β + γ = αp := by ring
    have hbm : β - γ = αm := by ring
    have hcc : 2 * Real.cos β * Real.cos γ = cp + cm := by
      have h1 := Real.cos_add β γ
      have h2 := Real.cos_sub β γ
      rw [hbp, hcap] at h1; rw [hbm, hcam] at h2; linarith
    have hss : 2 * Real.sin β * Real.sin γ = cm - cp := by
      have h1 := Real.cos_add β γ
      have h2 := Real.cos_sub β γ
      rw [hbp, hcap] at h1; rw [hbm, hcam] at h2; linarith
    have hcs : 2 * Real.cos β * Real.sin γ = sp - sm := by
      have h1 := Real.sin_add β γ
      have h2 := Real.sin_sub β γ
      rw [hbp, hsap] at h1; rw [hbm, hsam] at h2; linarith
    have hsc : 2 * Real.sin β * Real.cos γ = sp + sm := by
      have h1 := Real.sin_add β γ
      have h2 := Real.sin_sub β γ
      rw [hbp, hsap] at h1; rw [hbm, hsam] at h2; linarith
    have hne1 : Real.sqrt (1 + Δ) ≠ 0 := (Real.sqrt_pos.mpr h1p_pos).ne'
    have hne2 : Real.sqrt (1 - Δ) ≠ 0 := (Real.sqrt_pos.mpr h1m_pos).ne'
    have hcm_m : Real.sqrt (1 + Δ) * cm = Real.cos (θ / 2) + Real.sin (θ / 2) * Real.sin φ := by
      simp only [cm]; field_simp [hne1]
    have hsm_m : Real.sqrt (1 + Δ) * sm = Real.sin (θ / 2) * Real.cos φ := by
      simp only [sm]; field_simp [hne1]
    have hcp_m : Real.sqrt (1 - Δ) * cp = Real.cos (θ / 2) - Real.sin (θ / 2) * Real.sin φ := by
      simp only [cp]; field_simp [hne2]
    have hsp_m : Real.sqrt (1 - Δ) * sp = -(Real.sin (θ / 2) * Real.cos φ) := by
      simp only [sp]; field_simp [hne2]
    refine ⟨β, γ, ?_, ?_, ?_, ?_⟩
    · simp only [s₁, s₂]
      linear_combination (Real.sqrt (1 + Δ) + Real.sqrt (1 - Δ)) / 2 * hcc +
        (Real.sqrt (1 + Δ) - Real.sqrt (1 - Δ)) / 2 * hss + hcm_m + hcp_m
    · simp only [s₁, s₂]
      linear_combination -(Real.sqrt (1 + Δ) + Real.sqrt (1 - Δ)) / 2 * hcs +
        (Real.sqrt (1 + Δ) - Real.sqrt (1 - Δ)) / 2 * hsc + hsm_m - hsp_m
    · simp only [s₁, s₂]
      linear_combination (Real.sqrt (1 + Δ) + Real.sqrt (1 - Δ)) / 2 * hsc -
        (Real.sqrt (1 + Δ) - Real.sqrt (1 - Δ)) / 2 * hcs + hsm_m + hsp_m
    · simp only [s₁, s₂]
      linear_combination -(Real.sqrt (1 + Δ) + Real.sqrt (1 - Δ)) / 2 * hss -
        (Real.sqrt (1 + Δ) - Real.sqrt (1 - Δ)) / 2 * hcc - hcm_m + hcp_m

private theorem blochRot_inner {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : Uᴴ * U = 1)
    (x y : Fin 3 → ℝ) :
    ((blochRot U)ᵀ *ᵥ x) ⬝ᵥ ((blochRot U)ᵀ *ᵥ y) = x ⬝ᵥ y := by
  have hO : (blochRot U)ᵀ * blochRot U = 1 := blochRot_orthogonal hU
  have hO' : blochRot U * (blochRot U)ᵀ = 1 := mul_eq_one_comm.mp hO
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hO',
    Matrix.vecMul_one]

private theorem rotY_neg_mulVec (α : ℝ) :
    ((blochRot (rotYUnitary (-α)))ᵀ *ᵥ ![-Real.sin α, 0, Real.cos α]) 0 = 0 ∧
    ((blochRot (rotYUnitary (-α)))ᵀ *ᵥ ![-Real.sin α, 0, Real.cos α]) 1 = 0 ∧
    ((blochRot (rotYUnitary (-α)))ᵀ *ᵥ ![-Real.sin α, 0, Real.cos α]) 2 = 1 ∧
    ((blochRot (rotYUnitary (-α)))ᵀ *ᵥ ![Real.cos α, 0, Real.sin α]) 0 = 1 ∧
    ((blochRot (rotYUnitary (-α)))ᵀ *ᵥ ![Real.cos α, 0, Real.sin α]) 1 = 0 ∧
    ((blochRot (rotYUnitary (-α)))ᵀ *ᵥ ![Real.cos α, 0, Real.sin α]) 2 = 0 := by
  have hR : blochRot (rotYUnitary (-α)) =
      !![Real.cos α, 0, -Real.sin α;
         0, 1, 0;
         Real.sin α, 0, Real.cos α] := by
    simp only [blochRot_rotY, Real.cos_neg, Real.sin_neg, neg_neg]
  have hcs := Real.cos_sq_add_sin_sq α
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hR, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  · simp [hR, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [hR, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; nlinarith [hcs]
  · simp [hR, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; nlinarith [hcs]
  · simp [hR, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [hR, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

private theorem obs3ChshOp_svd_decomp {θ φ s₁ s₂ β γ : ℝ}
    (h11 : s₁ * Real.cos β * Real.cos γ + s₂ * Real.sin β * Real.sin γ = 2 * Real.cos (θ / 2))
    (h12 : -s₁ * Real.cos β * Real.sin γ + s₂ * Real.sin β * Real.cos γ = 2 * Real.sin (θ / 2) * Real.cos φ)
    (h21 : s₁ * Real.sin β * Real.cos γ - s₂ * Real.cos β * Real.sin γ = 0)
    (h22 : -s₁ * Real.sin β * Real.sin γ - s₂ * Real.cos β * Real.cos γ = -2 * Real.sin (θ / 2) * Real.sin φ) :
    obs3ChshOp θ φ =
      (s₁ : ℂ) • Matrix.kroneckerMap (· * ·)
          (pauliVec ![-Real.sin β, 0, Real.cos β]) (pauliVec ![-Real.sin γ, 0, Real.cos γ]) +
      (s₂ : ℂ) • Matrix.kroneckerMap (· * ·)
          (pauliVec ![Real.cos β, 0, Real.sin β]) (pauliVec ![Real.cos γ, 0, Real.sin γ]) := by
  have hcoeff : ∀ (a0 a2 : ℝ),
      pauliVec ![a0, 0, a2] = (a0 : ℂ) • pauliX + (a2 : ℂ) • pauliZ := by
    intro a0 a2; simp [pauliVec]
  have hBplus : pauliVec ![Real.sin (θ / 2), 0, Real.cos (θ / 2)] +
      pauliVec ![-Real.sin (θ / 2), 0, Real.cos (θ / 2)] =
      ((2 * Real.cos (θ / 2) : ℝ) : ℂ) • pauliZ := by
    rw [hcoeff, hcoeff]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_neg,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have hBminus : pauliVec ![Real.sin (θ / 2), 0, Real.cos (θ / 2)] -
      pauliVec ![-Real.sin (θ / 2), 0, Real.cos (θ / 2)] =
      ((2 * Real.sin (θ / 2) : ℝ) : ℂ) • pauliX := by
    rw [hcoeff, hcoeff]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have hc11 : (s₁ : ℂ) * (Real.cos β : ℂ) * (Real.cos γ : ℂ) +
      (s₂ : ℂ) * (Real.sin β : ℂ) * (Real.sin γ : ℂ) = ((2 * Real.cos (θ / 2) : ℝ) : ℂ) := by
    exact_mod_cast h11
  have hc12 : -(s₁ : ℂ) * (Real.cos β : ℂ) * (Real.sin γ : ℂ) +
      (s₂ : ℂ) * (Real.sin β : ℂ) * (Real.cos γ : ℂ) =
      ((2 * Real.sin (θ / 2) * Real.cos φ : ℝ) : ℂ) := by
    exact_mod_cast h12
  have hc21 : (s₁ : ℂ) * (Real.sin β : ℂ) * (Real.cos γ : ℂ) -
      (s₂ : ℂ) * (Real.cos β : ℂ) * (Real.sin γ : ℂ) = 0 := by
    exact_mod_cast h21
  have hc22 : -(s₁ : ℂ) * (Real.sin β : ℂ) * (Real.sin γ : ℂ) -
      (s₂ : ℂ) * (Real.cos β : ℂ) * (Real.cos γ : ℂ) =
      ((-2 * Real.sin (θ / 2) * Real.sin φ : ℝ) : ℂ) := by
    exact_mod_cast h22
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [obs3ChshOp, chshOp, hBplus, hBminus]
  simp only [hcoeff, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_neg, Complex.ofReal_zero,
    Complex.ofReal_one]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_neg] at hc11 hc12 hc21 hc22
  linear_combination
    -(pauliZ i k * pauliZ j l) * hc11
    - (pauliZ i k * pauliX j l) * hc12
    + (pauliX i k * pauliZ j l) * hc21
    + (pauliX i k * pauliX j l) * hc22

/-- **Observation 3** (Ghosh et al., §IV.A, Eq. (16)):
For any pure two-qubit state `|ψ(E)⟩` (`E ∈ [0, 1/2]`, `X = 1 - 2√(E(1 - E))`) and projective
qubit observables with incompatibility `Δ = sin θ sin φ` (`θ, φ ∈ [0, π/2]`):
1. For ALL local unitaries `U₁, U₂ ∈ U(2)`, `|⟨(U₁⊗U₂)ψ | S | (U₁⊗U₂)ψ⟩| ≤ F₁(X, Δ)`;
2. There exist explicit local unitaries `U₁, U₂ ∈ SU(2)` attaining exact equality `F₁(X, Δ)`. -/
theorem observation_3_exact_max {E θ φ : ℝ}
    (hE0 : 0 ≤ E) (hE1 : E ≤ 1 / 2)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ Real.pi / 2) :
    (∀ U₁ U₂ : Matrix (Fin 2) (Fin 2) ℂ, U₁ᴴ * U₁ = 1 → U₂ᴴ * U₂ = 1 →
      let ψU := Matrix.kroneckerMap (· * ·) U₁ U₂ *ᵥ pureTwoQubit E
      |(star ψU ⬝ᵥ (obs3ChshOp θ φ *ᵥ ψU)).re| ≤ F1 (entParamX E) (Real.sin θ * Real.sin φ)) ∧
    (∃ U₁ U₂ : Matrix (Fin 2) (Fin 2) ℂ, U₁ᴴ * U₁ = 1 ∧ U₂ᴴ * U₂ = 1 ∧
      let ψU := Matrix.kroneckerMap (· * ·) U₁ U₂ *ᵥ pureTwoQubit E
      (star ψU ⬝ᵥ (obs3ChshOp θ φ *ᵥ ψU)).re = F1 (entParamX E) (Real.sin θ * Real.sin φ)) := by
  set Δ : ℝ := Real.sin θ * Real.sin φ
  set s₁ : ℝ := Real.sqrt (1 + Δ) + Real.sqrt (1 - Δ)
  set s₂ : ℝ := Real.sqrt (1 + Δ) - Real.sqrt (1 - Δ)
  set c : ℝ := 2 * Real.sqrt (E * (1 - E))
  have hsinθ_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  have hsinφ_nn : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [Real.pi_pos])
  have hΔ_nn : 0 ≤ Δ := mul_nonneg hsinθ_nn hsinφ_nn
  have hΔ_le : Δ ≤ 1 := by nlinarith [Real.sin_le_one θ, Real.sin_le_one φ]
  have hs1_ge_s2 : s₂ ≤ s₁ := by
    have : 0 ≤ Real.sqrt (1 - Δ) := Real.sqrt_nonneg _; linarith
  have hs2_nn : 0 ≤ s₂ := by
    have : Real.sqrt (1 - Δ) ≤ Real.sqrt (1 + Δ) := Real.sqrt_le_sqrt (by linarith)
    linarith
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by
    have hprod : E * (1 - E) ≤ 1 / 4 := by nlinarith [sq_nonneg (E - 1 / 2)]
    have : Real.sqrt (E * (1 - E)) ≤ 1 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have hF1_eq : s₁ + c * s₂ = F1 (entParamX E) Δ := by
    simp only [s₁, s₂, F1, entParamX, c]; ring
  rcases obs3_chsh_svd_angles hθ0 hθ1 hφ0 hφ1 with ⟨β, γ, h11, h12, h21, h22⟩
  let u₁ : Fin 3 → ℝ := ![-Real.sin β, 0, Real.cos β]
  let u₂ : Fin 3 → ℝ := ![Real.cos β, 0, Real.sin β]
  let v₁ : Fin 3 → ℝ := ![-Real.sin γ, 0, Real.cos γ]
  let v₂ : Fin 3 → ℝ := ![Real.cos γ, 0, Real.sin γ]
  have hobs3_decomp := obs3ChshOp_svd_decomp h11 h12 h21 h22
  have heval : ∀ (U₁ U₂ : Matrix (Fin 2) (Fin 2) ℂ), U₁ᴴ * U₁ = 1 → U₂ᴴ * U₂ = 1 →
      let ψU := Matrix.kroneckerMap (· * ·) U₁ U₂ *ᵥ pureTwoQubit E
      let p₁ := (blochRot U₁)ᵀ *ᵥ u₁
      let p₂ := (blochRot U₁)ᵀ *ᵥ u₂
      let q₁ := (blochRot U₂)ᵀ *ᵥ v₁
      let q₂ := (blochRot U₂)ᵀ *ᵥ v₂
      (star ψU ⬝ᵥ (obs3ChshOp θ φ *ᵥ ψU)).re =
        s₁ * (c * (p₁ 0 * q₁ 0 - p₁ 1 * q₁ 1) + p₁ 2 * q₁ 2) +
        s₂ * (c * (p₂ 0 * q₂ 0 - p₂ 1 * q₂ 1) + p₂ 2 * q₂ 2) := by
    intro U₁ U₂ hU₁ hU₂ ψU p₁ p₂ q₁ q₂
    rw [hobs3_decomp, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rw [unitary_pauli_expectation hE0 (by linarith) hU₁ hU₂ u₁ v₁,
      unitary_pauli_expectation hE0 (by linarith) hU₁ hU₂ u₂ v₂]
  have hvec_orth : ∀ α : ℝ,
      (![-Real.sin α, 0, Real.cos α] : Fin 3 → ℝ) ⬝ᵥ ![-Real.sin α, 0, Real.cos α] = 1 ∧
      (![Real.cos α, 0, Real.sin α] : Fin 3 → ℝ) ⬝ᵥ ![Real.cos α, 0, Real.sin α] = 1 ∧
      (![-Real.sin α, 0, Real.cos α] : Fin 3 → ℝ) ⬝ᵥ ![Real.cos α, 0, Real.sin α] = 0 := by
    intro α
    refine ⟨?_, ?_, ?_⟩
    · simp [dotProduct, Fin.sum_univ_three]; nlinarith [Real.cos_sq_add_sin_sq α]
    · simp [dotProduct, Fin.sum_univ_three]; nlinarith [Real.cos_sq_add_sin_sq α]
    · simp [dotProduct, Fin.sum_univ_three]; ring
  rcases hvec_orth β with ⟨hu1, hu2, hu12⟩
  rcases hvec_orth γ with ⟨hv1, hv2, hv12⟩
  constructor
  · intro U₁ U₂ hU₁ hU₂
    dsimp only
    rw [heval U₁ U₂ hU₁ hU₂, ← hF1_eq]
    exact rank2_chsh_svd_bound hs1_ge_s2 hs2_nn hc0 hc1
      (by rw [blochRot_inner hU₁, hu1]) (by rw [blochRot_inner hU₁, hu2])
      (by rw [blochRot_inner hU₁, hu12])
      (by rw [blochRot_inner hU₂, hv1]) (by rw [blochRot_inner hU₂, hv2])
      (by rw [blochRot_inner hU₂, hv12])
  · let U₁ : Matrix (Fin 2) (Fin 2) ℂ := rotYUnitary (-β)
    let U₂ : Matrix (Fin 2) (Fin 2) ℂ := rotYUnitary (-γ)
    have hU₁ : U₁ᴴ * U₁ = 1 := rotYUnitary_unitary (-β)
    have hU₂ : U₂ᴴ * U₂ = 1 := rotYUnitary_unitary (-γ)
    refine ⟨U₁, U₂, hU₁, hU₂, ?_⟩
    dsimp only
    rw [heval U₁ U₂ hU₁ hU₂, ← hF1_eq]
    rcases rotY_neg_mulVec β with ⟨hp1_0, hp1_1, hp1_2, hp2_0, hp2_1, hp2_2⟩
    rcases rotY_neg_mulVec γ with ⟨hq1_0, hq1_1, hq1_2, hq2_0, hq2_1, hq2_2⟩
    dsimp only [U₁, U₂, u₁, u₂, v₁, v₂]
    rw [hp1_0, hp1_1, hp1_2, hp2_0, hp2_1, hp2_2, hq1_0, hq1_1, hq1_2, hq2_0, hq2_1, hq2_2]
    ring

/-- **Corollary 1** (Ghosh et al., §IV.A, p. 5):
Whenever `E ∈ [0, 1/2]` satisfies `E > (1 - √(2√2 - 2)) / 2`, ANY positive degree of
incompatibility `Δ ∈ (0, 1]` yields a Bell violation `F₁(X(E), Δ) > 2`. -/
theorem corollary_1_entanglement_threshold {E : ℝ} (_hE0 : 0 ≤ E) (hE1 : E ≤ 1 / 2)
    (hE_gt : (1 - Real.sqrt (2 * Real.sqrt 2 - 2)) / 2 < E)
    {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1) :
    2 < F1 (entParamX E) Δ := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrad_nn : 0 ≤ 2 * Real.sqrt 2 - 2 := by
    have : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hX_lt : entParamX E < 2 - Real.sqrt 2 := by
    -- E > (1 - √(2√2 - 2))/2  ⇔  1 - 2E < √(2√2 - 2)  ⇔  (1 - 2E)² < 2√2 - 2
    -- ⇔  4 E (1 - E) = 1 - (1 - 2E)² > 3 - 2√2 = (√2 - 1)²  ⇔  2√(E(1-E)) > √2 - 1
    -- ⇔  X = 1 - 2√(E(1-E)) < 2 - √2!
    have h1 : 1 - 2 * E < Real.sqrt (2 * Real.sqrt 2 - 2) := by linarith
    have h2 : 0 ≤ 1 - 2 * E := by linarith
    have h3 : (1 - 2 * E) ^ 2 < 2 * Real.sqrt 2 - 2 := by
      have := sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * Real.sqrt 2 - 2)]) h1
      rwa [Real.sq_sqrt hrad_nn] at this
    have h4 : (Real.sqrt 2 - 1) ^ 2 < 4 * E * (1 - E) := by nlinarith [hs2]
    have h5 : Real.sqrt 2 - 1 < 2 * Real.sqrt (E * (1 - E)) := by
      have hsq : (2 * Real.sqrt (E * (1 - E))) ^ 2 = 4 * E * (1 - E) := by
        have hnn : 0 ≤ E * (1 - E) := by nlinarith
        nlinarith [Real.sq_sqrt hnn]
      nlinarith [Real.sqrt_nonneg (E * (1 - E))]
    simp only [entParamX]; linarith
  -- Since F1(X, Δ) is strictly concave in Δ with F1(X, 0) = 2 and F1(X, 1) = (2 - X)√2 > 2:
  -- Prove directly: F1(X, Δ) = (2 - X)√(1+Δ) + X√(1-Δ) > 2!
  set X := entParamX E
  have hX0 : 0 ≤ X := by
    have hprod : E * (1 - E) ≤ 1 / 4 := by nlinarith [sq_nonneg (E - 1 / 2)]
    have : Real.sqrt (E * (1 - E)) ≤ 1 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    simp only [X, entParamX]; linarith
  have hF1_at_1 : 2 < (2 - X) * Real.sqrt 2 := by nlinarith [hs2]
  -- Concavity: for Δ ∈ (0, 1], √(1 + Δ) ≥ 1 + (√2 - 1) Δ and √(1 - Δ) ≥ 1 - Δ!
  have hconc1 : 1 + (Real.sqrt 2 - 1) * Δ ≤ Real.sqrt (1 + Δ) := by
    have hrhs_nn : 0 ≤ 1 + (Real.sqrt 2 - 1) * Δ := by
      have : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      nlinarith
    rw [Real.le_sqrt hrhs_nn (by linarith)]
    have hdiff : 1 + Δ - (1 + (Real.sqrt 2 - 1) * Δ) ^ 2 =
        (3 - 2 * Real.sqrt 2) * Δ * (1 - Δ) := by linear_combination -(Δ ^ 2) * hs2
    have h3s : 0 ≤ 3 - 2 * Real.sqrt 2 := by nlinarith [sq_nonneg (Real.sqrt 2 - 1), hs2]
    nlinarith
  have hconc2 : 1 - Δ ≤ Real.sqrt (1 - Δ) := by
    rw [Real.le_sqrt (by linarith) (by linarith)]
    nlinarith [sq_nonneg (1 - Δ)]
  have hlin : (2 - X) * (1 + (Real.sqrt 2 - 1) * Δ) + X * (1 - Δ) =
      2 + ((2 - X) * Real.sqrt 2 - 2) * Δ := by ring
  unfold F1
  nlinarith

/-- **Corollary 2** (Ghosh et al., §IV.A, p. 5):
1. For any partially entangled pure state (`0 < E < 1/2`), `F₁(X(E), Δ)` is non-monotonic
   in `Δ ∈ [0, 1]`: it strictly rises from `Δ = 0` to `Δ* = 2(1 - X)/(2 - 2X + X²) ∈ (0, 1)`
   and strictly falls from `Δ*` to `Δ = 1`.
2. For a maximally entangled state (`E = 1/2`, `X = 0`), `F₁(0, Δ) = 2√(1 + Δ)` is strictly
   increasing on `[0, 1]`. -/
theorem corollary_2_monotonicity :
    (∀ E : ℝ, 0 < E → E < 1 / 2 →
      let X := entParamX E
      let Δstar := 2 * (1 - X) / (2 - 2 * X + X ^ 2)
      0 < Δstar ∧ Δstar < 1 ∧
      F1 X 0 < F1 X Δstar ∧ F1 X 1 < F1 X Δstar) ∧
    (∀ Δ₁ Δ₂ : ℝ, 0 ≤ Δ₁ → Δ₁ < Δ₂ → Δ₂ ≤ 1 →
      F1 (entParamX (1 / 2)) Δ₁ < F1 (entParamX (1 / 2)) Δ₂) := by
  constructor
  · intro E hE0 hE1 X Δstar
    have hprod_pos : 0 < E * (1 - E) := by nlinarith
    have hprod_lt : E * (1 - E) < 1 / 4 := by nlinarith [sq_nonneg (E - 1 / 2)]
    have hX0 : 0 < X := by
      have : Real.sqrt (E * (1 - E)) < 1 / 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; linarith
      simp only [X, entParamX]; linarith
    have hX1 : X < 1 := by
      have : 0 < Real.sqrt (E * (1 - E)) := Real.sqrt_pos.mpr hprod_pos
      simp only [X, entParamX]; linarith
    have hden_pos : 0 < 2 - 2 * X + X ^ 2 := by nlinarith [sq_nonneg (X - 1)]
    have hΔ0 : 0 < Δstar := by simp only [Δstar]; positivity
    have hΔ1 : Δstar < 1 := by
      simp only [Δstar]; rw [div_lt_one hden_pos]; nlinarith
    have h1p : 1 + Δstar = (2 - X) ^ 2 / (2 - 2 * X + X ^ 2) := by
      simp only [Δstar]; field_simp [hden_pos.ne']; ring
    have h1m : 1 - Δstar = X ^ 2 / (2 - 2 * X + X ^ 2) := by
      simp only [Δstar]; field_simp [hden_pos.ne']; ring
    have hFstar : F1 X Δstar = 2 * Real.sqrt (2 - 2 * X + X ^ 2) := by
      unfold F1
      rw [h1p, h1m, Real.sqrt_div (sq_nonneg _), Real.sqrt_div (sq_nonneg _),
        Real.sqrt_sq (by linarith), Real.sqrt_sq hX0.le]
      have hs_ne : Real.sqrt (2 - 2 * X + X ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hden_pos).ne'
      have hs_sq : Real.sqrt (2 - 2 * X + X ^ 2) ^ 2 = 2 - 2 * X + X ^ 2 := Real.sq_sqrt hden_pos.le
      have h2 : 2 * (1 - X) + X ^ 2 = 2 - 2 * X + X ^ 2 := by ring
      field_simp [hs_ne]
      rw [h2, hs_sq]; ring
    have hF0 : F1 X 0 = 2 := by unfold F1; norm_num
    have hF1 : F1 X 1 = (2 - X) * Real.sqrt 2 := by unfold F1; norm_num
    refine ⟨hΔ0, hΔ1, ?_, ?_⟩
    · rw [hF0, hFstar]
      have : 1 < Real.sqrt (2 - 2 * X + X ^ 2) := by
        rw [Real.lt_sqrt (by norm_num)]; nlinarith
      linarith
    · rw [hF1, hFstar]
      have hlhs_nn : 0 ≤ (2 - X) * Real.sqrt 2 := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
      have hsq : ((2 - X) * Real.sqrt 2) ^ 2 < (2 * Real.sqrt (2 - 2 * X + X ^ 2)) ^ 2 := by
        have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hsd : Real.sqrt (2 - 2 * X + X ^ 2) ^ 2 = 2 - 2 * X + X ^ 2 := Real.sq_sqrt hden_pos.le
        nlinarith [sq_pos_of_pos hX0]
      nlinarith [Real.sqrt_nonneg (2 - 2 * X + X ^ 2)]
  · intro Δ₁ Δ₂ h1 h12 h2
    have hX : entParamX (1 / 2) = 0 := by
      unfold entParamX
      have : (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]; norm_num
    rw [hX]
    unfold F1
    have := Real.sqrt_lt_sqrt (by linarith) (by linarith : 1 + Δ₁ < 1 + Δ₂)
    linarith

/-! ### Section 4: Observation 4, Proof-Bullet Refutation, and Corollary 3 (`e001`) -/

/-- Critical entanglement parameter `X_c(λ) = 2√(1 - λ) / (√(1 + λ) + √(1 - λ))` (Obs. 4, p. 6). -/
noncomputable def Xc (lam : ℝ) : ℝ :=
  2 * Real.sqrt (1 - lam) / (Real.sqrt (1 + lam) + Real.sqrt (1 - lam))

/-- Boundary branch `T₁(X, λ) = (2 - X)√(1 + λ) + X√(1 - λ)` (Eq. (17)). -/
noncomputable def T1 (X lam : ℝ) : ℝ := F1 X lam

/-- Interior branch `T₂(X) = 2√(2 - 2X + X²)` (equals `2X / √(1 - λ sin φ*)`, Eq. (18)). -/
noncomputable def T2 (X : ℝ) : ℝ := 2 * Real.sqrt (2 - 2 * X + X ^ 2)

/-- Interior maximizer `Δ*(X) = 2(1 - X) / (2 - 2X + X²)`. -/
noncomputable def DeltaStar (X : ℝ) : ℝ := 2 * (1 - X) / (2 - 2 * X + X ^ 2)

private theorem F1_le_T2 {X Δ : ℝ} (_hX0 : 0 ≤ X) (_hX1 : X ≤ 1) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) :
    F1 X Δ ≤ T2 X := by
  -- Cauchy-Schwarz: ((2-X)√(1+Δ) + X√(1-Δ))² ≤ ((2-X)² + X²) ((1+Δ) + (1-Δ)) = 4 (2 - 2X + X²)!
  have hsq : (F1 X Δ) ^ 2 ≤ (T2 X) ^ 2 := by
    have h1p : Real.sqrt (1 + Δ) ^ 2 = 1 + Δ := Real.sq_sqrt (by linarith)
    have h1m : Real.sqrt (1 - Δ) ^ 2 = 1 - Δ := Real.sq_sqrt (by linarith)
    have hd_nn : 0 ≤ 2 - 2 * X + X ^ 2 := by nlinarith [sq_nonneg (X - 1)]
    have hsd : Real.sqrt (2 - 2 * X + X ^ 2) ^ 2 = 2 - 2 * X + X ^ 2 := Real.sq_sqrt hd_nn
    have hcs := sq_nonneg ((2 - X) * Real.sqrt (1 - Δ) - X * Real.sqrt (1 + Δ))
    unfold F1 T2
    nlinarith [h1p, h1m, hsd, hcs]
  have hT2_nn : 0 ≤ T2 X := by unfold T2; positivity
  nlinarith

private theorem F1_le_T1_of_le_DeltaStar {X Δ lam : ℝ}
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hΔ0 : 0 ≤ Δ) (hΔlam : Δ ≤ lam) (hlam1 : lam ≤ 1)
    (hstar : lam ≤ DeltaStar X) :
    F1 X Δ ≤ T1 X lam := by
  -- Show (2-X)(√(1+lam) - √(1+Δ)) ≥ X(√(1-Δ) - √(1-lam)), i.e.
  -- (2-X)(lam - Δ)/(√(1+lam)+√(1+Δ)) ≥ X(lam - Δ)/(√(1-Δ)+√(1-lam))!
  unfold T1 F1
  by_cases heq : Δ = lam
  · rw [heq]
  · have hlt : Δ < lam := lt_of_le_of_ne hΔlam heq
    have hd_pos : 0 < 2 - 2 * X + X ^ 2 := by nlinarith [sq_nonneg (X - 1)]
    -- From lam ≤ 2(1-X)/(2-2X+X²), we get X² (1 + lam) ≤ (2 - X)² (1 - lam)
    have hkey : X ^ 2 * (1 + lam) ≤ (2 - X) ^ 2 * (1 - lam) := by
      unfold DeltaStar at hstar
      rw [le_div_iff₀ hd_pos] at hstar
      nlinarith
    have hkey_sqrt : X * Real.sqrt (1 + lam) ≤ (2 - X) * Real.sqrt (1 - lam) := by
      have hsq1 : (X * Real.sqrt (1 + lam)) ^ 2 = X ^ 2 * (1 + lam) := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]
      have hsq2 : ((2 - X) * Real.sqrt (1 - lam)) ^ 2 = (2 - X) ^ 2 * (1 - lam) := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]
      have hnn1 : 0 ≤ X * Real.sqrt (1 + lam) := by positivity
      have hnn2 : 0 ≤ (2 - X) * Real.sqrt (1 - lam) := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
      nlinarith
    have hkey_Δ : X * Real.sqrt (1 + Δ) ≤ (2 - X) * Real.sqrt (1 - Δ) := by
      have h1 : Real.sqrt (1 + Δ) ≤ Real.sqrt (1 + lam) := Real.sqrt_le_sqrt (by linarith)
      have h2 : Real.sqrt (1 - lam) ≤ Real.sqrt (1 - Δ) := Real.sqrt_le_sqrt (by linarith)
      nlinarith
    have hdenom1 : 0 < Real.sqrt (1 + lam) + Real.sqrt (1 + Δ) := by
      have : 0 < Real.sqrt (1 + Δ) := Real.sqrt_pos.mpr (by linarith)
      linarith [Real.sqrt_nonneg (1 + lam)]
    have hdenom2 : 0 < Real.sqrt (1 - Δ) + Real.sqrt (1 - lam) := by
      have : 0 < Real.sqrt (1 - Δ) := Real.sqrt_pos.mpr (by linarith)
      linarith [Real.sqrt_nonneg (1 - lam)]
    have hdiff1 : Real.sqrt (1 + lam) - Real.sqrt (1 + Δ) =
        (lam - Δ) / (Real.sqrt (1 + lam) + Real.sqrt (1 + Δ)) := by
      rw [eq_div_iff hdenom1.ne']
      have h1 := Real.sq_sqrt (by linarith : 0 ≤ 1 + lam)
      have h2 := Real.sq_sqrt (by linarith : 0 ≤ 1 + Δ)
      nlinarith
    have hdiff2 : Real.sqrt (1 - Δ) - Real.sqrt (1 - lam) =
        (lam - Δ) / (Real.sqrt (1 - Δ) + Real.sqrt (1 - lam)) := by
      rw [eq_div_iff hdenom2.ne']
      have h1 := Real.sq_sqrt (by linarith : 0 ≤ 1 - Δ)
      have h2 := Real.sq_sqrt (by linarith : 0 ≤ 1 - lam)
      nlinarith
    have hcross : X * (Real.sqrt (1 + lam) + Real.sqrt (1 + Δ)) ≤
        (2 - X) * (Real.sqrt (1 - Δ) + Real.sqrt (1 - lam)) := by linarith
    have hdiv : X / (Real.sqrt (1 - Δ) + Real.sqrt (1 - lam)) ≤
        (2 - X) / (Real.sqrt (1 + lam) + Real.sqrt (1 + Δ)) := by
      rw [div_le_div_iff₀ hdenom2 hdenom1]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiv (by linarith : 0 ≤ lam - Δ)
    have hrew1 : (lam - Δ) * (X / (Real.sqrt (1 - Δ) + Real.sqrt (1 - lam))) =
        X * (Real.sqrt (1 - Δ) - Real.sqrt (1 - lam)) := by rw [hdiff2]; ring
    have hrew2 : (lam - Δ) * ((2 - X) / (Real.sqrt (1 + lam) + Real.sqrt (1 + Δ))) =
        (2 - X) * (Real.sqrt (1 + lam) - Real.sqrt (1 + Δ)) := by rw [hdiff1]; ring
    linarith

/-- Equivalence between the threshold `X ≤ X_c(λ)` and `λ ≤ Δ*(X)`. -/
theorem le_Xc_iff_le_DeltaStar {X lam : ℝ} (hX0 : 0 ≤ X) (hX1 : X ≤ 1)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    X ≤ Xc lam ↔ lam ≤ DeltaStar X := by
  have hd_pos : 0 < 2 - 2 * X + X ^ 2 := by nlinarith [sq_nonneg (X - 1)]
  have hs_pos : 0 < Real.sqrt (1 + lam) + Real.sqrt (1 - lam) := by
    have : 0 < Real.sqrt (1 + lam) := Real.sqrt_pos.mpr (by linarith)
    linarith [Real.sqrt_nonneg (1 - lam)]
  have h1p : Real.sqrt (1 + lam) ^ 2 = 1 + lam := Real.sq_sqrt (by linarith)
  have h1m : Real.sqrt (1 - lam) ^ 2 = 1 - lam := Real.sq_sqrt (by linarith)
  unfold Xc DeltaStar
  rw [le_div_iff₀ hs_pos, le_div_iff₀ hd_pos]
  have h1 : X * (Real.sqrt (1 + lam) + Real.sqrt (1 - lam)) ≤ 2 * Real.sqrt (1 - lam) ↔
      X * Real.sqrt (1 + lam) ≤ (2 - X) * Real.sqrt (1 - lam) := by
    constructor <;> intro h <;> linarith
  rw [h1]
  have h2 : X * Real.sqrt (1 + lam) ≤ (2 - X) * Real.sqrt (1 - lam) ↔
      (X * Real.sqrt (1 + lam)) ^ 2 ≤ ((2 - X) * Real.sqrt (1 - lam)) ^ 2 := by
    have hnn1 : 0 ≤ X * Real.sqrt (1 + lam) := by positivity
    have hnn2 : 0 ≤ (2 - X) * Real.sqrt (1 - lam) := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  rw [h2, mul_pow, mul_pow, h1p, h1m]
  constructor <;> intro h <;> nlinarith

/-- **Observation 4** (Ghosh et al., §IV.B, Eqs. (17)–(18)):
Exact optimization of `F₁(X, λ sin φ)` over `φ ∈ [0, π/2]` for `X ∈ [0, 1]` and `λ ∈ (0, 1]`:
- For `X ≤ X_c(λ)`: maximum equals `T₁(X, λ)`, attained at `φ = π/2`.
- For `X_c(λ) ≤ X`: maximum equals `T₂(X) = 2√(2 - 2X + X²)`, attained at `φ* ∈ [0, π/2]`
  satisfying `λ sin φ* = Δ*(X)`, `X / √(1 - λ sin φ*) = (2 - X) / √(1 + λ sin φ*)`, and
  (for `X > 0`) `2 X / √(1 - λ sin φ*) = T₂(X)`. -/
theorem observation_4_one_sided_max {X lam : ℝ}
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    (X ≤ Xc lam →
      (∀ φ : ℝ, 0 ≤ φ → φ ≤ Real.pi / 2 → F1 X (lam * Real.sin φ) ≤ T1 X lam) ∧
      F1 X (lam * Real.sin (Real.pi / 2)) = T1 X lam) ∧
    (Xc lam ≤ X →
      (∀ φ : ℝ, 0 ≤ φ → φ ≤ Real.pi / 2 → F1 X (lam * Real.sin φ) ≤ T2 X) ∧
      ∃ φstar : ℝ, 0 ≤ φstar ∧ φstar ≤ Real.pi / 2 ∧
        lam * Real.sin φstar = DeltaStar X ∧
        F1 X (lam * Real.sin φstar) = T2 X ∧
        (0 < X → X / Real.sqrt (1 - lam * Real.sin φstar) =
            (2 - X) / Real.sqrt (1 + lam * Real.sin φstar) ∧
          2 * X / Real.sqrt (1 - lam * Real.sin φstar) = T2 X)) := by
  have hd_pos : 0 < 2 - 2 * X + X ^ 2 := by nlinarith [sq_nonneg (X - 1)]
  constructor
  · intro hle
    have hstar : lam ≤ DeltaStar X := (le_Xc_iff_le_DeltaStar hX0 hX1 hlam0 hlam1).mp hle
    refine ⟨?_, by simp [T1, Real.sin_pi_div_two]⟩
    intro φ hφ0 hφ1
    have hs0 : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [Real.pi_pos])
    have hs1 : Real.sin φ ≤ 1 := Real.sin_le_one φ
    exact F1_le_T1_of_le_DeltaStar hX0 hX1 (by nlinarith) (by nlinarith) hlam1 hstar
  · intro hge
    have hstar_le : DeltaStar X ≤ lam := by
      by_contra hlt
      push Not at hlt
      have hXc := (le_Xc_iff_le_DeltaStar hX0 hX1 hlam0 hlam1).mpr hlt.le
      have hEq : X = Xc lam := le_antisymm hXc hge
      -- Actually if X = Xc lam then DeltaStar X = lam, contradicting lam < DeltaStar X!
      have h1p : Real.sqrt (1 + lam) ^ 2 = 1 + lam := Real.sq_sqrt (by linarith)
      have h1m : Real.sqrt (1 - lam) ^ 2 = 1 - lam := Real.sq_sqrt (by linarith)
      have hs_pos : 0 < Real.sqrt (1 + lam) + Real.sqrt (1 - lam) := by
        have : 0 < Real.sqrt (1 + lam) := Real.sqrt_pos.mpr (by linarith)
        linarith [Real.sqrt_nonneg (1 - lam)]
      have hXeq : X * (Real.sqrt (1 + lam) + Real.sqrt (1 - lam)) = 2 * Real.sqrt (1 - lam) := by
        rw [hEq, Xc, div_mul_cancel₀ _ hs_pos.ne']
      have hsq : X ^ 2 * (1 + lam) = (2 - X) ^ 2 * (1 - lam) := by
        have h' : X * Real.sqrt (1 + lam) = (2 - X) * Real.sqrt (1 - lam) := by linarith
        have := congrArg (fun t => t ^ 2) h'
        rw [mul_pow, mul_pow, h1p, h1m] at this
        exact this
      have hD_eq : DeltaStar X = lam := by
        unfold DeltaStar; rw [div_eq_iff hd_pos.ne']; linarith
      linarith
    refine ⟨?_, ?_⟩
    · intro φ hφ0 hφ1
      have hs0 : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [Real.pi_pos])
      have hs1 : Real.sin φ ≤ 1 := Real.sin_le_one φ
      exact F1_le_T2 hX0 hX1 (by nlinarith) (by nlinarith)
    · set y : ℝ := DeltaStar X / lam
      have hy0 : 0 ≤ y := by unfold y DeltaStar; positivity
      have hy1 : y ≤ 1 := by unfold y; rw [div_le_one hlam0]; exact hstar_le
      refine ⟨Real.arcsin y, Real.arcsin_nonneg.mpr hy0, Real.arcsin_le_pi_div_two y, ?_, ?_, ?_⟩
      · rw [Real.sin_arcsin (by linarith) hy1]
        simp only [y]; field_simp [hlam0.ne']
      · rw [Real.sin_arcsin (by linarith) hy1, mul_div_cancel₀ _ hlam0.ne']
        have h1p : 1 + DeltaStar X = (2 - X) ^ 2 / (2 - 2 * X + X ^ 2) := by
          unfold DeltaStar
          rw [eq_div_iff hd_pos.ne', add_mul, one_mul, div_mul_cancel₀ _ hd_pos.ne']; ring
        have h1m : 1 - DeltaStar X = X ^ 2 / (2 - 2 * X + X ^ 2) := by
          unfold DeltaStar
          rw [eq_div_iff hd_pos.ne', sub_mul, one_mul, div_mul_cancel₀ _ hd_pos.ne']; ring
        unfold F1 T2
        rw [h1p, h1m, Real.sqrt_div (sq_nonneg _), Real.sqrt_div (sq_nonneg _),
          Real.sqrt_sq (show 0 ≤ 2 - X by linarith), Real.sqrt_sq hX0]
        have hs_ne : Real.sqrt (2 - 2 * X + X ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
        have hs_sq : Real.sqrt (2 - 2 * X + X ^ 2) ^ 2 = 2 - 2 * X + X ^ 2 := Real.sq_sqrt hd_pos.le
        rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hs_ne]
        linear_combination -2 * hs_sq
      · intro hXpos
        rw [Real.sin_arcsin (by linarith) hy1, mul_div_cancel₀ _ hlam0.ne']
        have h1p : 1 + DeltaStar X = (2 - X) ^ 2 / (2 - 2 * X + X ^ 2) := by
          unfold DeltaStar
          rw [eq_div_iff hd_pos.ne', add_mul, one_mul, div_mul_cancel₀ _ hd_pos.ne']; ring
        have h1m : 1 - DeltaStar X = X ^ 2 / (2 - 2 * X + X ^ 2) := by
          unfold DeltaStar
          rw [eq_div_iff hd_pos.ne', sub_mul, one_mul, div_mul_cancel₀ _ hd_pos.ne']; ring
        rw [h1p, h1m, Real.sqrt_div (sq_nonneg _), Real.sqrt_div (sq_nonneg _),
          Real.sqrt_sq (show 0 ≤ 2 - X by linarith), Real.sqrt_sq hXpos.le]
        have hs_ne : Real.sqrt (2 - 2 * X + X ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
        constructor
        · field_simp [hXpos.ne', (by linarith : 2 - X ≠ 0), hs_ne]
        · unfold T2; field_simp [hXpos.ne', hs_ne]

/-- **Refutation of the two false proof bullet claims in Observation 4 (p. 6)**:
1. `T₂(X) = 2√(2 - 2X + X²)` is strictly *decreasing* on `[0, 1]` (not increasing);
2. At `X = 0`, `T₁(0, λ) = 2√(1 + λ) < 2√2 = T₂(0)` for every `λ ∈ (0, 1)` (not `T₁ > T₂`). -/
theorem observation_4_proof_bullets_false :
    (∀ X₁ X₂ : ℝ, 0 ≤ X₁ → X₁ < X₂ → X₂ ≤ 1 → T2 X₂ < T2 X₁) ∧
    (∀ lam : ℝ, 0 < lam → lam < 1 → T1 0 lam < T2 0) := by
  constructor
  · intro X₁ X₂ h1 h12 h2
    unfold T2
    have hlt : 2 - 2 * X₂ + X₂ ^ 2 < 2 - 2 * X₁ + X₁ ^ 2 := by nlinarith
    have hnn : 0 ≤ 2 - 2 * X₂ + X₂ ^ 2 := by nlinarith [sq_nonneg (X₂ - 1)]
    linarith [Real.sqrt_lt_sqrt hnn hlt]
  · intro lam h0 h1
    unfold T1 F1 T2
    norm_num
    have := Real.sqrt_lt_sqrt (by linarith : 0 ≤ 1 + lam) (by linarith : 1 + lam < 2)
    linarith

/-- **Confirmed Counterexample (`e001`) to Corollary 3 under Observation 4's model**:
Under Observation 4's local-unitary-optimized model, EVERY entangled pure two-qubit state
`E ∈ (0, 1/2]` (`X ∈ [0, 1)`) and EVERY Alice incompatibility `λ ∈ (0, 1]` yields a strict
CHSH violation (`> 2`) — refuting Corollary 3's assertion that universal violation holds
if and only if `E = 1/2`. In particular, the partially entangled state `E = 1/4 < 1/2`
violates CHSH for EVERY incompatible projective pair on Alice (`λ ∈ (0, 1]`). -/
theorem counterexample_corollary_3_lu_model {E lam : ℝ}
    (hE0 : 0 < E) (hE1 : E ≤ 1 / 2) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    let X := entParamX E
    2 < (if X ≤ Xc lam then T1 X lam else T2 X) ∧
    ∃ (φ : ℝ) (U₁ U₂ : Matrix (Fin 2) (Fin 2) ℂ),
      0 ≤ φ ∧ φ ≤ Real.pi / 2 ∧ U₁ᴴ * U₁ = 1 ∧ U₂ᴴ * U₂ = 1 ∧
      let ψU := Matrix.kroneckerMap (· * ·) U₁ U₂ *ᵥ pureTwoQubit E
      2 < (star ψU ⬝ᵥ (obs3ChshOp (Real.arcsin lam) φ *ᵥ ψU)).re := by
  intro X
  have hprod_pos : 0 < E * (1 - E) := by nlinarith
  have hprod_le : E * (1 - E) ≤ 1 / 4 := by nlinarith [sq_nonneg (E - 1 / 2)]
  have hX0 : 0 ≤ X := by
    have : Real.sqrt (E * (1 - E)) ≤ 1 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    simp only [X, entParamX]; linarith
  have hX1 : X < 1 := by
    have : 0 < Real.sqrt (E * (1 - E)) := Real.sqrt_pos.mpr hprod_pos
    simp only [X, entParamX]; linarith
  have hθ0 : 0 ≤ Real.arcsin lam := Real.arcsin_nonneg.mpr hlam0.le
  have hθ1 : Real.arcsin lam ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two lam
  have hsinθ : Real.sin (Real.arcsin lam) = lam := Real.sin_arcsin (by linarith) hlam1
  by_cases hXc : X ≤ Xc lam
  · -- T₁(X, lam) > 2 because F₁(X, 0) = 2 < F₁(X, lam) since 0 < lam ≤ Δ*(X)
    have hstar : lam ≤ DeltaStar X := (le_Xc_iff_le_DeltaStar hX0 hX1.le hlam0 hlam1).mp hXc
    have hT1_gt : 2 < T1 X lam := by
      -- Prove strict inequality using F1_le_T1_of_le_DeltaStar on the midpoint Δ = 0 vs lam!
      -- Specifically: (2 - X)(√(1+lam) - 1) > X(1 - √(1-lam)) because
      -- (2 - X)/(√(1+lam) + 1) > X/(1 + √(1-lam))!
      have hd_pos : 0 < 2 - 2 * X + X ^ 2 := by nlinarith [sq_nonneg (X - 1)]
      have hkey : X ^ 2 * (1 + lam) ≤ (2 - X) ^ 2 * (1 - lam) := by
        unfold DeltaStar at hstar; rw [le_div_iff₀ hd_pos] at hstar; nlinarith
      have hkey_s : X * Real.sqrt (1 + lam) ≤ (2 - X) * Real.sqrt (1 - lam) := by
        have h1 : (X * Real.sqrt (1 + lam)) ^ 2 = X ^ 2 * (1 + lam) := by
          rw [mul_pow, Real.sq_sqrt (by linarith)]
        have h2 : ((2 - X) * Real.sqrt (1 - lam)) ^ 2 = (2 - X) ^ 2 * (1 - lam) := by
          rw [mul_pow, Real.sq_sqrt (by linarith)]
        have hnn1 : 0 ≤ X * Real.sqrt (1 + lam) := mul_nonneg hX0 (Real.sqrt_nonneg _)
        have hnn2 : 0 ≤ (2 - X) * Real.sqrt (1 - lam) :=
          mul_nonneg (by linarith) (Real.sqrt_nonneg _)
        nlinarith
      have hcross : X * (Real.sqrt (1 + lam) + 1) < (2 - X) * (1 + Real.sqrt (1 - lam)) := by
        nlinarith
      have hden1 : 0 < Real.sqrt (1 + lam) + 1 := by linarith [Real.sqrt_nonneg (1 + lam)]
      have hden2 : 0 < 1 + Real.sqrt (1 - lam) := by linarith [Real.sqrt_nonneg (1 - lam)]
      have hdiv : X / (1 + Real.sqrt (1 - lam)) < (2 - X) / (Real.sqrt (1 + lam) + 1) := by
        rw [div_lt_div_iff₀ hden2 hden1]; linarith
      have hd1 : Real.sqrt (1 + lam) - 1 = lam / (Real.sqrt (1 + lam) + 1) := by
        rw [eq_div_iff hden1.ne']; nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1 + lam)]
      have hd2 : 1 - Real.sqrt (1 - lam) = lam / (1 + Real.sqrt (1 - lam)) := by
        rw [eq_div_iff hden2.ne']; nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1 - lam)]
      have hmul := mul_lt_mul_of_pos_left hdiv hlam0
      have hrew1 : lam * (X / (1 + Real.sqrt (1 - lam))) = X * (1 - Real.sqrt (1 - lam)) := by
        rw [hd2]; ring
      have hrew2 : lam * ((2 - X) / (Real.sqrt (1 + lam) + 1)) =
          (2 - X) * (Real.sqrt (1 + lam) - 1) := by rw [hd1]; ring
      unfold T1 F1; linarith
    refine ⟨by simp [hXc, hT1_gt], ?_⟩
    rcases (observation_3_exact_max hE0.le hE1 hθ0 hθ1
      (by linarith [Real.pi_pos] : (0 : ℝ) ≤ Real.pi / 2) (le_refl _)).2 with
      ⟨U₁, U₂, hU₁, hU₂, heq⟩
    refine ⟨Real.pi / 2, U₁, U₂, by linarith [Real.pi_pos], le_refl _, hU₁, hU₂, ?_⟩
    dsimp only at heq ⊢
    rw [heq, hsinθ, Real.sin_pi_div_two, mul_one]
    exact hT1_gt
  · have hT2_gt : 2 < T2 X := by
      unfold T2
      have : 1 < Real.sqrt (2 - 2 * X + X ^ 2) := by
        rw [Real.lt_sqrt (by norm_num)]; nlinarith
      linarith
    refine ⟨by simp [hXc, hT2_gt], ?_⟩
    have hXc_le : Xc lam ≤ X := le_of_not_ge hXc
    rcases ((observation_4_one_sided_max hX0 hX1.le hlam0 hlam1).2 hXc_le).2 with
      ⟨φstar, hφ0, hφ1, hlam_sin, hF_eq, _⟩
    rcases (observation_3_exact_max hE0.le hE1 hθ0 hθ1 hφ0 hφ1).2 with
      ⟨U₁, U₂, hU₁, hU₂, heq⟩
    refine ⟨φstar, U₁, U₂, hφ0, hφ1, hU₁, hU₂, ?_⟩
    dsimp only at heq ⊢
    rw [heq, hsinθ, hF_eq]
    exact hT2_gt

/-- Concrete non-maximally-entangled witness (`E = 1/4 < 1/2`) refuting Corollary 3 under
Observation 4's local-unitary model for EVERY Alice incompatibility `λ ∈ (0, 1]`. -/
theorem counterexample_corollary_3_quarter (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    (1 / 4 : ℝ) < 1 / 2 ∧
    ∃ (φ : ℝ) (U₁ U₂ : Matrix (Fin 2) (Fin 2) ℂ),
      0 ≤ φ ∧ φ ≤ Real.pi / 2 ∧ U₁ᴴ * U₁ = 1 ∧ U₂ᴴ * U₂ = 1 ∧
      let ψU := Matrix.kroneckerMap (· * ·) U₁ U₂ *ᵥ pureTwoQubit (1 / 4)
      2 < (star ψU ⬝ᵥ (obs3ChshOp (Real.arcsin lam) φ *ᵥ ψU)).re :=
  ⟨by norm_num, (counterexample_corollary_3_lu_model (by norm_num) (by norm_num) hlam0 hlam1).2⟩

private theorem chsh_fixed_state_formula {E : ℝ} (hE0 : 0 ≤ E) (hE1 : E ≤ 1)
    (a₀ a₁ b₀ b₁ : Fin 3 → ℝ) :
    (star (pureTwoQubit E) ⬝ᵥ
      (chshOp (pauliVec a₀) (pauliVec a₁) (pauliVec b₀) (pauliVec b₁) *ᵥ pureTwoQubit E)).re =
    (2 * Real.sqrt (E * (1 - E)) * (a₀ 0 + a₁ 0)) * b₀ 0 +
      (-(2 * Real.sqrt (E * (1 - E))) * (a₀ 1 + a₁ 1)) * b₀ 1 + (a₀ 2 + a₁ 2) * b₀ 2 +
    ((2 * Real.sqrt (E * (1 - E)) * (a₀ 0 - a₁ 0)) * b₁ 0 +
      (-(2 * Real.sqrt (E * (1 - E))) * (a₀ 1 - a₁ 1)) * b₁ 1 + (a₀ 2 - a₁ 2) * b₁ 2) := by
  have hadd : pauliVec b₀ + pauliVec b₁ = pauliVec (b₀ + b₁) := by
    ext i j; simp [pauliVec, add_smul]; ring
  have hsub : pauliVec b₀ - pauliVec b₁ = pauliVec (b₀ - b₁) := by
    ext i j; simp [pauliVec, sub_smul]; ring
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * 1 = 1 := by simp
  have hk1 : Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ)
      (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hi : i = k <;> by_cases hj : j = l <;> simp [hi, hj]
  unfold chshOp
  rw [hadd, hsub, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  have e1 := unitary_pauli_expectation hE0 hE1 h1 h1 a₀ (b₀ + b₁)
  have e2 := unitary_pauli_expectation hE0 hE1 h1 h1 a₁ (b₀ - b₁)
  simp only [hk1, Matrix.one_mulVec, blochRot_one, Matrix.transpose_one, Matrix.one_mulVec,
    Pi.add_apply, Pi.sub_apply] at e1 e2
  rw [e1, e2]; ring

private theorem corollary_3_fixed_state_mp {E : ℝ} (hE0 : 0 ≤ E) (hE1 : E ≤ 1 / 2)
    (hall : ∀ a₀ a₁ : Fin 3 → ℝ, a₀ ⬝ᵥ a₀ = 1 → a₁ ⬝ᵥ a₁ = 1 → a₀ ≠ a₁ → a₀ ≠ -a₁ →
      ∃ b₀ b₁ : Fin 3 → ℝ, b₀ ⬝ᵥ b₀ = 1 ∧ b₁ ⬝ᵥ b₁ = 1 ∧
        2 < |(star (pureTwoQubit E) ⬝ᵥ
          (chshOp (pauliVec a₀) (pauliVec a₁) (pauliVec b₀) (pauliVec b₁) *ᵥ
            pureTwoQubit E)).re|) : E = 1 / 2 := by
  set c : ℝ := 2 * Real.sqrt (E * (1 - E))
  have hc0 : 0 ≤ c := by positivity
  by_contra hne
  have hc_lt : c < 1 := by
    have hprod : E * (1 - E) < 1 / 4 := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
    have : Real.sqrt (E * (1 - E)) < 1 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
    linarith
  set t : ℝ := (1 - c) / 2
  have ht_def : t = (1 - c) / 2 := rfl
  have ht0 : 0 < t := by linarith [ht_def]
  have ht1 : t ≤ 1 / 2 := by linarith [ht_def]
  set s : ℝ := Real.sqrt (1 - t ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hs_sq : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith)
  have hs_le1 : s ≤ 1 := by rw [Real.sqrt_le_one]; nlinarith
  let a₀ : Fin 3 → ℝ := ![s, t, 0]
  let a₁ : Fin 3 → ℝ := ![s, -t, 0]
  have ha0 : a₀ ⬝ᵥ a₀ = 1 := by simp [a₀, dotProduct, Fin.sum_univ_three]; nlinarith [hs_sq]
  have ha1 : a₁ ⬝ᵥ a₁ = 1 := by simp [a₁, dotProduct, Fin.sum_univ_three]; nlinarith [hs_sq]
  have ha_ne : a₀ ≠ a₁ := by
    intro h; have := congrFun h 1; simp [a₀, a₁] at this; linarith
  have ha_neg : a₀ ≠ -a₁ := by
    intro h; have := congrFun h 0; simp [a₀, a₁] at this; linarith
  rcases hall a₀ a₁ ha0 ha1 ha_ne ha_neg with ⟨b₀, b₁, hb0, hb1, hviol⟩
  rw [chsh_fixed_state_formula hE0 (by linarith) a₀ a₁ b₀ b₁] at hviol
  have hval_eq : (2 * Real.sqrt (E * (1 - E)) * (a₀ 0 + a₁ 0)) * b₀ 0 +
      (-(2 * Real.sqrt (E * (1 - E))) * (a₀ 1 + a₁ 1)) * b₀ 1 +
      (a₀ 2 + a₁ 2) * b₀ 2 +
      ((2 * Real.sqrt (E * (1 - E)) * (a₀ 0 - a₁ 0)) * b₁ 0 +
        (-(2 * Real.sqrt (E * (1 - E))) * (a₀ 1 - a₁ 1)) * b₁ 1 + (a₀ 2 - a₁ 2) * b₁ 2) =
      (2 * c * s) * b₀ 0 + (-(2 * c * t)) * b₁ 1 := by
    simp [a₀, a₁, c]; ring
  rw [hval_eq] at hviol
  have hb0_0 : |b₀ 0| ≤ 1 := by
    simp only [dotProduct, Fin.sum_univ_three] at hb0
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (b₀ 1), sq_nonneg (b₀ 2)]
  have hb1_1 : |b₁ 1| ≤ 1 := by
    simp only [dotProduct, Fin.sum_univ_three] at hb1
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (b₁ 0), sq_nonneg (b₁ 2)]
  have hval_le : |(2 * c * s) * b₀ 0 + (-(2 * c * t)) * b₁ 1| ≤ 2 * c * (s + t) := by
    have hcs_nn : 0 ≤ 2 * c * s := by positivity
    have hct_nn : 0 ≤ 2 * c * t := by positivity
    calc
      |(2 * c * s) * b₀ 0 + (-(2 * c * t)) * b₁ 1|
        ≤ |(2 * c * s) * b₀ 0| + |(-(2 * c * t)) * b₁ 1| := abs_add_le _ _
      _ = (2 * c * s) * |b₀ 0| + (2 * c * t) * |b₁ 1| := by
            rw [abs_mul (2 * c * s), abs_mul (-(2 * c * t)), abs_neg,
              abs_of_nonneg hcs_nn, abs_of_nonneg hct_nn]
      _ ≤ (2 * c * s) * 1 + (2 * c * t) * 1 := by nlinarith
      _ = 2 * c * (s + t) := by ring
  have h2cst : 2 * c * (s + t) ≤ 2 := by nlinarith [ht_def, hs_le1, hc0, hc_lt]
  linarith

private theorem corollary_3_fixed_state_mpr {a₀ a₁ : Fin 3 → ℝ}
    (ha0 : a₀ ⬝ᵥ a₀ = 1) (ha1 : a₁ ⬝ᵥ a₁ = 1) (hne : a₀ ≠ a₁) (hneg : a₀ ≠ -a₁) :
    ∃ b₀ b₁ : Fin 3 → ℝ, b₀ ⬝ᵥ b₀ = 1 ∧ b₁ ⬝ᵥ b₁ = 1 ∧
      2 < |(star (pureTwoQubit (1 / 2)) ⬝ᵥ
        (chshOp (pauliVec a₀) (pauliVec a₁) (pauliVec b₀) (pauliVec b₁) *ᵥ
          pureTwoQubit (1 / 2))).re| := by
  have hc1 : 2 * Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 := by
    have : (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]; norm_num
  have hsq3 : ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 ≤ 0 → x = 0 ∧ y = 0 ∧ z = 0 := by
    intro x y z h
    have hx : x ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg y, sq_nonneg z]) (sq_nonneg x)
    have hy : y ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg x, sq_nonneg z]) (sq_nonneg y)
    have hz : z ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg x, sq_nonneg y]) (sq_nonneg z)
    exact ⟨sq_eq_zero_iff.mp hx, sq_eq_zero_iff.mp hy, sq_eq_zero_iff.mp hz⟩
  have hp_pos : 0 < (a₀ 0 + a₁ 0) ^ 2 + (a₀ 1 + a₁ 1) ^ 2 + (a₀ 2 + a₁ 2) ^ 2 := by
    by_contra hle
    push Not at hle
    rcases hsq3 _ _ _ hle with ⟨h0, h1, h2⟩
    apply hneg
    ext i; fin_cases i
    · change a₀ 0 = -a₁ 0; linarith
    · change a₀ 1 = -a₁ 1; linarith
    · change a₀ 2 = -a₁ 2; linarith
  have hm_pos : 0 < (a₀ 0 - a₁ 0) ^ 2 + (a₀ 1 - a₁ 1) ^ 2 + (a₀ 2 - a₁ 2) ^ 2 := by
    by_contra hle
    push Not at hle
    rcases hsq3 _ _ _ hle with ⟨h0, h1, h2⟩
    apply hne
    ext i; fin_cases i
    · change a₀ 0 = a₁ 0; linarith
    · change a₀ 1 = a₁ 1; linarith
    · change a₀ 2 = a₁ 2; linarith
  obtain ⟨nPlus, hnP⟩ : ∃ n : ℝ,
      n = Real.sqrt ((a₀ 0 + a₁ 0) ^ 2 + (a₀ 1 + a₁ 1) ^ 2 + (a₀ 2 + a₁ 2) ^ 2) := ⟨_, rfl⟩
  obtain ⟨nMinus, hnM⟩ : ∃ n : ℝ,
      n = Real.sqrt ((a₀ 0 - a₁ 0) ^ 2 + (a₀ 1 - a₁ 1) ^ 2 + (a₀ 2 - a₁ 2) ^ 2) := ⟨_, rfl⟩
  have hnp_pos : 0 < nPlus := by rw [hnP]; exact Real.sqrt_pos.mpr hp_pos
  have hnm_pos : 0 < nMinus := by rw [hnM]; exact Real.sqrt_pos.mpr hm_pos
  have hp_sum : (a₀ 0 + a₁ 0) ^ 2 + (a₀ 1 + a₁ 1) ^ 2 + (a₀ 2 + a₁ 2) ^ 2 = nPlus ^ 2 := by
    rw [hnP, Real.sq_sqrt hp_pos.le]
  have hm_sum : (a₀ 0 - a₁ 0) ^ 2 + (a₀ 1 - a₁ 1) ^ 2 + (a₀ 2 - a₁ 2) ^ 2 = nMinus ^ 2 := by
    rw [hnM, Real.sq_sqrt hm_pos.le]
  have hpar : nPlus ^ 2 + nMinus ^ 2 = 4 := by
    simp only [dotProduct, Fin.sum_univ_three] at ha0 ha1
    linear_combination -hp_sum - hm_sum + 2 * ha0 + 2 * ha1
  let b₀ : Fin 3 → ℝ := ![(a₀ 0 + a₁ 0) / nPlus, -(a₀ 1 + a₁ 1) / nPlus, (a₀ 2 + a₁ 2) / nPlus]
  let b₁ : Fin 3 → ℝ := ![(a₀ 0 - a₁ 0) / nMinus, -(a₀ 1 - a₁ 1) / nMinus, (a₀ 2 - a₁ 2) / nMinus]
  refine ⟨b₀, b₁, ?_, ?_, ?_⟩
  · simp only [b₀, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    have hsq : (a₀ 0 + a₁ 0) / nPlus * ((a₀ 0 + a₁ 0) / nPlus) +
        -(a₀ 1 + a₁ 1) / nPlus * (-(a₀ 1 + a₁ 1) / nPlus) +
        (a₀ 2 + a₁ 2) / nPlus * ((a₀ 2 + a₁ 2) / nPlus) =
        ((a₀ 0 + a₁ 0) ^ 2 + (a₀ 1 + a₁ 1) ^ 2 + (a₀ 2 + a₁ 2) ^ 2) / nPlus ^ 2 := by ring
    rw [hsq, hp_sum, div_self (pow_ne_zero 2 hnp_pos.ne')]
  · simp only [b₁, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    have hsq : (a₀ 0 - a₁ 0) / nMinus * ((a₀ 0 - a₁ 0) / nMinus) +
        -(a₀ 1 - a₁ 1) / nMinus * (-(a₀ 1 - a₁ 1) / nMinus) +
        (a₀ 2 - a₁ 2) / nMinus * ((a₀ 2 - a₁ 2) / nMinus) =
        ((a₀ 0 - a₁ 0) ^ 2 + (a₀ 1 - a₁ 1) ^ 2 + (a₀ 2 - a₁ 2) ^ 2) / nMinus ^ 2 := by ring
    rw [hsq, hm_sum, div_self (pow_ne_zero 2 hnm_pos.ne')]
  · rw [chsh_fixed_state_formula (by norm_num) (by norm_num) a₀ a₁ b₀ b₁, hc1]
    simp only [b₀, b₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    have hp_eq : (1 * (a₀ 0 + a₁ 0)) * ((a₀ 0 + a₁ 0) / nPlus) +
        (-1 * (a₀ 1 + a₁ 1)) * (-(a₀ 1 + a₁ 1) / nPlus) +
        (a₀ 2 + a₁ 2) * ((a₀ 2 + a₁ 2) / nPlus) = nPlus := by
      have hlin : (1 * (a₀ 0 + a₁ 0)) * ((a₀ 0 + a₁ 0) / nPlus) +
          (-1 * (a₀ 1 + a₁ 1)) * (-(a₀ 1 + a₁ 1) / nPlus) +
          (a₀ 2 + a₁ 2) * ((a₀ 2 + a₁ 2) / nPlus) =
          ((a₀ 0 + a₁ 0) ^ 2 + (a₀ 1 + a₁ 1) ^ 2 + (a₀ 2 + a₁ 2) ^ 2) / nPlus := by ring
      rw [hlin, hp_sum, sq, mul_div_cancel_right₀ _ hnp_pos.ne']
    have hm_eq : (1 * (a₀ 0 - a₁ 0)) * ((a₀ 0 - a₁ 0) / nMinus) +
        (-1 * (a₀ 1 - a₁ 1)) * (-(a₀ 1 - a₁ 1) / nMinus) +
        (a₀ 2 - a₁ 2) * ((a₀ 2 - a₁ 2) / nMinus) = nMinus := by
      have hlin : (1 * (a₀ 0 - a₁ 0)) * ((a₀ 0 - a₁ 0) / nMinus) +
          (-1 * (a₀ 1 - a₁ 1)) * (-(a₀ 1 - a₁ 1) / nMinus) +
          (a₀ 2 - a₁ 2) * ((a₀ 2 - a₁ 2) / nMinus) =
          ((a₀ 0 - a₁ 0) ^ 2 + (a₀ 1 - a₁ 1) ^ 2 + (a₀ 2 - a₁ 2) ^ 2) / nMinus := by ring
      rw [hlin, hm_sum, sq, mul_div_cancel_right₀ _ hnm_pos.ne']
    rw [hp_eq, hm_eq, abs_of_pos (by linarith)]
    nlinarith [mul_pos hnp_pos hnm_pos]

/-- **Fixed-state Corollary 3 (exact iff without local unitary on Alice)**:
When the pure two-qubit state `|ψ(E)⟩ = √E |00⟩ + √(1 - E) |11⟩` is *fixed* (no local unitary
on Alice), every incompatible pair of qubit projective observables `(a₀ · σ, a₁ · σ)` on Alice
(`a₀ ≠ ±a₁`) admits a projective pair `(b₀ · σ, b₁ · σ)` on Bob violating CHSH
**if and only if** `E = 1/2` (maximally entangled). -/
theorem corollary_3_fixed_state_iff {E : ℝ} (hE0 : 0 ≤ E) (hE1 : E ≤ 1 / 2) :
    (∀ a₀ a₁ : Fin 3 → ℝ, a₀ ⬝ᵥ a₀ = 1 → a₁ ⬝ᵥ a₁ = 1 → a₀ ≠ a₁ → a₀ ≠ -a₁ →
      ∃ b₀ b₁ : Fin 3 → ℝ, b₀ ⬝ᵥ b₀ = 1 ∧ b₁ ⬝ᵥ b₁ = 1 ∧
        2 < |(star (pureTwoQubit E) ⬝ᵥ
          (chshOp (pauliVec a₀) (pauliVec a₁) (pauliVec b₀) (pauliVec b₁) *ᵥ
            pureTwoQubit E)).re|) ↔ E = 1 / 2 :=
  ⟨corollary_3_fixed_state_mp hE0 hE1,
   fun hE => by subst hE; intro a₀ a₁ ha0 ha1 hne hneg; exact corollary_3_fixed_state_mpr ha0 ha1 hne hneg⟩

end QatlibQuantumEntanglement.Papers.AllIncompat23
