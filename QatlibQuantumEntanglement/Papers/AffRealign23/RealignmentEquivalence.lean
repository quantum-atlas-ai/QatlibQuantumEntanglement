module

public import QatlibQuantumEntanglement.Papers.AffRealign23.AffinePositivity
public import QatlibQuantumEntanglement.Concepts.Separability.CorrelationTraceNorm
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Affine positive maps, entanglement witnesses, and realignment equivalence

Formalizes the full theoretical framework of Jannesary, Karimipour, and Chruściński,
*A class of entanglement witnesses and a realignment-like criterion* (`arXiv:2308.07019v6`):
- Orthonormal Hermitian operator bases `{Γ₀ = I_d / √d, Γ₁, …, Γ_{d²-1}}` and existence
  for every finite dimension `d ≥ 1` via generalized Gell-Mann matrices;
- Affine Bloch-vector maps `Φ` between unequal dimensions `d₁ → d₂`, trace-preservation
  and unitality characterizations, **Theorem 1** (Eq. (11)), **Corollary 1** (Eqs. (19)–(20)),
  **Proposition 2** (complete positivity via Choi matrix and Mehta's lemma, Eq. (27)),
  **Proposition 3** (mirrored witnesses, Eq. (34)), and **Example 3 / Appendix A** (Eq. (24));
- **Proposition 4** (CCNR, Eq. (38)), **Theorem 2** (weighted realignment criterion for
  separable states, Eqs. (39)–(40)), and **Theorem 3** (exact equivalence between the
  entanglement witness class of Eq. (11) and the `(0, 0)` de Vicente / realignment-like
  criterion `‖Q‖₁ ≤ √((d₁ - 1)(d₂ - 1) / (d₁ d₂))`, Eqs. (41)–(51)).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.AffRealign23

open Matrix Unitary
open QatlibQuantumEntanglement.Concepts.Separability.RectangularTraceNorm
open QatlibQuantumEntanglement.Concepts.Separability.CorrelationTraceNorm
open scoped ComplexOrder InnerProductSpace Kronecker

/-! ## Section 1: Orthonormal Hermitian Operator Bases (§2.1, Eqs. (2)–(4)) -/

/-- An orthonormal Hermitian basis of `M_d(ℂ)` split into `Γ₀ = I_d / √d` and `d² - 1`
traceless Hermitian operators `elem i`. -/
structure OrthonormalHermitianBasis (d : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  pos_dim : 0 < d
  card_eq : Fintype.card ι + 1 = d * d
  elem : ι → Matrix (Fin d) (Fin d) ℂ
  isHermitian : ∀ i, (elem i).IsHermitian
  trace_zero : ∀ i, (elem i).trace = 0
  orthonormal : ∀ i j, (elem i * elem j).trace = if i = j then 1 else 0

namespace OrthonormalHermitianBasis

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Normalized identity operator `Γ₀ = I_d / √d`. -/
noncomputable def elem0 (_B : OrthonormalHermitianBasis d ι) : Matrix (Fin d) (Fin d) ℂ :=
  (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)

/-- Full orthonormal Hermitian basis indexed by `Unit ⊕ ι`. -/
noncomputable def fullElem (B : OrthonormalHermitianBasis d ι) :
    Unit ⊕ ι → Matrix (Fin d) (Fin d) ℂ :=
  Sum.elim (fun _ => B.elem0) B.elem

theorem elem0_isHermitian (B : OrthonormalHermitianBasis d ι) : B.elem0.IsHermitian := by
  ext a b
  by_cases h : a = b
  · subst h
    simp [elem0, Matrix.conjTranspose_apply, Complex.conj_ofReal]
  · simp [elem0, Matrix.conjTranspose_apply, h, Ne.symm h]

theorem fullElem_isHermitian (B : OrthonormalHermitianBasis d ι) (α : Unit ⊕ ι) :
    (B.fullElem α).IsHermitian := by
  cases α with
  | inl u => exact B.elem0_isHermitian
  | inr i => exact B.isHermitian i

theorem elem0_trace (B : OrthonormalHermitianBasis d ι) :
    B.elem0.trace = (Real.sqrt (d : ℝ) : ℂ) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast B.pos_dim
  have hsq : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  simp only [elem0, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  have hcast : (d : ℂ) = (Real.sqrt (d : ℝ) : ℂ) * (Real.sqrt (d : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hd.le]
    push_cast; rfl
  rw [hcast]
  have hsqC : (Real.sqrt (d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsq
  push_cast
  field_simp [hsqC]

theorem elem0_mul_self_trace (B : OrthonormalHermitianBasis d ι) :
    (B.elem0 * B.elem0).trace = 1 := by
  have hd : (0 : ℝ) < d := by exact_mod_cast B.pos_dim
  have hsq : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  simp only [elem0, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  have hcast : (d : ℂ) = (Real.sqrt (d : ℝ) : ℂ) * (Real.sqrt (d : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hd.le]
    push_cast; rfl
  rw [hcast]
  have hsqC : (Real.sqrt (d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsq
  push_cast
  field_simp [hsqC]

theorem fullElem_orthonormal (B : OrthonormalHermitianBasis d ι) (α β : Unit ⊕ ι) :
    (B.fullElem α * B.fullElem β).trace = if α = β then 1 else 0 := by
  cases α with
  | inl u =>
    cases β with
    | inl v =>
      cases u; cases v
      simpa [fullElem] using B.elem0_mul_self_trace
    | inr j =>
      simp [fullElem, elem0, Matrix.trace_smul, B.trace_zero j]
  | inr i =>
    cases β with
    | inl v =>
      simp [fullElem, elem0, Matrix.trace_smul, B.trace_zero i]
    | inr j =>
      simpa [fullElem] using B.orthonormal i j

theorem fullElem_transpose_orthonormal (B : OrthonormalHermitianBasis d ι) (α β : Unit ⊕ ι) :
    ((B.fullElem α)ᵀ * (B.fullElem β)ᵀ).trace = if α = β then 1 else 0 := by
  have h : ((B.fullElem α)ᵀ * (B.fullElem β)ᵀ).trace = (B.fullElem β * B.fullElem α).trace := by
    rw [← Matrix.transpose_mul, Matrix.trace_transpose]
  rw [h, B.fullElem_orthonormal]
  by_cases hab : α = β
  · subst hab; simp
  · simp [hab, Ne.symm hab]

/-- Completeness of an orthonormal Hermitian basis in `M_d(ℂ)`. -/
theorem fullElem_expansion (B : OrthonormalHermitianBasis d ι) (X : Matrix (Fin d) (Fin d) ℂ) :
    X = ∑ α : Unit ⊕ ι, (B.fullElem α * X).trace • B.fullElem α := by
  let T : (Unit ⊕ ι → ℂ) →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
    { toFun := fun c => ∑ α, c α • B.fullElem α
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hInj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    funext β
    have h0 : (B.fullElem β * T c).trace = 0 := by rw [hc, Matrix.mul_zero, Matrix.trace_zero]
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_sum, Matrix.mul_smul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, B.fullElem_orthonormal,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h0
    exact h0
  have hfin : Module.finrank ℂ (Unit ⊕ ι → ℂ) = Module.finrank ℂ (Matrix (Fin d) (Fin d) ℂ) := by
    rw [Module.finrank_pi, Module.finrank_matrix, Module.finrank_self, mul_one,
      Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    have hc := B.card_eq
    omega
  have hSurj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hInj
  obtain ⟨c, rfl⟩ := hSurj X
  refine Finset.sum_congr rfl fun β _ => ?_
  congr 1
  simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_sum, Matrix.mul_smul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, B.fullElem_orthonormal,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Trace of the product of two Hermitian matrices is real. -/
theorem trace_mul_hermitian_real {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((A * B).trace.re : ℂ) = (A * B).trace := by
  have hstar : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_re.mp hstar

/-- Real trace coordinate `x₀ = Tr(Γ₀ X) = Tr(X) / √d`. -/
noncomputable def traceCoord (B : OrthonormalHermitianBasis d ι) (X : Matrix (Fin d) (Fin d) ℂ) :
    ℝ :=
  (B.elem0 * X).trace.re

/-- Generalized Bloch vector `x = (Tr(Γ₁ X), …, Tr(Γ_{d²-1} X))` in `ℝ^{d²-1}`. -/
noncomputable def blochVec (B : OrthonormalHermitianBasis d ι) (X : Matrix (Fin d) (Fin d) ℂ) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => (B.elem i * X).trace.re)

theorem traceCoord_eq_div_sqrt (B : OrthonormalHermitianBasis d ι) (X : Matrix (Fin d) (Fin d) ℂ) :
    B.traceCoord X = X.trace.re / Real.sqrt (d : ℝ) := by
  simp only [traceCoord, elem0, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, div_eq_inv_mul]

theorem trace_re_eq_sqrt_mul_traceCoord (B : OrthonormalHermitianBasis d ι)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    X.trace.re = Real.sqrt (d : ℝ) * B.traceCoord X := by
  have hd : (0 : ℝ) < d := by exact_mod_cast B.pos_dim
  have hsq : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  rw [traceCoord_eq_div_sqrt]
  field_simp [hsq]

/-- Parseval purity identity `Tr(X²) = x₀² + ‖x‖²` for any Hermitian matrix `X`. -/
theorem trace_sq_re_eq_coords (B : OrthonormalHermitianBasis d ι)
    {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian) :
    (X * X).trace.re = B.traceCoord X ^ 2 + ‖B.blochVec X‖ ^ 2 := by
  have hexp := B.fullElem_expansion X
  have hC : (X * X).trace = ∑ α : Unit ⊕ ι, (B.fullElem α * X).trace ^ 2 := by
    conv_lhs => arg 1; arg 1; rw [hexp]
    rw [Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, sq]
  have hre : (X * X).trace.re = ∑ α : Unit ⊕ ι, ((B.fullElem α * X).trace.re) ^ 2 := by
    rw [hC, Complex.re_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hreal := trace_mul_hermitian_real (B.fullElem_isHermitian α) hX
    rw [← hreal]
    simp [← Complex.ofReal_pow]
  rw [hre, Fintype.sum_sum_type, Fintype.sum_unique, EuclideanSpace.norm_sq_eq]
  simp [traceCoord, blochVec, fullElem, Real.norm_eq_abs, sq_abs]

/-- Generalized Bloch radius bound `‖x‖ ≤ x₀ √(d - 1)` for every positive semidefinite `X`. -/
theorem blochVec_norm_le_of_posSemidef (B : OrthonormalHermitianBasis d ι)
    {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosSemidef) :
    ‖B.blochVec X‖ ≤ B.traceCoord X * Real.sqrt ((d : ℝ) - 1) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast B.pos_dim
  have hx0_nonneg : 0 ≤ B.traceCoord X := by
    rw [traceCoord_eq_div_sqrt]
    exact div_nonneg (RCLike.nonneg_iff.mp hX.trace_nonneg).1 (Real.sqrt_nonneg _)
  have hpurity : (X * X).trace.re ≤ (X.trace.re) ^ 2 := by
    have hH := hX.1
    have htr : X.trace.re = ∑ i, hH.eigenvalues i := by
      simpa using congrArg Complex.re hH.trace_eq_sum_eigenvalues
    have hsq : (X * X).trace.re = ∑ i, hH.eigenvalues i ^ 2 := by
      let U := hH.eigenvectorUnitary
      let M := Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))
      have hdiag : X = conjStarAlgAut ℂ _ U M := hH.spectral_theorem
      have hM : X * X = conjStarAlgAut ℂ _ U (M * M) := by
        rw [map_mul, ← hdiag]
      rw [hM, conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
        one_mul, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
      change (∑ i, (hH.eigenvalues i : ℂ) * (hH.eigenvalues i : ℂ)).re = _
      simp [← Complex.ofReal_mul, sq]
    rw [hsq, htr]
    have hnn : ∀ i, 0 ≤ hH.eigenvalues i := hX.eigenvalues_nonneg
    have hle : ∑ i, hH.eigenvalues i ^ 2 ≤ (∑ i, hH.eigenvalues i) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
      have hsub : ∑ i : Fin d, hH.eigenvalues i ^ 2 =
          ∑ i : Fin d, ∑ j : Fin d, if i = j then hH.eigenvalues i * hH.eigenvalues j else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [sq]
      rw [hsub]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (hnn i) (hnn j)
    exact hle
  rw [B.trace_sq_re_eq_coords hX.1, B.trace_re_eq_sqrt_mul_traceCoord X, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg d)] at hpurity
  have hnorm_sq : ‖B.blochVec X‖ ^ 2 ≤ (B.traceCoord X * Real.sqrt ((d : ℝ) - 1)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hd1)]
    nlinarith
  have hR_nn : 0 ≤ B.traceCoord X * Real.sqrt ((d : ℝ) - 1) :=
    mul_nonneg hx0_nonneg (Real.sqrt_nonneg _)
  nlinarith [norm_nonneg (B.blochVec X), hR_nn, hnorm_sq]

/-- Exact rank-1 Bloch sphere relation `‖x‖² = x₀² (d - 1)` (Eq. (3)). -/
theorem blochVec_norm_sq_rankOne (B : OrthonormalHermitianBasis d ι) (v : Fin d → ℂ) :
    ‖B.blochVec (Matrix.vecMulVec v (star v))‖ ^ 2 =
      B.traceCoord (Matrix.vecMulVec v (star v)) ^ 2 * ((d : ℝ) - 1) := by
  let X := Matrix.vecMulVec v (star v)
  have hX : X.IsHermitian := by
    ext a b
    simp [X, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  have htr_sq : (X * X).trace = X.trace ^ 2 := by
    have hmul : X * X = X.trace • X := by
      ext a b
      simp only [X, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.trace, Matrix.diag]
      calc ∑ k : Fin d, v a * star (v k) * (v k * star (v b))
          = (∑ k : Fin d, v k * star (v k)) * (v a * star (v b)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = _ := rfl
    rw [hmul, Matrix.trace_smul, smul_eq_mul, sq]
  have htr_real : (X.trace.re : ℂ) = X.trace := by
    have h1 := trace_mul_hermitian_real (Matrix.isHermitian_one (n := Fin d) (α := ℂ)) hX
    simpa using h1
  have hpurity : (X * X).trace.re = (X.trace.re) ^ 2 := by
    rw [htr_sq, ← htr_real]
    simp [← Complex.ofReal_pow]
  rw [B.trace_sq_re_eq_coords hX, B.trace_re_eq_sqrt_mul_traceCoord X, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg d)] at hpurity
  linarith

end OrthonormalHermitianBasis

/-! ### Existence of orthonormal Hermitian bases via generalized Gell-Mann matrices -/

section GellMannExistence

private noncomputable def gellMannSym (d : ℕ) (p : {p : Fin d × Fin d // p.1 < p.2}) :
    Matrix (Fin d) (Fin d) ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    (Matrix.of fun a b =>
      (if a = p.1.1 ∧ b = p.1.2 then (1 : ℂ) else 0) +
      (if a = p.1.2 ∧ b = p.1.1 then (1 : ℂ) else 0))

private noncomputable def gellMannAnti (d : ℕ) (p : {p : Fin d × Fin d // p.1 < p.2}) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.I) •
    (Matrix.of fun a b =>
      (if a = p.1.2 ∧ b = p.1.1 then (1 : ℂ) else 0) -
      (if a = p.1.1 ∧ b = p.1.2 then (1 : ℂ) else 0))

private noncomputable def gellMannDiag (d : ℕ) (k : Fin (d - 1)) :
    Matrix (Fin d) (Fin d) ℂ :=
  let m : ℕ := k.1 + 1
  let c : ℝ := (Real.sqrt ((m : ℝ) * ((m : ℝ) + 1)))⁻¹
  Matrix.diagonal fun j : Fin d =>
    if j.1 < m then (c : ℂ)
    else if j.1 = m then (-((m : ℝ) * c) : ℂ)
    else 0

private theorem gellMannSym_isHermitian (d : ℕ) (p : {p : Fin d × Fin d // p.1 < p.2}) :
    (gellMannSym d p).IsHermitian := by
  ext a b
  simp only [gellMannSym, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, star_mul', star_add, Complex.star_def, Complex.conj_ofReal]
  congr 1
  by_cases h1 : b = p.1.1 ∧ a = p.1.2 <;> by_cases h2 : b = p.1.2 ∧ a = p.1.1
  · exfalso; exact p.2.ne (h1.1.symm.trans h2.1)
  · simp [h1.1, h1.2, Ne.symm p.2.ne]
  · simp [h2.1, h2.2, p.2.ne]
  · have h3 : ¬ (a = p.1.1 ∧ b = p.1.2) := fun ⟨ha, hb⟩ => h2 ⟨hb, ha⟩
    have h4 : ¬ (a = p.1.2 ∧ b = p.1.1) := fun ⟨ha, hb⟩ => h1 ⟨hb, ha⟩
    simp [h1, h2, h3, h4]

private theorem gellMannAnti_isHermitian (d : ℕ) (p : {p : Fin d × Fin d // p.1 < p.2}) :
    (gellMannAnti d p).IsHermitian := by
  ext a b
  simp only [gellMannAnti, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, star_mul', star_sub, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  by_cases h1 : b = p.1.1 ∧ a = p.1.2 <;> by_cases h2 : b = p.1.2 ∧ a = p.1.1
  · exfalso; exact p.2.ne (h1.1.symm.trans h2.1)
  · simp [h1.1, h1.2, Ne.symm p.2.ne]
  · simp [h2.1, h2.2, p.2.ne]
  · have h3 : ¬ (a = p.1.1 ∧ b = p.1.2) := fun ⟨ha, hb⟩ => h2 ⟨hb, ha⟩
    have h4 : ¬ (a = p.1.2 ∧ b = p.1.1) := fun ⟨ha, hb⟩ => h1 ⟨hb, ha⟩
    simp [h1, h2, h3, h4]

private theorem gellMannDiag_isHermitian (d : ℕ) (k : Fin (d - 1)) :
    (gellMannDiag d k).IsHermitian := by
  ext a b
  by_cases h : a = b
  · subst h
    simp only [gellMannDiag, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
    split_ifs <;> simp [Complex.conj_ofReal]
  · simp [gellMannDiag, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ h,
      Matrix.diagonal_apply_ne _ (Ne.symm h)]

private theorem gellMannSym_trace (d : ℕ) (p : {p : Fin d × Fin d // p.1 < p.2}) :
    (gellMannSym d p).trace = 0 := by
  simp only [gellMannSym, Matrix.trace_smul, smul_eq_mul]
  convert mul_zero _
  change ∑ i : Fin d,
    ((if i = p.1.1 ∧ i = p.1.2 then (1 : ℂ) else 0) +
     (if i = p.1.2 ∧ i = p.1.1 then (1 : ℂ) else 0)) = 0
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : ¬ (i = p.1.1 ∧ i = p.1.2) := fun ⟨h1, h2⟩ => p.2.ne (h1.symm.trans h2)
  have h2 : ¬ (i = p.1.2 ∧ i = p.1.1) := fun ⟨h1, h2⟩ => p.2.ne (h2.symm.trans h1)
  simp [h1, h2]

private theorem gellMannAnti_trace (d : ℕ) (p : {p : Fin d × Fin d // p.1 < p.2}) :
    (gellMannAnti d p).trace = 0 := by
  simp only [gellMannAnti, Matrix.trace_smul, smul_eq_mul]
  convert mul_zero _
  change ∑ i : Fin d,
    ((if i = p.1.2 ∧ i = p.1.1 then (1 : ℂ) else 0) -
     (if i = p.1.1 ∧ i = p.1.2 then (1 : ℂ) else 0)) = 0
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : ¬ (i = p.1.1 ∧ i = p.1.2) := fun ⟨h1, h2⟩ => p.2.ne (h1.symm.trans h2)
  have h2 : ¬ (i = p.1.2 ∧ i = p.1.1) := fun ⟨h1, h2⟩ => p.2.ne (h2.symm.trans h1)
  simp [h1, h2]

private theorem card_fin_lt (d m : ℕ) (hm : m ≤ d) :
    (Finset.univ.filter fun j : Fin d => j.1 < m).card = m := by
  have h : Finset.univ.filter (fun j : Fin d => j.1 < m) =
      (Finset.range m).attach.image (fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hm⟩) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
      Fin.ext_iff, Subtype.exists, Finset.mem_range]
    exact ⟨fun hj => ⟨j.1, hj, rfl⟩, fun ⟨_, ha, hja⟩ => hja ▸ ha⟩
  rw [h, Finset.card_image_of_injective]
  · simp
  · intro x y hxy
    exact Subtype.ext (congrArg Fin.val hxy)

private theorem gellMannDiag_trace (d : ℕ) (k : Fin (d - 1)) :
    (gellMannDiag d k).trace = 0 := by
  set m : ℕ := k.1 + 1
  set c : ℝ := (Real.sqrt ((m : ℝ) * ((m : ℝ) + 1)))⁻¹
  have hm_lt : m < d := by omega
  let mFin : Fin d := ⟨m, hm_lt⟩
  simp only [gellMannDiag, Matrix.trace_diagonal]
  have hsum : ∑ j : Fin d,
      (if j.1 < m then (c : ℂ) else if j.1 = m then (-((m : ℝ) * c) : ℂ) else 0) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 < m), (c : ℂ)) +
      (-((m : ℝ) * c) : ℂ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ mFin)]
    have hm_nlt : ¬ mFin.1 < m := Nat.lt_irrefl m
    have hm_eq : mFin.1 = m := rfl
    rw [ite_eq_right_iff.mpr (fun h => absurd h hm_nlt),
      ite_eq_left_iff.mpr (fun h => absurd hm_eq h), add_comm]
    congr 1
    have hterm : ∀ x ∈ Finset.univ.erase mFin,
        (if x.1 < m then (c : ℂ) else if x.1 = m then (-((m : ℝ) * c) : ℂ) else 0) =
        if x.1 < m then (c : ℂ) else 0 := by
      intro x hx
      have hne : x.1 ≠ m := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
      by_cases hlt : x.1 < m <;> simp [hlt, hne]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and, ne_eq,
      Fin.ext_iff]
    exact ⟨fun h => h.2, fun h => ⟨Nat.ne_of_lt h, h⟩⟩
  rw [hsum, Finset.sum_const, card_fin_lt d m hm_lt.le, nsmul_eq_mul]
  push_cast
  ring

private theorem gellMannSym_orthonormal (d : ℕ) (p q : {p : Fin d × Fin d // p.1 < p.2}) :
    (gellMannSym d p * gellMannSym d q).trace = if p = q then 1 else 0 := by
  have h2 : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; rfl
  unfold gellMannSym
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, h2, Matrix.trace_smul, smul_eq_mul]
  have hsum : (Matrix.of (fun a b : Fin d =>
      (if a = p.1.1 ∧ b = p.1.2 then (1 : ℂ) else 0) +
      (if a = p.1.2 ∧ b = p.1.1 then (1 : ℂ) else 0)) *
    Matrix.of (fun a b : Fin d =>
      (if a = q.1.1 ∧ b = q.1.2 then (1 : ℂ) else 0) +
      (if a = q.1.2 ∧ b = q.1.1 then (1 : ℂ) else 0))).trace =
      if p = q then 2 else 0 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte]
      have hterm : ∀ i j : Fin d,
          ((if i = p.1.1 ∧ j = p.1.2 then (1 : ℂ) else 0) +
           (if i = p.1.2 ∧ j = p.1.1 then (1 : ℂ) else 0)) *
          ((if j = p.1.1 ∧ i = p.1.2 then (1 : ℂ) else 0) +
           (if j = p.1.2 ∧ i = p.1.1 then (1 : ℂ) else 0)) =
          (if i = p.1.1 ∧ j = p.1.2 then (1 : ℂ) else 0) +
          (if i = p.1.2 ∧ j = p.1.1 then (1 : ℂ) else 0) := by
        intro i j
        by_cases h1 : i = p.1.1 ∧ j = p.1.2
        · rcases h1 with ⟨rfl, rfl⟩
          simp [p.2.ne, Ne.symm p.2.ne]
        · by_cases h2' : i = p.1.2 ∧ j = p.1.1
          · rcases h2' with ⟨rfl, rfl⟩
            simp [p.2.ne, Ne.symm p.2.ne]
          · simp only [h1, h2', ↓reduceIte, add_zero, zero_mul]
      simp_rw [hterm, Finset.sum_add_distrib]
      have s1 : (∑ i : Fin d, ∑ j : Fin d, if i = p.1.1 ∧ j = p.1.2 then (1 : ℂ) else 0) = 1 := by
        simp [ite_and]
      have s2 : (∑ i : Fin d, ∑ j : Fin d, if i = p.1.2 ∧ j = p.1.1 then (1 : ℂ) else 0) = 1 := by
        simp [ite_and]
      rw [s1, s2]; norm_num
    · simp only [hpq, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases h1 : i = p.1.1 ∧ j = p.1.2
      · rcases h1 with ⟨rfl, rfl⟩
        have h3 : ¬ (p.1.2 = q.1.1 ∧ p.1.1 = q.1.2) := fun h =>
          lt_asymm p.2 (by rw [h.1, h.2]; exact q.2)
        have h4 : ¬ (p.1.2 = q.1.2 ∧ p.1.1 = q.1.1) := fun h =>
          hpq (Subtype.ext (Prod.ext h.2 h.1))
        simp [p.2.ne, h3, h4]
      · by_cases h2' : i = p.1.2 ∧ j = p.1.1
        · rcases h2' with ⟨rfl, rfl⟩
          have h3 : ¬ (p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) := fun h =>
            hpq (Subtype.ext (Prod.ext h.1 h.2))
          have h4 : ¬ (p.1.1 = q.1.2 ∧ p.1.2 = q.1.1) := fun h =>
            lt_asymm p.2 (by rw [h.1, h.2]; exact q.2)
          simp [p.2.ne, h3, h4]
        · simp only [h1, h2', ↓reduceIte, add_zero, zero_mul]
  rw [hsum]
  split_ifs <;> norm_num

private theorem gellMannAnti_orthonormal (d : ℕ) (p q : {p : Fin d × Fin d // p.1 < p.2}) :
    (gellMannAnti d p * gellMannAnti d q).trace = if p = q then 1 else 0 := by
  have h2 : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.I) *
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.I) = -((2 : ℂ)⁻¹) := by
    have hsq : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = (2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast; rfl
    calc ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.I) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.I)
        = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * (Complex.I * Complex.I) := by ring
      _ = (2 : ℂ)⁻¹ * (-1) := by rw [hsq, Complex.I_mul_I]
      _ = -(2 : ℂ)⁻¹ := by ring
  unfold gellMannAnti
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, h2, Matrix.trace_smul, smul_eq_mul]
  have hsum : (Matrix.of (fun a b : Fin d =>
      (if a = p.1.2 ∧ b = p.1.1 then (1 : ℂ) else 0) -
      (if a = p.1.1 ∧ b = p.1.2 then (1 : ℂ) else 0)) *
    Matrix.of (fun a b : Fin d =>
      (if a = q.1.2 ∧ b = q.1.1 then (1 : ℂ) else 0) -
      (if a = q.1.1 ∧ b = q.1.2 then (1 : ℂ) else 0))).trace =
      if p = q then -2 else 0 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte]
      have hterm : ∀ i j : Fin d,
          ((if i = p.1.2 ∧ j = p.1.1 then (1 : ℂ) else 0) -
           (if i = p.1.1 ∧ j = p.1.2 then (1 : ℂ) else 0)) *
          ((if j = p.1.2 ∧ i = p.1.1 then (1 : ℂ) else 0) -
           (if j = p.1.1 ∧ i = p.1.2 then (1 : ℂ) else 0)) =
          -(if i = p.1.1 ∧ j = p.1.2 then (1 : ℂ) else 0) -
           (if i = p.1.2 ∧ j = p.1.1 then (1 : ℂ) else 0) := by
        intro i j
        by_cases h1 : i = p.1.1 ∧ j = p.1.2
        · rcases h1 with ⟨rfl, rfl⟩
          simp [p.2.ne, Ne.symm p.2.ne]
        · by_cases h2' : i = p.1.2 ∧ j = p.1.1
          · rcases h2' with ⟨rfl, rfl⟩
            simp [p.2.ne, Ne.symm p.2.ne]
          · simp only [h1, h2', ↓reduceIte, sub_zero, neg_zero, zero_mul]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      have s1 : (∑ i : Fin d, ∑ j : Fin d, if i = p.1.1 ∧ j = p.1.2 then (1 : ℂ) else 0) = 1 := by
        simp [ite_and]
      have s2 : (∑ i : Fin d, ∑ j : Fin d, if i = p.1.2 ∧ j = p.1.1 then (1 : ℂ) else 0) = 1 := by
        simp [ite_and]
      rw [s1, s2]; norm_num
    · simp only [hpq, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases h1 : i = p.1.1 ∧ j = p.1.2
      · rcases h1 with ⟨rfl, rfl⟩
        have h3 : ¬ (p.1.2 = q.1.1 ∧ p.1.1 = q.1.2) := fun h =>
          lt_asymm p.2 (by rw [h.1, h.2]; exact q.2)
        have h4 : ¬ (p.1.2 = q.1.2 ∧ p.1.1 = q.1.1) := fun h =>
          hpq (Subtype.ext (Prod.ext h.2 h.1))
        simp [p.2.ne, h3, h4]
      · by_cases h2' : i = p.1.2 ∧ j = p.1.1
        · rcases h2' with ⟨rfl, rfl⟩
          have h3 : ¬ (p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) := fun h =>
            hpq (Subtype.ext (Prod.ext h.1 h.2))
          have h4 : ¬ (p.1.1 = q.1.2 ∧ p.1.2 = q.1.1) := fun h =>
            lt_asymm p.2 (by rw [h.1, h.2]; exact q.2)
          simp [p.2.ne, h3, h4]
        · simp only [h1, h2', ↓reduceIte, sub_zero, zero_mul]
  rw [hsum]
  split_ifs <;> norm_num

private theorem gellMannSym_anti_ortho (d : ℕ) (p q : {p : Fin d × Fin d // p.1 < p.2}) :
    (gellMannSym d p * gellMannAnti d q).trace = 0 := by
  have hsymT : (gellMannSym d p)ᵀ = gellMannSym d p := by
    ext a b
    simp only [gellMannSym, Matrix.smul_apply, Matrix.transpose_apply, Matrix.of_apply]
    congr 1
    by_cases h1 : b = p.1.1 ∧ a = p.1.2 <;> by_cases h2 : b = p.1.2 ∧ a = p.1.1
    · exfalso; exact p.2.ne (h1.1.symm.trans h2.1)
    · simp [h1.1, h1.2, Ne.symm p.2.ne]
    · simp [h2.1, h2.2, p.2.ne]
    · have h3 : ¬ (a = p.1.1 ∧ b = p.1.2) := fun ⟨ha, hb⟩ => h2 ⟨hb, ha⟩
      have h4 : ¬ (a = p.1.2 ∧ b = p.1.1) := fun ⟨ha, hb⟩ => h1 ⟨hb, ha⟩
      simp [h1, h2, h3, h4]
  have hantiT : (gellMannAnti d q)ᵀ = -(gellMannAnti d q) := by
    ext a b
    simp only [gellMannAnti, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]
    by_cases h1 : b = q.1.1 ∧ a = q.1.2 <;> by_cases h2 : b = q.1.2 ∧ a = q.1.1
    · exfalso; exact q.2.ne (h1.1.symm.trans h2.1)
    · simp [h1.1, h1.2, Ne.symm q.2.ne]
    · simp [h2.1, h2.2, q.2.ne]
    · have h3 : ¬ (a = q.1.1 ∧ b = q.1.2) := fun ⟨ha, hb⟩ => h2 ⟨hb, ha⟩
      have h4 : ¬ (a = q.1.2 ∧ b = q.1.1) := fun ⟨ha, hb⟩ => h1 ⟨hb, ha⟩
      simp [h1, h2, h3, h4]
  have htr : (gellMannSym d p * gellMannAnti d q).trace =
      -((gellMannSym d p * gellMannAnti d q).trace) := by
    calc (gellMannSym d p * gellMannAnti d q).trace
        = ((gellMannSym d p * gellMannAnti d q)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = ((gellMannAnti d q)ᵀ * (gellMannSym d p)ᵀ).trace := by rw [Matrix.transpose_mul]
      _ = (-(gellMannAnti d q) * gellMannSym d p).trace := by rw [hantiT, hsymT]
      _ = -((gellMannAnti d q * gellMannSym d p).trace) := by rw [Matrix.neg_mul, Matrix.trace_neg]
      _ = -((gellMannSym d p * gellMannAnti d q).trace) := by rw [Matrix.trace_mul_comm]
  have h2 : (2 : ℂ) * (gellMannSym d p * gellMannAnti d q).trace = 0 := by
    linear_combination htr
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private theorem gellMannDiag_orthonormal (d : ℕ) (k l : Fin (d - 1)) :
    (gellMannDiag d k * gellMannDiag d l).trace = if k = l then 1 else 0 := by
  have aux : ∀ a b : Fin (d - 1), a ≤ b →
      (gellMannDiag d a * gellMannDiag d b).trace = if a = b then 1 else 0 := by
    intro a b hab
    set ma : ℕ := a.1 + 1
    set mb : ℕ := b.1 + 1
    set ca : ℝ := (Real.sqrt ((ma : ℝ) * ((ma : ℝ) + 1)))⁻¹
    set cb : ℝ := (Real.sqrt ((mb : ℝ) * ((mb : ℝ) + 1)))⁻¹
    have hma_lt : ma < d := by omega
    have hmb_lt : mb < d := by omega
    simp only [gellMannDiag, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    by_cases heq : a = b
    · subst heq
      simp only [↓reduceIte]
      let mFin : Fin d := ⟨ma, hma_lt⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ mFin)]
      have hterm : ∀ j ∈ Finset.univ.erase mFin,
          (if j.1 < ma then (ca : ℂ) else if j.1 = ma then (-((ma : ℝ) * ca) : ℂ) else 0) *
          (if j.1 < ma then (ca : ℂ) else if j.1 = ma then (-((ma : ℝ) * ca) : ℂ) else 0) =
          if j.1 < ma then ((ca * ca : ℝ) : ℂ) else 0 := by
        intro j hj
        have hne : j.1 ≠ ma := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        by_cases hlt : j.1 < ma <;> simp [hlt, hne]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hfilt : (Finset.univ.erase mFin).filter (fun j : Fin d => j.1 < ma) =
          Finset.univ.filter (fun j : Fin d => j.1 < ma) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and, ne_eq,
          Fin.ext_iff]
        exact ⟨fun h => h.2, fun h => ⟨Nat.ne_of_lt h, h⟩⟩
      rw [hfilt, Finset.sum_const, card_fin_lt d ma hma_lt.le, nsmul_eq_mul]
      have hm_nlt : ¬ mFin.1 < ma := Nat.lt_irrefl ma
      have hm_eq : mFin.1 = ma := rfl
      change (if mFin.1 < ma then (ca : ℂ) else if mFin.1 = ma then (-((ma : ℝ) * ca) : ℂ) else 0) *
          (if mFin.1 < ma then (ca : ℂ) else if mFin.1 = ma then (-((ma : ℝ) * ca) : ℂ) else 0) +
          (ma : ℂ) * ((ca * ca : ℝ) : ℂ) = 1
      rw [ite_eq_right_iff.mpr (fun h => absurd h hm_nlt),
        ite_eq_left_iff.mpr (fun h => absurd hm_eq h)]
      have hca_sq : (ca : ℂ) * (ca : ℂ) = (((ma : ℝ) * ((ma : ℝ) + 1))⁻¹ : ℂ) := by
        have hpos : (0 : ℝ) ≤ (ma : ℝ) * ((ma : ℝ) + 1) := by positivity
        rw [← Complex.ofReal_mul]
        change ((ca * ca : ℝ) : ℂ) = _
        have : ca * ca = ((ma : ℝ) * ((ma : ℝ) + 1))⁻¹ := by
          simp only [ca, ← mul_inv, Real.mul_self_sqrt hpos]
        rw [this]; push_cast; rfl
      have hdenom : ((ma : ℂ) * ((ma : ℂ) + 1)) ≠ 0 := by
        have h1 : (ma : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero a.1)
        have h2 : (ma : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero ma)
        exact mul_ne_zero h1 h2
      push_cast
      calc (-((ma : ℂ) * (ca : ℂ)) * -((ma : ℂ) * (ca : ℂ))) +
            (ma : ℂ) * ((ca : ℂ) * (ca : ℂ))
          = ((ma : ℂ) * ((ma : ℂ) + 1)) * ((ca : ℂ) * (ca : ℂ)) := by ring
        _ = ((ma : ℂ) * ((ma : ℂ) + 1)) * (((ma : ℂ) * ((ma : ℂ) + 1))⁻¹) := by
            rw [hca_sq]; push_cast; rfl
        _ = 1 := mul_inv_cancel₀ hdenom
    · simp only [heq, ↓reduceIte]
      have hlt_ab : ma < mb := by
        have : a.1 < b.1 := lt_of_le_of_ne hab (fun h => heq (Fin.ext h))
        omega
      let mFin : Fin d := ⟨ma, hma_lt⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ mFin)]
      have hterm : ∀ j ∈ Finset.univ.erase mFin,
          (if j.1 < ma then (ca : ℂ) else if j.1 = ma then (-((ma : ℝ) * ca) : ℂ) else 0) *
          (if j.1 < mb then (cb : ℂ) else if j.1 = mb then (-((mb : ℝ) * cb) : ℂ) else 0) =
          if j.1 < ma then ((ca * cb : ℝ) : ℂ) else 0 := by
        intro j hj
        have hne : j.1 ≠ ma := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        by_cases hlt : j.1 < ma
        · have hlt2 : j.1 < mb := lt_trans hlt hlt_ab
          simp [hlt, hlt2]
        · simp [hlt, hne]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hfilt : (Finset.univ.erase mFin).filter (fun j : Fin d => j.1 < ma) =
          Finset.univ.filter (fun j : Fin d => j.1 < ma) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and, ne_eq,
          Fin.ext_iff]
        exact ⟨fun h => h.2, fun h => ⟨Nat.ne_of_lt h, h⟩⟩
      rw [hfilt, Finset.sum_const, card_fin_lt d ma hma_lt.le, nsmul_eq_mul]
      have hm_nlt : ¬ mFin.1 < ma := Nat.lt_irrefl ma
      have hm_eq : mFin.1 = ma := rfl
      have hm_ltb : mFin.1 < mb := hlt_ab
      change (if mFin.1 < ma then (ca : ℂ) else if mFin.1 = ma then (-((ma : ℝ) * ca) : ℂ) else 0) *
          (if mFin.1 < mb then (cb : ℂ) else if mFin.1 = mb then (-((mb : ℝ) * cb) : ℂ) else 0) +
          (ma : ℂ) * ((ca * cb : ℝ) : ℂ) = 0
      rw [ite_eq_right_iff.mpr (fun h => absurd h hm_nlt),
        ite_eq_left_iff.mpr (fun h => absurd hm_eq h),
        ite_eq_left_iff.mpr (fun h => absurd hm_ltb h)]
      push_cast; ring
  rcases le_total k l with hkl | hlk
  · exact aux k l hkl
  · rw [Matrix.trace_mul_comm, aux l k hlk]
    by_cases h : l = k
    · subst h; simp
    · simp [h, Ne.symm h]

private theorem gellMannOff_diag_ortho (d : ℕ) (M : Matrix (Fin d) (Fin d) ℂ)
    (hdiag0 : ∀ i, M i i = 0) (k : Fin (d - 1)) :
    (M * gellMannDiag d k).trace = 0 := by
  simp only [gellMannDiag, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hdiag0 i]; split_ifs <;> simp

private theorem card_off_pairs (d : ℕ) :
    2 * Fintype.card {p : Fin d × Fin d // p.1 < p.2} + d = d * d := by
  have hsplit : Fintype.card (Fin d × Fin d) =
      Fintype.card {p : Fin d × Fin d // p.1 < p.2} +
      Fintype.card {p : Fin d × Fin d // p.1 = p.2} +
      Fintype.card {p : Fin d × Fin d // p.2 < p.1} := by
    have h1 : Fintype.card {p : Fin d × Fin d // p.1 < p.2 ∨ p.1 = p.2 ∨ p.2 < p.1} =
        Fintype.card (Fin d × Fin d) :=
      Fintype.card_congr
        ⟨fun x => x.1, fun x => ⟨x, lt_trichotomy x.1 x.2⟩, fun _ => rfl, fun _ => rfl⟩
    rw [← h1]
    simp only [Fintype.card_subtype]
    have hdisj1 : Disjoint
        (Finset.univ.filter fun p : Fin d × Fin d => p.1 < p.2)
        (Finset.univ.filter fun p : Fin d × Fin d => p.1 = p.2) := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; exact (ne_of_lt h1) h2
    have hdisj2 : Disjoint
        ((Finset.univ.filter fun p : Fin d × Fin d => p.1 < p.2) ∪
          (Finset.univ.filter fun p : Fin d × Fin d => p.1 = p.2))
        (Finset.univ.filter fun p : Fin d × Fin d => p.2 < p.1) := by
      rw [Finset.disjoint_left]
      intro p hp hgt
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp hgt
      rcases hp with hlt | heq
      · exact lt_asymm hlt hgt
      · exact (ne_of_lt hgt) heq.symm
    have hunion : (Finset.univ.filter fun p : Fin d × Fin d => p.1 < p.2 ∨ p.1 = p.2 ∨ p.2 < p.1) =
        ((Finset.univ.filter fun p : Fin d × Fin d => p.1 < p.2) ∪
         (Finset.univ.filter fun p : Fin d × Fin d => p.1 = p.2)) ∪
         (Finset.univ.filter fun p : Fin d × Fin d => p.2 < p.1) := by
      ext p; simp
    rw [hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
  have hgt : Fintype.card {p : Fin d × Fin d // p.2 < p.1} =
      Fintype.card {p : Fin d × Fin d // p.1 < p.2} :=
    Fintype.card_congr
      ⟨fun x => ⟨(x.1.2, x.1.1), x.2⟩, fun x => ⟨(x.1.2, x.1.1), x.2⟩,
       fun x => by ext <;> rfl, fun x => by ext <;> rfl⟩
  have heq : Fintype.card {p : Fin d × Fin d // p.1 = p.2} = d := by
    have hbij : Fintype.card {p : Fin d × Fin d // p.1 = p.2} = Fintype.card (Fin d) :=
      Fintype.card_congr
        ⟨fun x => x.1.1, fun i => ⟨(i, i), rfl⟩,
         fun x => Subtype.ext (Prod.ext rfl x.2), fun _ => rfl⟩
    rw [hbij, Fintype.card_fin]
  rw [Fintype.card_prod, Fintype.card_fin, hgt, heq] at hsplit
  omega

/-- Existence of an orthonormal Hermitian basis of `M_d(ℂ)` for every finite dimension `d ≥ 1`
(generalized Gell-Mann matrices). -/
theorem exists_orthonormalHermitianBasis (d : ℕ) (hd : 1 ≤ d) :
    Nonempty (OrthonormalHermitianBasis d (Fin (d * d - 1))) := by
  let Off := {p : Fin d × Fin d // p.1 < p.2}
  let RawIdx := (Off ⊕ Off) ⊕ Fin (d - 1)
  have hcardRaw : Fintype.card RawIdx = d * d - 1 := by
    simp only [RawIdx, Off, Fintype.card_sum, Fintype.card_fin]
    have h := card_off_pairs d
    omega
  let e : Fin (d * d - 1) ≃ RawIdx := (Fintype.equivFinOfCardEq hcardRaw).symm
  let rawElem : RawIdx → Matrix (Fin d) (Fin d) ℂ :=
    Sum.elim (Sum.elim (gellMannSym d) (gellMannAnti d)) (gellMannDiag d)
  have hdiag0_sym : ∀ p i, gellMannSym d p i i = 0 := by
    intro p i
    have h1 : ¬ (i = p.1.1 ∧ i = p.1.2) := fun ⟨a, b⟩ => p.2.ne (a.symm.trans b)
    have h2 : ¬ (i = p.1.2 ∧ i = p.1.1) := fun ⟨a, b⟩ => p.2.ne (b.symm.trans a)
    simp [gellMannSym, h1, h2]
  have hdiag0_anti : ∀ p i, gellMannAnti d p i i = 0 := by
    intro p i
    have h1 : ¬ (i = p.1.1 ∧ i = p.1.2) := fun ⟨a, b⟩ => p.2.ne (a.symm.trans b)
    have h2 : ¬ (i = p.1.2 ∧ i = p.1.1) := fun ⟨a, b⟩ => p.2.ne (b.symm.trans a)
    simp [gellMannAnti, h1, h2]
  have hraw_ortho : ∀ x y : RawIdx, (rawElem x * rawElem y).trace = if x = y then 1 else 0 := by
    intro x y
    rcases x with (p | p) | k <;> rcases y with (q | q) | l
    · by_cases h : p = q
      · subst h; simpa [rawElem] using gellMannSym_orthonormal d p p
      · have hne : (Sum.inl (Sum.inl p) : RawIdx) ≠ Sum.inl (Sum.inl q) := by simp [h]
        rw [ite_eq_right_iff.mpr (fun hc => absurd hc hne)]
        simpa [rawElem, h] using gellMannSym_orthonormal d p q
    · have hne : (Sum.inl (Sum.inl p) : RawIdx) ≠ Sum.inl (Sum.inr q) := by simp
      rw [ite_eq_right_iff.mpr (fun hc => absurd hc hne)]
      exact gellMannSym_anti_ortho d p q
    · simpa [rawElem] using gellMannOff_diag_ortho d (gellMannSym d p) (hdiag0_sym p) l
    · have hne : (Sum.inl (Sum.inr p) : RawIdx) ≠ Sum.inl (Sum.inl q) := by simp
      rw [ite_eq_right_iff.mpr (fun hc => absurd hc hne)]
      rw [Matrix.trace_mul_comm]
      exact gellMannSym_anti_ortho d q p
    · by_cases h : p = q
      · subst h; simpa [rawElem] using gellMannAnti_orthonormal d p p
      · have hne : (Sum.inl (Sum.inr p) : RawIdx) ≠ Sum.inl (Sum.inr q) := by simp [h]
        rw [ite_eq_right_iff.mpr (fun hc => absurd hc hne)]
        simpa [rawElem, h] using gellMannAnti_orthonormal d p q
    · simpa [rawElem] using gellMannOff_diag_ortho d (gellMannAnti d p) (hdiag0_anti p) l
    · rw [Matrix.trace_mul_comm]
      simpa [rawElem] using gellMannOff_diag_ortho d (gellMannSym d q) (hdiag0_sym q) k
    · rw [Matrix.trace_mul_comm]
      simpa [rawElem] using gellMannOff_diag_ortho d (gellMannAnti d q) (hdiag0_anti q) k
    · by_cases h : k = l
      · subst h; simpa [rawElem] using gellMannDiag_orthonormal d k k
      · have hne : (Sum.inr k : RawIdx) ≠ Sum.inr l := by simp [h]
        rw [ite_eq_right_iff.mpr (fun hc => absurd hc hne)]
        simpa [rawElem, h] using gellMannDiag_orthonormal d k l
  refine ⟨{
    pos_dim := by omega
    card_eq := by
      rw [Fintype.card_fin]
      have : 1 ≤ d * d := Nat.mul_le_mul hd hd
      omega
    elem := fun i => rawElem (e i)
    isHermitian := fun i => by
      rcases h : e i with (p | p) | k
      · exact gellMannSym_isHermitian d p
      · exact gellMannAnti_isHermitian d p
      · exact gellMannDiag_isHermitian d k
    trace_zero := fun i => by
      rcases h : e i with (p | p) | k
      · exact gellMannSym_trace d p
      · exact gellMannAnti_trace d p
      · exact gellMannDiag_trace d k
    orthonormal := fun i j => by
      rw [hraw_ortho]
      simp [e.injective.eq_iff]
  }⟩

end GellMannExistence

/-! ## Section 2: Affine Maps, Theorem 1, Corollary 1, Propositions 2–3, Example 3 (§2.2–2.5, App. A) -/

section AffineMaps

variable {d₁ d₂ : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

/-- The sufficient positivity inequality of Theorem 1, Eq. (11):
`√(d₂ - 1) ‖t‖ + √(d₁ - 1) ‖s‖ + √((d₁ - 1)(d₂ - 1)) ‖L‖ ≤ R₀₀`. -/
def affineCond (d₁ d₂ : ℕ) (R₀₀ : ℝ)
    (s : EuclideanSpace ℝ ι₁) (t : EuclideanSpace ℝ ι₂)
    (L : EuclideanSpace ℝ ι₁ →L[ℝ] EuclideanSpace ℝ ι₂) : Prop :=
  Real.sqrt ((d₂ : ℝ) - 1) * ‖t‖ + Real.sqrt ((d₁ : ℝ) - 1) * ‖s‖ +
    Real.sqrt (((d₁ : ℝ) - 1) * ((d₂ : ℝ) - 1)) * ‖L‖ ≤ R₀₀

/-- The `ℂ`-linear map `Φ : M_{d₁}(ℂ) → M_{d₂}(ℂ)` implementing the affine Bloch-vector
transformation `(x₀, x) ↦ (R₀₀ x₀ + s · x, x₀ t + L x)` (Eqs. (5)–(9)). -/
noncomputable def affineMap (B₁ : OrthonormalHermitianBasis d₁ ι₁)
    (B₂ : OrthonormalHermitianBasis d₂ ι₂) (R₀₀ : ℝ)
    (s : EuclideanSpace ℝ ι₁) (t : EuclideanSpace ℝ ι₂)
    (L : EuclideanSpace ℝ ι₁ →L[ℝ] EuclideanSpace ℝ ι₂) :
    Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ where
  toFun X :=
    ((R₀₀ : ℂ) * (B₁.elem0 * X).trace +
      ∑ i : ι₁, (s i : ℂ) * (B₁.elem i * X).trace) • B₂.elem0 +
    ∑ k : ι₂, ((t k : ℂ) * (B₁.elem0 * X).trace +
      ∑ i : ι₁, (L (EuclideanSpace.single i 1) k : ℂ) * (B₁.elem i * X).trace) • B₂.elem k
  map_add' X Y := by
    simp only [Matrix.trace_add, mul_add, Finset.sum_add_distrib, add_smul]
    abel
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply, smul_add,
      Finset.smul_sum, smul_smul]
    congr 1
    · congr 1
      rw [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun i _ => by ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      rw [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun i _ => by ring

private lemma euclideanSpace_apply_sum_single {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] (L : EuclideanSpace ℝ U →L[ℝ] EuclideanSpace ℝ V)
    (x : EuclideanSpace ℝ U) (k : V) :
    (L x) k = ∑ i : U, L (EuclideanSpace.single i 1) k * x i := by
  have hx : x = ∑ i : U, x i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [EuclideanSpace.single, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, mul_comm]

theorem affineMap_on_hermitian (B₁ : OrthonormalHermitianBasis d₁ ι₁)
    (B₂ : OrthonormalHermitianBasis d₂ ι₂) (R₀₀ : ℝ)
    (s : EuclideanSpace ℝ ι₁) (t : EuclideanSpace ℝ ι₂)
    (L : EuclideanSpace ℝ ι₁ →L[ℝ] EuclideanSpace ℝ ι₂)
    {X : Matrix (Fin d₁) (Fin d₁) ℂ} (hX : X.IsHermitian) :
    affineMap B₁ B₂ R₀₀ s t L X =
      ((R₀₀ * B₁.traceCoord X + ⟪s, B₁.blochVec X⟫_ℝ : ℝ) : ℂ) • B₂.elem0 +
      ∑ k : ι₂, (((B₁.traceCoord X • t + L (B₁.blochVec X)) k : ℝ) : ℂ) • B₂.elem k := by
  have h0 : (B₁.elem0 * X).trace = (B₁.traceCoord X : ℂ) :=
    (OrthonormalHermitianBasis.trace_mul_hermitian_real B₁.elem0_isHermitian hX).symm
  have hi : ∀ i : ι₁, (B₁.elem i * X).trace = (B₁.blochVec X i : ℂ) := fun i =>
    (OrthonormalHermitianBasis.trace_mul_hermitian_real (B₁.isHermitian i) hX).symm
  simp only [affineMap, LinearMap.coe_mk, AddHom.coe_mk, h0, hi]
  congr 1
  · congr 1
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      euclideanSpace_apply_sum_single L (B₁.blochVec X) k]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum]
    ring

theorem affineMap_isHermitian (B₁ : OrthonormalHermitianBasis d₁ ι₁)
    (B₂ : OrthonormalHermitianBasis d₂ ι₂) (R₀₀ : ℝ)
    (s : EuclideanSpace ℝ ι₁) (t : EuclideanSpace ℝ ι₂)
    (L : EuclideanSpace ℝ ι₁ →L[ℝ] EuclideanSpace ℝ ι₂)
    {X : Matrix (Fin d₁) (Fin d₁) ℂ} (hX : X.IsHermitian) :
    (affineMap B₁ B₂ R₀₀ s t L X).IsHermitian := by
  rw [affineMap_on_hermitian B₁ B₂ R₀₀ s t L hX]
  have hsmul : ∀ (r : ℝ) {M : Matrix (Fin d₂) (Fin d₂) ℂ}, M.IsHermitian →
      ((r : ℂ) • M).IsHermitian := by
    intro r M hM
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hM.eq]
  refine Matrix.IsHermitian.add (hsmul _ B₂.elem0_isHermitian) ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ => (hsmul _ (B₂.isHermitian k)).eq

theorem affineMap_coords (B₁ : OrthonormalHermitianBasis d₁ ι₁)
    (B₂ : OrthonormalHermitianBasis d₂ ι₂) (R₀₀ : ℝ)
    (s : EuclideanSpace ℝ ι₁) (t : EuclideanSpace ℝ ι₂)
    (L : EuclideanSpace ℝ ι₁ →L[ℝ] EuclideanSpace ℝ ι₂)
    {X : Matrix (Fin d₁) (Fin d₁) ℂ} (hX : X.IsHermitian) :
    B₂.traceCoord (affineMap B₁ B₂ R₀₀ s t L X) = R₀₀ * B₁.traceCoord X + ⟪s, B₁.blochVec X⟫_ℝ ∧
    B₂.blochVec (affineMap B₁ B₂ R₀₀ s t L X) = B₁.traceCoord X • t + L (B₁.blochVec X) := by
  have hY := affineMap_on_hermitian B₁ B₂ R₀₀ s t L hX
  constructor
  · simp only [OrthonormalHermitianBasis.traceCoord, hY, Matrix.mul_add, Matrix.mul_sum,
      Matrix.mul_smul, Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    have h00 := B₂.elem0_mul_self_trace
    have h0k : ∀ k : ι₂, (B₂.elem0 * B₂.elem k).trace = 0 := fun k => by
      simpa [OrthonormalHermitianBasis.fullElem] using
        B₂.fullElem_orthonormal (Sum.inl ()) (Sum.inr k)
    simp [h00, h0k]
  · ext j
    simp only [OrthonormalHermitianBasis.blochVec, WithLp.ofLp_toLp, hY, Matrix.mul_add,
      Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul,
      smul_eq_mul]
    have hj0 : (B₂.elem j * B₂.elem0).trace = 0 := by
      simpa [OrthonormalHermitianBasis.fullElem] using
        B₂.fullElem_orthonormal (Sum.inr j) (Sum.inl ())
    simp [hj0, B₂.orthonormal]

/-- Trace-preservation characterization (§2.1, item 1): `Φ` is trace-preserving iff `s = 0` and
`R₀₀ = √(d₁ / d₂)`. -/
theorem affineMap_tracePreserving_iff (B₁ : OrthonormalHermitianBasis d₁ ι₁)
    (B₂ : OrthonormalHermitianBasis d₂ ι₂) (R₀₀ : ℝ)
    (s : EuclideanSpace ℝ ι₁) (t : EuclideanSpace ℝ ι₂)
    (L : EuclideanSpace ℝ ι₁ →L[ℝ] EuclideanSpace ℝ ι₂) :
    (∀ X, (affineMap B₁ B₂ R₀₀ s t L X).trace = X.trace) ↔
      s = 0 ∧ R₀₀ = Real.sqrt ((d₁ : ℝ) / (d₂ : ℝ)) := by
  have hd1 : (0 : ℝ) < d₁ := by exact_mod_cast B₁.pos_dim
  have hd2 : (0 : ℝ) < d₂ := by exact_mod_cast B₂.pos_dim
  have htr : ∀ X, (affineMap B₁ B₂ R₀₀ s t L X).trace =
      ((R₀₀ : ℂ) * (B₁.elem0 * X).trace + ∑ i, (s i : ℂ) * (B₁.elem i * X).trace) *
        (Real.sqrt (d₂ : ℝ) : ℂ) := by
    intro X
    simp [affineMap, Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul, B₂.elem0_trace,
      B₂.trace_zero]
  constructor
  · intro hTP
    have hs : s = 0 := by
      ext j
      have hj := hTP (B₁.elem j)
      rw [htr, B₁.trace_zero j] at hj
      have h0j : (B₁.elem0 * B₁.elem j).trace = 0 := by
        simpa [OrthonormalHermitianBasis.fullElem] using
          B₁.fullElem_orthonormal (Sum.inl ()) (Sum.inr j)
      simp only [h0j, mul_zero, zero_add, B₁.orthonormal, mul_ite, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hj
      have hsq2 : (Real.sqrt (d₂ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hd2).ne'
      have hsj : (s j : ℂ) = 0 := (mul_eq_zero.mp hj).resolve_right hsq2
      simpa using (show s j = 0 by exact_mod_cast hsj)
    refine ⟨hs, ?_⟩
    have h0 := hTP B₁.elem0
    rw [htr, hs, B₁.elem0_mul_self_trace, B₁.elem0_trace] at h0
    simp only [PiLp.zero_apply, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, add_zero,
      mul_one] at h0
    have hre := congrArg Complex.re h0
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
    rw [Real.sqrt_div hd1.le]
    have hsq2 : Real.sqrt (d₂ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd2).ne'
    field_simp [hsq2]
    linarith
  · rintro ⟨rfl, rfl⟩ X
    rw [htr]
    simp only [PiLp.zero_apply, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, add_zero,
      OrthonormalHermitianBasis.elem0, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
      smul_eq_mul]
    rw [Real.sqrt_div hd1.le]
    have hsq1 : (Real.sqrt (d₁ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hd1).ne'
    have hsq2 : (Real.sqrt (d₂ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hd2).ne'
    push_cast
    field_simp [hsq1, hsq2]

/-- Unitality characterization (§2.1, item 2): `Φ(I_{d₁}) = I_{d₂}` iff `t = 0` and
`R₀₀ = √(d₂ / d₁)`. -/
theorem affineMap_unital_iff (B₁ : OrthonormalHermitianBasis d₁ ι₁)
    (B₂ : OrthonormalHermitianBasis d₂ ι₂) (R₀₀ : ℝ)
    (s : EuclideanSpace ℝ ι₁) (t : EuclideanSpace ℝ ι₂)
    (L : EuclideanSpace ℝ ι₁ →L[ℝ] EuclideanSpace ℝ ι₂) :
    affineMap B₁ B₂ R₀₀ s t L 1 = 1 ↔ t = 0 ∧ R₀₀ = Real.sqrt ((d₂ : ℝ) / (d₁ : ℝ)) := by
  have hd1 : (0 : ℝ) < d₁ := by exact_mod_cast B₁.pos_dim
  have hd2 : (0 : ℝ) < d₂ := by exact_mod_cast B₂.pos_dim
  have h1 : affineMap B₁ B₂ R₀₀ s t L 1 =
      ((R₀₀ : ℂ) * (Real.sqrt (d₁ : ℝ) : ℂ)) • B₂.elem0 +
      ∑ k : ι₂, ((t k : ℂ) * (Real.sqrt (d₁ : ℝ) : ℂ)) • B₂.elem k := by
    simp [affineMap, B₁.elem0_trace, B₁.trace_zero]
  have hI2 : (1 : Matrix (Fin d₂) (Fin d₂) ℂ) = (Real.sqrt (d₂ : ℝ) : ℂ) • B₂.elem0 := by
    have hsq2 : (Real.sqrt (d₂ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hd2).ne'
    simp [OrthonormalHermitianBasis.elem0, smul_smul, mul_inv_cancel₀ hsq2]
  constructor
  · intro hU
    have ht : t = 0 := by
      ext j
      have hj := congrArg (fun M => (B₂.elem j * M).trace) hU
      rw [h1, hI2] at hj
      have hj0 : (B₂.elem j * B₂.elem0).trace = 0 := by
        simpa [OrthonormalHermitianBasis.fullElem] using
          B₂.fullElem_orthonormal (Sum.inr j) (Sum.inl ())
      simp only [Matrix.mul_add, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_add,
        Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, hj0, mul_zero, zero_add,
        B₂.orthonormal, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hj
      have hsq1 : (Real.sqrt (d₁ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hd1).ne'
      have htj : (t j : ℂ) = 0 := (mul_eq_zero.mp hj).resolve_right hsq1
      simpa using (show t j = 0 by exact_mod_cast htj)
    refine ⟨ht, ?_⟩
    have h0 := congrArg (fun M => (B₂.elem0 * M).trace) hU
    rw [h1, hI2, ht] at h0
    simp only [PiLp.zero_apply, Complex.ofReal_zero, zero_mul, zero_smul, Finset.sum_const_zero,
      add_zero, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, B₂.elem0_mul_self_trace,
      mul_one] at h0
    have hre := congrArg Complex.re h0
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
    rw [Real.sqrt_div hd2.le]
    have hsq1 : Real.sqrt (d₁ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd1).ne'
    field_simp [hsq1]
    linarith
  · rintro ⟨rfl, rfl⟩
    rw [h1, hI2]
    simp only [PiLp.zero_apply, Complex.ofReal_zero, zero_mul, zero_smul, Finset.sum_const_zero,
      add_zero]
    congr 1
    rw [Real.sqrt_div hd2.le]
    have hsq1 : (Real.sqrt (d₁ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hd1).ne'
    push_cast
    field_simp [hsq1]

/-- **Theorem 1** (`arXiv:2308.07019v6`, §2.2, Eq. (11)):
If `√(d₂ - 1) ‖t‖ + √(d₁ - 1) ‖s‖ + √((d₁ - 1)(d₂ - 1)) ‖L‖ ≤ R₀₀`, then the affine map `Φ`
is positive (`X ⪰ 0 → Φ(X) ⪰ 0`). -/
theorem theorem_1_positive (B₁ : OrthonormalHermitianBasis d₁ ι₁)
    (B₂ : OrthonormalHermitianBasis d₂ ι₂) (R₀₀ : ℝ)
    (s : EuclideanSpace ℝ ι₁) (t : EuclideanSpace ℝ ι₂)
    (L : EuclideanSpace ℝ ι₁ →L[ℝ] EuclideanSpace ℝ ι₂)
    (hcond : affineCond d₁ d₂ R₀₀ s t L) :
    ∀ X : Matrix (Fin d₁) (Fin d₁) ℂ, X.PosSemidef →
      (affineMap B₁ B₂ R₀₀ s t L X).PosSemidef := by
  intro X hX
  have hd1 : (0 : ℝ) ≤ (d₁ : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast B₁.pos_dim)
  have hd2 : (0 : ℝ) ≤ (d₂ : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast B₂.pos_dim)
  have hY := affineMap_isHermitian B₁ B₂ R₀₀ s t L hX.1
  have ⟨hy0, hy⟩ := affineMap_coords B₁ B₂ R₀₀ s t L hX.1
  have hx0_nn : 0 ≤ B₁.traceCoord X := by
    rw [B₁.traceCoord_eq_div_sqrt]
    exact div_nonneg (RCLike.nonneg_iff.mp hX.trace_nonneg).1 (Real.sqrt_nonneg _)
  have hR : Real.sqrt ((Fintype.card (Fin d₂) : ℝ) - 1) *
      (‖t‖ + Real.sqrt ((d₁ : ℝ) - 1) * ‖L‖) + Real.sqrt ((d₁ : ℝ) - 1) * ‖s‖ ≤ R₀₀ := by
    rw [Fintype.card_fin]
    have hmul : Real.sqrt ((d₂ : ℝ) - 1) * Real.sqrt ((d₁ : ℝ) - 1) =
        Real.sqrt (((d₁ : ℝ) - 1) * ((d₂ : ℝ) - 1)) := by
      rw [← Real.sqrt_mul hd2, mul_comm]
    have hcond' : Real.sqrt ((d₂ : ℝ) - 1) * ‖t‖ + Real.sqrt ((d₁ : ℝ) - 1) * ‖s‖ +
        Real.sqrt ((d₂ : ℝ) - 1) * Real.sqrt ((d₁ : ℝ) - 1) * ‖L‖ ≤ R₀₀ := by
      rw [hmul]; exact hcond
    linarith
  refine affine_output_posSemidef hY (by rw [Fintype.card_fin]; exact B₂.pos_dim) hx0_nn
    (B₁.blochVec X) s t L (B₁.blochVec_norm_le_of_posSemidef hX) hR ?_ ?_
  · rw [Fintype.card_fin, B₂.trace_re_eq_sqrt_mul_traceCoord, hy0]
  · rw [B₂.trace_sq_re_eq_coords hY, hy0, hy]

/-- **Corollary 1 (qubit case)** (Eq. (19)): For `d₁ = d₂ = 2`, `‖t‖ + ‖s‖ + ‖L‖ ≤ R₀₀`
implies positivity of `Φ`. -/
theorem corollary_1_qubit (B₁ : OrthonormalHermitianBasis 2 ι₁)
    (B₂ : OrthonormalHermitianBasis 2 ι₂) (R₀₀ : ℝ)
    (s : EuclideanSpace ℝ ι₁) (t : EuclideanSpace ℝ ι₂)
    (L : EuclideanSpace ℝ ι₁ →L[ℝ] EuclideanSpace ℝ ι₂)
    (hcond : ‖t‖ + ‖s‖ + ‖L‖ ≤ R₀₀) :
    ∀ X : Matrix (Fin 2) (Fin 2) ℂ, X.PosSemidef →
      (affineMap B₁ B₂ R₀₀ s t L X).PosSemidef := by
  apply theorem_1_positive B₁ B₂ R₀₀ s t L
  unfold affineCond
  norm_num
  exact hcond

/-- **Corollary 1 (unital trace-preserving case)** (Eq. (20)): For `d₁ = d₂ = d ≥ 2`, `s = 0`,
`t = 0`, `R₀₀ = 1`, `‖L‖ ≤ 1 / (d - 1)` implies positivity of `Φ`. -/
theorem corollary_1_unital_tp {d : ℕ} (hd : 2 ≤ d)
    (B₁ : OrthonormalHermitianBasis d ι₁) (B₂ : OrthonormalHermitianBasis d ι₂)
    (L : EuclideanSpace ℝ ι₁ →L[ℝ] EuclideanSpace ℝ ι₂)
    (hL : ‖L‖ ≤ 1 / ((d : ℝ) - 1)) :
    ∀ X : Matrix (Fin d) (Fin d) ℂ, X.PosSemidef →
      (affineMap B₁ B₂ 1 0 0 L X).PosSemidef := by
  apply theorem_1_positive B₁ B₂ 1 0 0 L
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  simp only [affineCond, norm_zero, mul_zero, add_zero, zero_add, Real.sqrt_mul_self hd1.le]
  calc ((d : ℝ) - 1) * ‖L‖ ≤ ((d : ℝ) - 1) * (1 / ((d : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hL hd1.le
    _ = 1 := by field_simp [hd1.ne']

/-- The Choi matrix `C_Φ = ∑_{m, n} |m⟩⟨n| ⊗ Φ(|m⟩⟨n|)` (Eq. (28)). -/
def choiMatrix (Φ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ) :
    Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ :=
  ∑ m : Fin d₁, ∑ n : Fin d₁, Matrix.single m n (1 : ℂ) ⊗ₖ Φ (Matrix.single m n (1 : ℂ))

/-- Expansion of the Choi matrix in the product basis `Γ_αᵀ ⊗ Ω_β` (Eqs. (29)–(30)). -/
theorem choiMatrix_affineMap_eq (B₁ : OrthonormalHermitianBasis d₁ ι₁)
    (B₂ : OrthonormalHermitianBasis d₂ ι₂) (R₀₀ : ℝ)
    (s : EuclideanSpace ℝ ι₁) (t : EuclideanSpace ℝ ι₂)
    (L : EuclideanSpace ℝ ι₁ →L[ℝ] EuclideanSpace ℝ ι₂) :
    choiMatrix (affineMap B₁ B₂ R₀₀ s t L) =
      (R₀₀ : ℂ) • (B₁.elem0ᵀ ⊗ₖ B₂.elem0) +
      ∑ i : ι₁, (s i : ℂ) • ((B₁.elem i)ᵀ ⊗ₖ B₂.elem0) +
      ∑ k : ι₂, (t k : ℂ) • (B₁.elem0ᵀ ⊗ₖ B₂.elem k) +
      ∑ k : ι₂, ∑ i : ι₁, (L (EuclideanSpace.single i 1) k : ℂ) •
        ((B₁.elem i)ᵀ ⊗ₖ B₂.elem k) := by
  have hsingle : ∀ (A : Matrix (Fin d₁) (Fin d₁) ℂ) (m n : Fin d₁),
      (A * Matrix.single m n (1 : ℂ)).trace = A n m := by
    intro A m n
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single, ite_and]
  ext ⟨a, c⟩ ⟨b, e⟩
  have hlhs : choiMatrix (affineMap B₁ B₂ R₀₀ s t L) (a, c) (b, e) =
      affineMap B₁ B₂ R₀₀ s t L (Matrix.single a b (1 : ℂ)) c e := by
    simp only [choiMatrix, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hjb
        simp [hjb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro i _ hia
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [hia]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [hlhs]
  simp only [affineMap, LinearMap.coe_mk, AddHom.coe_mk, hsingle, Matrix.add_apply,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
    smul_eq_mul, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
  rw [← add_assoc]
  congr 1
  · congr 1
    · congr 1
      · ring
      · refine Finset.sum_congr rfl fun i _ => by ring
    · refine Finset.sum_congr rfl fun k _ => by ring
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

theorem choiMatrix_affineMap_isHermitian (B₁ : OrthonormalHermitianBasis d₁ ι₁)
    (B₂ : OrthonormalHermitianBasis d₂ ι₂) (R₀₀ : ℝ)
    (s : EuclideanSpace ℝ ι₁) (t : EuclideanSpace ℝ ι₂)
    (L : EuclideanSpace ℝ ι₁ →L[ℝ] EuclideanSpace ℝ ι₂) :
    (choiMatrix (affineMap B₁ B₂ R₀₀ s t L)).IsHermitian := by
  rw [choiMatrix_affineMap_eq]
  have hT : ∀ {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}, M.IsHermitian → Mᵀ.IsHermitian := by
    intro d M hM
    ext a b
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using
      congrFun (congrFun hM.eq b) a
  have hK : ∀ {A : Matrix (Fin d₁) (Fin d₁) ℂ} {B : Matrix (Fin d₂) (Fin d₂) ℂ},
      A.IsHermitian → B.IsHermitian → (A ⊗ₖ B).IsHermitian := by
    intro A B hA hB
    ext ⟨a, c⟩ ⟨b, e⟩
    simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
    rw [show star (A b a) = A a b from congrFun (congrFun hA.eq a) b,
      show star (B e c) = B c e from congrFun (congrFun hB.eq c) e]
  have hS : ∀ (r : ℝ) {M : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ},
      M.IsHermitian → ((r : ℂ) • M).IsHermitian := by
    intro r M hM
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hM.eq]
  refine Matrix.IsHermitian.add (Matrix.IsHermitian.add (Matrix.IsHermitian.add ?_ ?_) ?_) ?_
  · exact hS _ (hK (hT B₁.elem0_isHermitian) B₂.elem0_isHermitian)
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ =>
      (hS _ (hK (hT (B₁.isHermitian i)) B₂.elem0_isHermitian)).eq
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun k _ =>
      (hS _ (hK (hT B₁.elem0_isHermitian) (B₂.isHermitian k))).eq
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ =>
      (hS _ (hK (hT (B₁.isHermitian i)) (B₂.isHermitian k))).eq

/-- Trace and purity of the Choi matrix (Eq. (31)). -/
theorem choiMatrix_affineMap_trace_and_purity (B₁ : OrthonormalHermitianBasis d₁ ι₁)
    (B₂ : OrthonormalHermitianBasis d₂ ι₂) (R₀₀ : ℝ)
    (s : EuclideanSpace ℝ ι₁) (t : EuclideanSpace ℝ ι₂)
    (L : EuclideanSpace ℝ ι₁ →L[ℝ] EuclideanSpace ℝ ι₂) :
    (choiMatrix (affineMap B₁ B₂ R₀₀ s t L)).trace.re = R₀₀ * Real.sqrt ((d₁ : ℝ) * (d₂ : ℝ)) ∧
    (choiMatrix (affineMap B₁ B₂ R₀₀ s t L) * choiMatrix (affineMap B₁ B₂ R₀₀ s t L)).trace.re =
      R₀₀ ^ 2 + ‖s‖ ^ 2 + ‖t‖ ^ 2 + ∑ i : ι₁, ‖L (EuclideanSpace.single i 1)‖ ^ 2 := by
  let coeff : (Unit ⊕ ι₁) × (Unit ⊕ ι₂) → ℝ := fun p =>
    match p.1, p.2 with
    | Sum.inl _, Sum.inl _ => R₀₀
    | Sum.inr i, Sum.inl _ => s i
    | Sum.inl _, Sum.inr k => t k
    | Sum.inr i, Sum.inr k => L (EuclideanSpace.single i 1) k
  have hC : choiMatrix (affineMap B₁ B₂ R₀₀ s t L) =
      ∑ p : (Unit ⊕ ι₁) × (Unit ⊕ ι₂),
        (coeff p : ℂ) • ((B₁.fullElem p.1)ᵀ ⊗ₖ B₂.fullElem p.2) := by
    rw [choiMatrix_affineMap_eq, Fintype.sum_prod_type]
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, coeff,
      OrthonormalHermitianBasis.fullElem, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_add_distrib]
    conv_rhs => rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    abel
  constructor
  · rw [choiMatrix_affineMap_eq]
    simp only [Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_kronecker,
      Matrix.trace_transpose, B₁.elem0_trace, B₂.elem0_trace, B₁.trace_zero, B₂.trace_zero,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero, smul_eq_mul]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re,
      Real.sqrt_mul (Nat.cast_nonneg d₁)]
  · have htr_prod : ∀ p q : (Unit ⊕ ι₁) × (Unit ⊕ ι₂),
        (((B₁.fullElem p.1)ᵀ ⊗ₖ B₂.fullElem p.2) *
         ((B₁.fullElem q.1)ᵀ ⊗ₖ B₂.fullElem q.2)).trace = if p = q then 1 else 0 := by
      intro p q
      rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
        B₁.fullElem_transpose_orthonormal, B₂.fullElem_orthonormal]
      by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2
      · have hpq : p = q := Prod.ext h1 h2
        simp [hpq]
      · have hpq : p ≠ q := fun h => h2 (congrArg Prod.snd h)
        simp [h2, hpq]
      · have hpq : p ≠ q := fun h => h1 (congrArg Prod.fst h)
        simp [h1, hpq]
      · have hpq : p ≠ q := fun h => h1 (congrArg Prod.fst h)
        simp [h1, hpq]
    have hsqC : (choiMatrix (affineMap B₁ B₂ R₀₀ s t L) *
        choiMatrix (affineMap B₁ B₂ R₀₀ s t L)).trace =
        ∑ p : (Unit ⊕ ι₁) × (Unit ⊕ ι₂), ((coeff p ^ 2 : ℝ) : ℂ) := by
      rw [hC, Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Matrix.mul_sum, Matrix.trace_sum]
      trans ∑ q : (Unit ⊕ ι₁) × (Unit ⊕ ι₂),
          ((coeff p : ℂ) * (coeff q : ℂ)) * (if p = q then (1 : ℂ) else 0)
      · refine Finset.sum_congr rfl fun q _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
          htr_prod p q, smul_eq_mul, smul_eq_mul, mul_assoc]
      · simp [sq]
    rw [hsqC, Complex.re_sum]
    simp only [Complex.ofReal_re, Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_unique,
      coeff, Finset.sum_add_distrib]
    have hs : ‖s‖ ^ 2 = ∑ i : ι₁, s i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    have ht : ‖t‖ ^ 2 = ∑ k : ι₂, t k ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    have hL : ∑ i : ι₁, ‖L (EuclideanSpace.single i 1)‖ ^ 2 =
        ∑ i : ι₁, ∑ k : ι₂, (L (EuclideanSpace.single i 1) k) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [hs, ht, hL]
    ring

/-- **Proposition 2** (`arXiv:2308.07019v6`, §2.4, Eq. (27)):
Sufficient condition for complete positivity (`C_Φ ⪰ 0`) via Mehta's lemma:
`‖s‖² + ‖t‖² + Tr(Λ Λᵀ) ≤ R₀₀² / (d₁ d₂ - 1)` (with `R₀₀ ≥ 0`, `d₁ d₂ ≥ 2`). -/
theorem proposition_2_completely_positive (B₁ : OrthonormalHermitianBasis d₁ ι₁)
    (B₂ : OrthonormalHermitianBasis d₂ ι₂) (R₀₀ : ℝ)
    (s : EuclideanSpace ℝ ι₁) (t : EuclideanSpace ℝ ι₂)
    (L : EuclideanSpace ℝ ι₁ →L[ℝ] EuclideanSpace ℝ ι₂)
    (hR0 : 0 ≤ R₀₀) (hd : 2 ≤ d₁ * d₂)
    (hcp : ‖s‖ ^ 2 + ‖t‖ ^ 2 + ∑ i : ι₁, ‖L (EuclideanSpace.single i 1)‖ ^ 2 ≤
      R₀₀ ^ 2 / (((d₁ * d₂ : ℕ) : ℝ) - 1)) :
    (choiMatrix (affineMap B₁ B₂ R₀₀ s t L)).PosSemidef := by
  have hH := choiMatrix_affineMap_isHermitian B₁ B₂ R₀₀ s t L
  have ⟨htr, hpur⟩ := choiMatrix_affineMap_trace_and_purity B₁ B₂ R₀₀ s t L
  have hpos : (0 : ℝ) < ((d₁ * d₂ : ℕ) : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d₁ * d₂ : ℕ) := by exact_mod_cast hd
    linarith
  apply posSemidef_of_trace_purity hH
  · rw [htr]; exact mul_nonneg hR0 (Real.sqrt_nonneg _)
  · rw [htr, hpur, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (d₁ : ℝ) * (d₂ : ℝ))]
    have hmul : (((d₁ * d₂ : ℕ) : ℝ) - 1) *
        (‖s‖ ^ 2 + ‖t‖ ^ 2 + ∑ i : ι₁, ‖L (EuclideanSpace.single i 1)‖ ^ 2) ≤ R₀₀ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hcp hpos.le
      rwa [mul_div_cancel₀ _ hpos.ne'] at this
    push_cast at hmul ⊢
    nlinarith

/-- Choi-Jamiołkowski pairing `Tr(C_Φ (A ⊗ B)) = Tr(Φ(Aᵀ) B)`. -/
theorem choiMatrix_trace_kronecker
    (Φ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ)
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    (choiMatrix Φ * (A ⊗ₖ B)).trace = (Φ Aᵀ * B).trace := by
  have hA : Aᵀ = ∑ m : Fin d₁, ∑ n : Fin d₁, A n m • Matrix.single m n (1 : ℂ) := by
    ext a b
    simp [Matrix.sum_apply, Matrix.single, ite_and]
  have hsingle : ∀ m n : Fin d₁, (Matrix.single m n (1 : ℂ) * A).trace = A n m := by
    intro m n
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single, ite_and]
  unfold choiMatrix
  rw [Matrix.sum_mul, Matrix.trace_sum]
  conv_rhs => rw [hA, map_sum]
  rw [Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.sum_mul, Matrix.trace_sum, map_sum, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, hsingle m n, map_smul,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

private theorem trace_mul_posSemidef_re_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  let U := hB.1.eigenvectorUnitary
  let M := Matrix.diagonal (fun i => (hB.1.eigenvalues i : ℂ))
  have hdiag : B = (U : Matrix n n ℂ) * M * (U : Matrix n n ℂ)ᴴ := hB.1.spectral_theorem
  have htr : (A * B).trace = ((U : Matrix n n ℂ)ᴴ * A * (U : Matrix n n ℂ) * M).trace := by
    rw [hdiag, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ (U : Matrix n n ℂ)ᴴ]
    simp [Matrix.mul_assoc]
  rw [htr]
  let C := (U : Matrix n n ℂ)ᴴ * A * (U : Matrix n n ℂ)
  have hC : C.PosSemidef := hA.conjTranspose_mul_mul_same (U : Matrix n n ℂ)
  have htrC : (C * M).trace = ∑ i : n, C i i * (hB.1.eigenvalues i : ℂ) := by
    simp only [M, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  change (C * M).trace.re ≥ 0
  rw [htrC, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  refine mul_nonneg ?_ (hB.eigenvalues_nonneg i)
  have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC).2 (Pi.single i (1 : ℂ))
  have hval : star (Pi.single i (1 : ℂ)) ⬝ᵥ (C *ᵥ Pi.single i (1 : ℂ)) = C i i := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [hval] at hquad
  exact (Complex.nonneg_iff.mp hquad).1

/-- Every entanglement witness `W = C_Φ` satisfying Theorem 1's condition (Eq. (11)) has
nonnegative expectation value on every separable state `ρ = ∑ p_a (ρ_a ⊗ σ_a)`. -/
theorem witness_nonneg_on_separable {S : Type*} [Fintype S]
    (B₁ : OrthonormalHermitianBasis d₁ ι₁) (B₂ : OrthonormalHermitianBasis d₂ ι₂) (R₀₀ : ℝ)
    (s : EuclideanSpace ℝ ι₁) (t : EuclideanSpace ℝ ι₂)
    (L : EuclideanSpace ℝ ι₁ →L[ℝ] EuclideanSpace ℝ ι₂)
    (hcond : affineCond d₁ d₂ R₀₀ s t L)
    (p : S → ℝ) (ρA : S → Matrix (Fin d₁) (Fin d₁) ℂ) (ρB : S → Matrix (Fin d₂) (Fin d₂) ℂ)
    (hp : ∀ a, 0 ≤ p a) (hA : ∀ a, (ρA a).PosSemidef) (hB : ∀ a, (ρB a).PosSemidef) :
    0 ≤ (choiMatrix (affineMap B₁ B₂ R₀₀ s t L) *
      ∑ a, (p a : ℂ) • (ρA a ⊗ₖ ρB a)).trace.re := by
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun a _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, choiMatrix_trace_kronecker]
  refine mul_nonneg (hp a) ?_
  have hAT : (ρA a)ᵀ.PosSemidef := (hA a).transpose
  have hPhi : (affineMap B₁ B₂ R₀₀ s t L (ρA a)ᵀ).PosSemidef :=
    theorem_1_positive B₁ B₂ R₀₀ s t L hcond (ρA a)ᵀ hAT
  exact trace_mul_posSemidef_re_nonneg hPhi (hB a)

/-- **Proposition 3** (`arXiv:2308.07019v6`, §2.5, Eq. (34)):
If `W = C_Φ` satisfies Eq. (11) and `μ ≥ 2 R₀₀ / √(d₁ d₂)`, then the mirrored operator
`W_μ = μ I_{d₁} ⊗ I_{d₂} - W` also satisfies Eq. (11) and is nonnegative on all separable states. -/
theorem proposition_3_mirrored_witness {S : Type*} [Fintype S]
    (B₁ : OrthonormalHermitianBasis d₁ ι₁) (B₂ : OrthonormalHermitianBasis d₂ ι₂) (R₀₀ μ : ℝ)
    (s : EuclideanSpace ℝ ι₁) (t : EuclideanSpace ℝ ι₂)
    (L : EuclideanSpace ℝ ι₁ →L[ℝ] EuclideanSpace ℝ ι₂)
    (hcond : affineCond d₁ d₂ R₀₀ s t L)
    (hμ : 2 * R₀₀ / Real.sqrt ((d₁ : ℝ) * (d₂ : ℝ)) ≤ μ)
    (p : S → ℝ) (ρA : S → Matrix (Fin d₁) (Fin d₁) ℂ) (ρB : S → Matrix (Fin d₂) (Fin d₂) ℂ)
    (hp : ∀ a, 0 ≤ p a) (hA : ∀ a, (ρA a).PosSemidef) (hB : ∀ a, (ρB a).PosSemidef) :
    0 ≤ (((μ : ℂ) • (1 : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ) -
        choiMatrix (affineMap B₁ B₂ R₀₀ s t L)) *
      ∑ a, (p a : ℂ) • (ρA a ⊗ₖ ρB a)).trace.re := by
  have hd1 : (0 : ℝ) < d₁ := by exact_mod_cast B₁.pos_dim
  have hd2 : (0 : ℝ) < d₂ := by exact_mod_cast B₂.pos_dim
  have hsq : 0 < Real.sqrt ((d₁ : ℝ) * (d₂ : ℝ)) := Real.sqrt_pos.mpr (mul_pos hd1 hd2)
  have hR' : R₀₀ ≤ μ * Real.sqrt ((d₁ : ℝ) * (d₂ : ℝ)) - R₀₀ := by
    have := mul_le_mul_of_nonneg_right hμ hsq.le
    rw [div_mul_cancel₀ _ hsq.ne'] at this
    linarith
  have hcond' : affineCond d₁ d₂ (μ * Real.sqrt ((d₁ : ℝ) * (d₂ : ℝ)) - R₀₀) (-s) (-t) (-L) := by
    unfold affineCond at hcond ⊢
    rw [norm_neg, norm_neg, norm_neg]
    exact hcond.trans hR'
  have hI : (1 : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ) =
      (Real.sqrt ((d₁ : ℝ) * (d₂ : ℝ)) : ℂ) • (B₁.elem0ᵀ ⊗ₖ B₂.elem0) := by
    have hsq1 : (Real.sqrt (d₁ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hd1).ne'
    have hsq2 : (Real.sqrt (d₂ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hd2).ne'
    ext ⟨a, c⟩ ⟨b, e⟩
    simp only [Matrix.one_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      OrthonormalHermitianBasis.elem0, Matrix.transpose_smul, Matrix.transpose_one,
      smul_eq_mul, Real.sqrt_mul hd1.le, Complex.ofReal_mul]
    by_cases h1 : a = b <;> by_cases h2 : c = e
    · subst h1; subst h2
      simp only [↓reduceIte, mul_one]
      push_cast
      field_simp [hsq1, hsq2]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have hW : (μ : ℂ) • (1 : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ) -
      choiMatrix (affineMap B₁ B₂ R₀₀ s t L) =
      choiMatrix (affineMap B₁ B₂ (μ * Real.sqrt ((d₁ : ℝ) * (d₂ : ℝ)) - R₀₀) (-s) (-t) (-L)) := by
    rw [hI, choiMatrix_affineMap_eq, choiMatrix_affineMap_eq]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, PiLp.neg_apply, Complex.ofReal_neg,
      FunLike.coe_neg, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, smul_smul, sub_smul]
    abel
  rw [hW]
  exact witness_nonneg_on_separable B₁ B₂ _ (-s) (-t) (-L) hcond' p ρA ρB hp hA hB

/-- **Example 3 & Appendix A** (`arXiv:2308.07019v6`, Eq. (24) & pp. 12–13):
For any real matrix `O : Matrix (Unit ⊕ ι₂) (Unit ⊕ ι₁) ℝ` satisfying `O * Oᵀ = 1`
(a co-isometry when `d₁ ≥ d₂`), the map
`Φ_O(X) = Tr(X) I_{d₂} - ∑_{α, β} O_{βα} Tr(Γ_α X) Ω_β` is positive. -/
theorem example_3_isometry_positive (B₁ : OrthonormalHermitianBasis d₁ ι₁)
    (B₂ : OrthonormalHermitianBasis d₂ ι₂) (O : Matrix (Unit ⊕ ι₂) (Unit ⊕ ι₁) ℝ)
    (hO : O * Oᵀ = 1) (X : Matrix (Fin d₁) (Fin d₁) ℂ) (hX : X.PosSemidef) :
    (X.trace • (1 : Matrix (Fin d₂) (Fin d₂) ℂ) -
      ∑ α : Unit ⊕ ι₁, ∑ β : Unit ⊕ ι₂,
        ((O β α : ℂ) * (B₁.fullElem α * X).trace) • B₂.fullElem β).PosSemidef := by
  let Y := X.trace • (1 : Matrix (Fin d₂) (Fin d₂) ℂ) -
    ∑ α : Unit ⊕ ι₁, ∑ β : Unit ⊕ ι₂,
      ((O β α : ℂ) * (B₁.fullElem α * X).trace) • B₂.fullElem β
  have htr_real : (X.trace.re : ℂ) = X.trace := by
    simpa using OrthonormalHermitianBasis.trace_mul_hermitian_real
      (Matrix.isHermitian_one (n := Fin d₁) (α := ℂ)) hX.1
  have hY_herm : Y.IsHermitian := by
    have h1 : (X.trace • (1 : Matrix (Fin d₂) (Fin d₂) ℂ)).IsHermitian := by
      rw [← htr_real, Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal]
    have h2 : (∑ α : Unit ⊕ ι₁, ∑ β : Unit ⊕ ι₂,
        ((O β α : ℂ) * (B₁.fullElem α * X).trace) • B₂.fullElem β).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      have hreal := OrthonormalHermitianBasis.trace_mul_hermitian_real
        (B₁.fullElem_isHermitian α) hX.1
      rw [← hreal, Matrix.conjTranspose_smul, (B₂.fullElem_isHermitian β).eq,
        star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, mul_comm]
    exact h1.sub h2
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hY_herm, fun ψ => ?_⟩
  have hquad_real : ∀ {M : Matrix (Fin d₂) (Fin d₂) ℂ}, M.IsHermitian →
      ((star ψ ⬝ᵥ (M *ᵥ ψ)).re : ℂ) = star ψ ⬝ᵥ (M *ᵥ ψ) := by
    intro M hM
    apply Complex.conj_eq_iff_re.mp
    calc star (star ψ ⬝ᵥ (M *ᵥ ψ))
        = ∑ i : Fin d₂, ∑ j : Fin d₂, star (M i j) * star (ψ j) * ψ i := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, star_sum, star_mul',
              Pi.star_apply, star_star]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin d₂, star (ψ j) * ∑ i : Fin d₂, M j i * ψ i := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [show star (M i j) = M j i from congrFun (congrFun hM.eq j) i]
            ring
      _ = star ψ ⬝ᵥ (M *ᵥ ψ) := rfl
  rw [← hquad_real hY_herm, RCLike.nonneg_iff]
  refine ⟨?_, by simp⟩
  -- Express quadratic form using real Bloch/correlation coordinates
  let Pψ : Matrix (Fin d₂) (Fin d₂) ℂ := Matrix.vecMulVec ψ (star ψ)
  have hPψ_herm : Pψ.IsHermitian := by
    ext a b; simp [Pψ, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  have hquad_tr : ∀ M : Matrix (Fin d₂) (Fin d₂) ℂ,
      star ψ ⬝ᵥ (M *ᵥ ψ) = (M * Pψ).trace := by
    intro M
    simp only [Pψ, dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.vecMulVec_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      simp only [Pi.star_apply]; ring
  rw [hquad_tr Y]
  let a : Unit ⊕ ι₁ → ℝ := fun α => (B₁.fullElem α * X).trace.re
  let b : Unit ⊕ ι₂ → ℝ := fun β => (B₂.fullElem β * Pψ).trace.re
  have hYtr : (Y * Pψ).trace.re =
      X.trace.re * Pψ.trace.re - ∑ β : Unit ⊕ ι₂, (O *ᵥ a) β * b β := by
    simp only [Y, Matrix.sub_mul, Matrix.sum_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_sub, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Complex.sub_re,
      Complex.re_sum]
    congr 1
    · have hPψ_tr : (Pψ.trace.re : ℂ) = Pψ.trace := by
        simpa using OrthonormalHermitianBasis.trace_mul_hermitian_real
          (Matrix.isHermitian_one (n := Fin d₂) (α := ℂ)) hPψ_herm
      rw [← htr_real, ← hPψ_tr]
      simp [← Complex.ofReal_mul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      have ha := OrthonormalHermitianBasis.trace_mul_hermitian_real
        (B₁.fullElem_isHermitian α) hX.1
      have hb := OrthonormalHermitianBasis.trace_mul_hermitian_real
        (B₂.fullElem_isHermitian β) hPψ_herm
      rw [← ha, ← hb]
      simp only [a, b, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [hYtr]
  -- Bound ∑ β (O *ᵥ a) β * b β ≤ ‖O *ᵥ a‖ * ‖b‖ ≤ ‖a‖ * ‖b‖ ≤ Tr(X) * Tr(Pψ)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun β => (O *ᵥ a) β) b
  have hOa_le : ∑ β : Unit ⊕ ι₂, (O *ᵥ a) β ^ 2 ≤ ∑ α : Unit ⊕ ι₁, a α ^ 2 := by
    let P := Oᵀ * O
    have hP2 : P * P = P := by
      calc Oᵀ * O * (Oᵀ * O) = Oᵀ * (O * Oᵀ) * O := by simp [Matrix.mul_assoc]
        _ = Oᵀ * O := by rw [hO, Matrix.mul_one]
    have h1 : ∑ β : Unit ⊕ ι₂, (O *ᵥ a) β ^ 2 = a ⬝ᵥ (P *ᵥ a) := by
      calc ∑ β : Unit ⊕ ι₂, (O *ᵥ a) β ^ 2
          = ∑ β : Unit ⊕ ι₂, (∑ α : Unit ⊕ ι₁, O β α * a α) * (O *ᵥ a) β := by
              refine Finset.sum_congr rfl fun β _ => by simp [Matrix.mulVec, dotProduct, sq]
        _ = ∑ α : Unit ⊕ ι₁, a α * ∑ β : Unit ⊕ ι₂, O β α * (O *ᵥ a) β := by
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun α _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun β _ => by ring
        _ = a ⬝ᵥ (Oᵀ *ᵥ (O *ᵥ a)) := rfl
        _ = a ⬝ᵥ (P *ᵥ a) := by rw [Matrix.mulVec_mulVec]
    have h2 : (P *ᵥ a) ⬝ᵥ (P *ᵥ a) = a ⬝ᵥ (P *ᵥ a) := by
      have hPT : Pᵀ = P := by simp [P, Matrix.transpose_mul]
      calc (P *ᵥ a) ⬝ᵥ (P *ᵥ a)
          = ∑ i : Unit ⊕ ι₁, (∑ j : Unit ⊕ ι₁, P i j * a j) * (P *ᵥ a) i := rfl
        _ = ∑ j : Unit ⊕ ι₁, a j * ∑ i : Unit ⊕ ι₁, P i j * (P *ᵥ a) i := by
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = a ⬝ᵥ (Pᵀ *ᵥ (P *ᵥ a)) := rfl
        _ = a ⬝ᵥ (P *ᵥ a) := by rw [hPT, Matrix.mulVec_mulVec, hP2]
    have h3 : ∑ α : Unit ⊕ ι₁, (a α - (P *ᵥ a) α) ^ 2 =
        ∑ α, a α ^ 2 - 2 * (a ⬝ᵥ (P *ᵥ a)) + (P *ᵥ a) ⬝ᵥ (P *ᵥ a) := by
      have hexp : ∀ α : Unit ⊕ ι₁, (a α - (P *ᵥ a) α) ^ 2 =
          a α ^ 2 - 2 * (a α * (P *ᵥ a) α) + (P *ᵥ a) α * (P *ᵥ a) α := fun α => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    have hnn : 0 ≤ ∑ α : Unit ⊕ ι₁, (a α - (P *ᵥ a) α) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have ha_sq : ∑ α : Unit ⊕ ι₁, a α ^ 2 ≤ X.trace.re ^ 2 := by
    have ha_eq : ∑ α : Unit ⊕ ι₁, a α ^ 2 = (X * X).trace.re := by
      rw [B₁.trace_sq_re_eq_coords hX.1, Fintype.sum_sum_type, Fintype.sum_unique,
        EuclideanSpace.norm_sq_eq]
      simp [a, OrthonormalHermitianBasis.traceCoord, OrthonormalHermitianBasis.blochVec,
        OrthonormalHermitianBasis.fullElem, Real.norm_eq_abs, sq_abs]
    rw [ha_eq, B₁.trace_sq_re_eq_coords hX.1, B₁.trace_re_eq_sqrt_mul_traceCoord X, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg d₁)]
    have hb := B₁.blochVec_norm_le_of_posSemidef hX
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hb 2
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr (by exact_mod_cast B₁.pos_dim))] at hsq
    nlinarith
  have hb_sq : ∑ β : Unit ⊕ ι₂, b β ^ 2 = Pψ.trace.re ^ 2 := by
    have hb_eq : ∑ β : Unit ⊕ ι₂, b β ^ 2 = (Pψ * Pψ).trace.re := by
      rw [B₂.trace_sq_re_eq_coords hPψ_herm, Fintype.sum_sum_type, Fintype.sum_unique,
        EuclideanSpace.norm_sq_eq]
      simp [b, OrthonormalHermitianBasis.traceCoord, OrthonormalHermitianBasis.blochVec,
        OrthonormalHermitianBasis.fullElem, Real.norm_eq_abs, sq_abs]
    rw [hb_eq, B₂.trace_sq_re_eq_coords hPψ_herm, B₂.blochVec_norm_sq_rankOne ψ,
      B₂.trace_re_eq_sqrt_mul_traceCoord Pψ, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d₂)]
    ring
  have htrX_nn : 0 ≤ X.trace.re := (RCLike.nonneg_iff.mp hX.trace_nonneg).1
  have htrP_nn : 0 ≤ Pψ.trace.re := by
    have hPψ_psd : Pψ.PosSemidef := Matrix.posSemidef_vecMulVec_self_star ψ
    exact (RCLike.nonneg_iff.mp hPψ_psd.trace_nonneg).1
  have hprod_sq : (∑ β : Unit ⊕ ι₂, (O *ᵥ a) β * b β) ^ 2 ≤ (X.trace.re * Pψ.trace.re) ^ 2 := by
    calc (∑ β : Unit ⊕ ι₂, (O *ᵥ a) β * b β) ^ 2
        ≤ (∑ β, (O *ᵥ a) β ^ 2) * (∑ β, b β ^ 2) := hcs
      _ ≤ (∑ α, a α ^ 2) * (∑ β, b β ^ 2) :=
          mul_le_mul_of_nonneg_right hOa_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ X.trace.re ^ 2 * Pψ.trace.re ^ 2 := by
          rw [hb_sq]
          exact mul_le_mul_of_nonneg_right ha_sq (sq_nonneg _)
      _ = (X.trace.re * Pψ.trace.re) ^ 2 := by ring
  simp only [RCLike.re_to_complex, Complex.ofReal_re]
  nlinarith [mul_nonneg htrX_nn htrP_nn, hprod_sq]

end AffineMaps

/-! ## Section 3: Weighted Realignment Criterion & Witness Equivalence (§3, Prop. 4, Theorems 2–3) -/

section RealignmentAndEquivalence

variable {d₁ d₂ : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

/-- Full bipartite correlation matrix `C_{αβ} = Tr(ρ (Γ_αᵀ ⊗ Ω_β))` in Eq. (37)/(42)
(indexed so `D₁(x₁)` acts on the left and `D₂(x₂)` acts on the right as in Eq. (39)). -/
noncomputable def fullCorr (B₁ : OrthonormalHermitianBasis d₁ ι₁)
    (B₂ : OrthonormalHermitianBasis d₂ ι₂)
    (ρ : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ) :
    Matrix (Unit ⊕ ι₁) (Unit ⊕ ι₂) ℂ :=
  correlation (fun α => (B₁.fullElem α)ᵀ) B₂.fullElem ρ

/-- Traceless correlation submatrix `Q_{ik} = Tr(ρ (Γ_iᵀ ⊗ Ω_k))` in Eq. (42). -/
noncomputable def tracelessCorr (B₁ : OrthonormalHermitianBasis d₁ ι₁)
    (B₂ : OrthonormalHermitianBasis d₂ ι₂)
    (ρ : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ) :
    Matrix ι₁ ι₂ ℂ :=
  correlation (fun i => (B₁.elem i)ᵀ) B₂.elem ρ

/-- Diagonal weighting matrix `D(x) = diag(x, 1, …, 1)` of Eq. (39). -/
def diagWeight {ι : Type*} [DecidableEq ι] (x : ℝ) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ :=
  Matrix.diagonal (Sum.elim (fun _ => (x : ℂ)) (fun _ => (1 : ℂ)))

private theorem coefficientNorm_weighted_le {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : OrthonormalHermitianBasis d ι) (x : ℝ)
    (σ : Matrix (Fin d) (Fin d) ℂ) (hσ : σ.PosSemidef) (hσtr : σ.trace = 1) :
    coefficientNorm (fun α : Unit ⊕ ι =>
      Sum.elim (fun _ => (x : ℂ)) (fun _ => (1 : ℂ)) α * (σ * B.fullElem α).trace) ≤
      Real.sqrt (((d : ℝ) - 1 + x ^ 2) / (d : ℝ)) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast B.pos_dim
  unfold coefficientNorm
  apply Real.sqrt_le_sqrt
  rw [Fintype.sum_sum_type, Fintype.sum_unique]
  simp only [Sum.elim_inl, Sum.elim_inr, one_mul, OrthonormalHermitianBasis.fullElem]
  have h0 : Complex.normSq ((x : ℂ) * (σ * B.elem0).trace) = x ^ 2 / (d : ℝ) := by
    have htr0 : (σ * B.elem0).trace = (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) := by
      simp [OrthonormalHermitianBasis.elem0, Matrix.trace_smul, hσtr]
    rw [htr0, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal,
      ← sq, ← sq, inv_pow, Real.sq_sqrt hd.le, div_eq_mul_inv]
  have hrest : ∑ i : ι, Complex.normSq ((σ * B.elem i).trace) ≤ ((d : ℝ) - 1) / (d : ℝ) := by
    have hreal : ∀ i : ι, Complex.normSq ((σ * B.elem i).trace) = (B.blochVec σ i) ^ 2 := by
      intro i
      have hcomm : (σ * B.elem i).trace = (B.elem i * σ).trace := Matrix.trace_mul_comm _ _
      rw [hcomm, ← OrthonormalHermitianBasis.trace_mul_hermitian_real (B.isHermitian i) hσ.1,
        Complex.normSq_ofReal, sq]
      rfl
    simp_rw [hreal]
    have hnorm : ∑ i : ι, (B.blochVec σ i) ^ 2 = ‖B.blochVec σ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    have hle := pow_le_pow_left₀ (norm_nonneg _) (B.blochVec_norm_le_of_posSemidef hσ) 2
    have hx0 : B.traceCoord σ = 1 / Real.sqrt (d : ℝ) := by
      rw [B.traceCoord_eq_div_sqrt, hσtr]; simp
    rw [hx0, mul_pow, one_div, inv_pow, Real.sq_sqrt hd.le,
      Real.sq_sqrt (sub_nonneg.mpr (by exact_mod_cast B.pos_dim))] at hle
    simpa [div_eq_inv_mul] using hle
  rw [h0]
  linarith [show x ^ 2 / (d : ℝ) + ((d : ℝ) - 1) / (d : ℝ) = ((d : ℝ) - 1 + x ^ 2) / (d : ℝ) by ring]

/-- **Theorem 2** (`arXiv:2308.07019v6`, §3, Eqs. (39)–(40)):
For any separable bipartite state `ρ = ∑ p_a (ρ_a ⊗ σ_a)` and arbitrary `x₁, x₂ ≥ 0`,
`‖D₁(x₁) C D₂(x₂)‖₁ ≤ √((d₁ - 1 + x₁²) / d₁) √((d₂ - 1 + x₂²) / d₂)`. -/
theorem theorem_2_weighted_realignment {S : Type*} [Fintype S]
    (B₁ : OrthonormalHermitianBasis d₁ ι₁) (B₂ : OrthonormalHermitianBasis d₂ ι₂)
    (p : S → ℝ) (ρA : S → Matrix (Fin d₁) (Fin d₁) ℂ) (ρB : S → Matrix (Fin d₂) (Fin d₂) ℂ)
    (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1)
    (hA : ∀ a, (ρA a).PosSemidef) (hAtr : ∀ a, (ρA a).trace = 1)
    (hB : ∀ a, (ρB a).PosSemidef) (hBtr : ∀ a, (ρB a).trace = 1)
    (x₁ x₂ : ℝ) :
    (diagWeight x₁ * fullCorr B₁ B₂ (∑ a, (p a : ℂ) • (ρA a ⊗ₖ ρB a)) *
      diagWeight x₂).traceNorm ≤
      Real.sqrt (((d₁ : ℝ) - 1 + x₁ ^ 2) / (d₁ : ℝ)) *
        Real.sqrt (((d₂ : ℝ) - 1 + x₂ ^ 2) / (d₂ : ℝ)) := by
  let w₁ : Unit ⊕ ι₁ → ℂ := Sum.elim (fun _ => (x₁ : ℂ)) (fun _ => 1)
  let w₂ : Unit ⊕ ι₂ → ℂ := Sum.elim (fun _ => (x₂ : ℂ)) (fun _ => 1)
  let u : S → Unit ⊕ ι₁ → ℂ := fun a α => w₁ α * (ρA a * (B₁.fullElem α)ᵀ).trace
  let v : S → Unit ⊕ ι₂ → ℂ := fun a β => w₂ β * (ρB a * B₂.fullElem β).trace
  have hmat : diagWeight x₁ * fullCorr B₁ B₂ (∑ a, (p a : ℂ) • (ρA a ⊗ₖ ρB a)) * diagWeight x₂ =
      ∑ a, (p a : ℂ) • Matrix.vecMulVec (u a) (v a) := by
    rw [fullCorr, correlation_weighted_sum, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [correlation_kronecker, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    ext α β
    simp [diagWeight, w₁, w₂, u, v, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.vecMulVec_apply]
    ring
  rw [hmat]
  refine traceNorm_weighted_rankOne_le p u v _ _ hp hsum (Real.sqrt_nonneg _) ?_ ?_
  · intro a
    have hAT : (ρA a)ᵀ.PosSemidef := (hA a).transpose
    have hATtr : (ρA a)ᵀ.trace = 1 := by rw [Matrix.trace_transpose, hAtr a]
    have heq : u a = fun α =>
        Sum.elim (fun _ => (x₁ : ℂ)) (fun _ => (1 : ℂ)) α * ((ρA a)ᵀ * B₁.fullElem α).trace := by
      funext α
      simp only [u, w₁]
      congr 1
      calc (ρA a * (B₁.fullElem α)ᵀ).trace
          = ((ρA a * (B₁.fullElem α)ᵀ)ᵀ).trace := (Matrix.trace_transpose _).symm
        _ = (B₁.fullElem α * (ρA a)ᵀ).trace := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        _ = ((ρA a)ᵀ * B₁.fullElem α).trace := Matrix.trace_mul_comm _ _
    rw [heq]
    exact coefficientNorm_weighted_le B₁ x₁ (ρA a)ᵀ hAT hATtr
  · intro a
    exact coefficientNorm_weighted_le B₂ x₂ (ρB a) (hB a) (hBtr a)

/-- **Proposition 4** (CCNR / Realignment criterion, Eq. (38)): at `x₁ = x₂ = 1`,
every separable state satisfies `‖C‖₁ ≤ 1`. -/
theorem proposition_4_ccnr {S : Type*} [Fintype S]
    (B₁ : OrthonormalHermitianBasis d₁ ι₁) (B₂ : OrthonormalHermitianBasis d₂ ι₂)
    (p : S → ℝ) (ρA : S → Matrix (Fin d₁) (Fin d₁) ℂ) (ρB : S → Matrix (Fin d₂) (Fin d₂) ℂ)
    (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1)
    (hA : ∀ a, (ρA a).PosSemidef) (hAtr : ∀ a, (ρA a).trace = 1)
    (hB : ∀ a, (ρB a).PosSemidef) (hBtr : ∀ a, (ρB a).trace = 1) :
    (fullCorr B₁ B₂ (∑ a, (p a : ℂ) • (ρA a ⊗ₖ ρB a))).traceNorm ≤ 1 := by
  have hd1 : (0 : ℝ) < d₁ := by exact_mod_cast B₁.pos_dim
  have hd2 : (0 : ℝ) < d₂ := by exact_mod_cast B₂.pos_dim
  have h1 : diagWeight (ι := ι₁) 1 = 1 := by
    ext α β; cases α <;> cases β <;> simp [diagWeight, Matrix.diagonal_apply, Matrix.one_apply]
  have h2 : diagWeight (ι := ι₂) 1 = 1 := by
    ext α β; cases α <;> cases β <;> simp [diagWeight, Matrix.diagonal_apply, Matrix.one_apply]
  have h := theorem_2_weighted_realignment B₁ B₂ p ρA ρB hp hsum hA hAtr hB hBtr 1 1
  rw [h1, h2, Matrix.one_mul, Matrix.mul_one] at h
  have hs1 : ((d₁ : ℝ) - 1 + 1 ^ 2) / (d₁ : ℝ) = 1 := by field_simp [hd1.ne']; ring
  have hs2 : ((d₂ : ℝ) - 1 + 1 ^ 2) / (d₂ : ℝ) = 1 := by field_simp [hd2.ne']; ring
  rw [hs1, hs2, Real.sqrt_one, mul_one] at h
  exact h

/-- **de Vicente / `(0, 0)` realignment-like criterion** (Eq. (51) from Theorem 2 at `x₁ = x₂ = 0`):
every separable state satisfies `‖Q‖₁ ≤ √((d₁ - 1)(d₂ - 1) / (d₁ d₂))`. -/
theorem de_vicente_criterion {S : Type*} [Fintype S]
    (B₁ : OrthonormalHermitianBasis d₁ ι₁) (B₂ : OrthonormalHermitianBasis d₂ ι₂)
    (p : S → ℝ) (ρA : S → Matrix (Fin d₁) (Fin d₁) ℂ) (ρB : S → Matrix (Fin d₂) (Fin d₂) ℂ)
    (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1)
    (hA : ∀ a, (ρA a).PosSemidef) (hAtr : ∀ a, (ρA a).trace = 1)
    (hB : ∀ a, (ρB a).PosSemidef) (hBtr : ∀ a, (ρB a).trace = 1) :
    (tracelessCorr B₁ B₂ (∑ a, (p a : ℂ) • (ρA a ⊗ₖ ρB a))).traceNorm ≤
      Real.sqrt (((d₁ : ℝ) - 1) * ((d₂ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ))) := by
  let ρ := ∑ a, (p a : ℂ) • (ρA a ⊗ₖ ρB a)
  have hpad : diagWeight (ι := ι₁) 0 * fullCorr B₁ B₂ ρ * diagWeight (ι := ι₂) 0 =
      Matrix.fromBlocks (0 : Matrix Unit Unit ℂ) 0 0 (tracelessCorr B₁ B₂ ρ) := by
    ext α β
    cases α <;> cases β <;>
      simp [diagWeight, fullCorr, tracelessCorr, correlation, OrthonormalHermitianBasis.fullElem,
        Matrix.diagonal_mul, Matrix.mul_diagonal]
  have h := theorem_2_weighted_realignment B₁ B₂ p ρA ρB hp hsum hA hAtr hB hBtr 0 0
  rw [hpad, traceNorm_zeroPadded] at h
  have hd1 : (0 : ℝ) ≤ ((d₁ : ℝ) - 1) / (d₁ : ℝ) :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast B₁.pos_dim)) (Nat.cast_nonneg _)
  simpa only [sq, mul_zero, add_zero, ← Real.sqrt_mul hd1, div_mul_div_comm] using h

/-! ### Real SVD trace-norm duality and reduced-state Bloch bounds for Theorem 3 -/

private theorem rectangular_traceNorm_conjTranspose {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) :
    Aᴴ.traceNorm = A.traceNorm := by
  let L₁ : Matrix (m ⊕ n) m ℂ :=
    Matrix.of fun i j => match i with | Sum.inl a => if a = j then 1 else 0 | Sum.inr _ => 0
  let R₁ : Matrix (m ⊕ n) n ℂ :=
    Matrix.of fun i j => match i with | Sum.inl _ => 0 | Sum.inr b => if b = j then 1 else 0
  have hL₁ : L₁.Isometry := by
    change L₁ᴴ * L₁ = 1
    ext i j
    simp [L₁, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type,
      Matrix.one_apply, eq_comm]
  have hR₁ : R₁.Isometry := by
    change R₁ᴴ * R₁ = 1
    ext i j
    simp [R₁, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type,
      Matrix.one_apply, eq_comm]
  let B : Matrix (m ⊕ n) (m ⊕ n) ℂ := L₁ * A * R₁ᴴ
  have hB1 : B.traceNorm = A.traceNorm := by
    dsimp only [B]
    rw [Matrix.traceNorm_isometry_right (by convert hR₁),
      Matrix.traceNorm_isometry_left (by convert hL₁)]
  have hB2 : Bᴴ.traceNorm = Aᴴ.traceNorm := by
    have hBh : Bᴴ = R₁ * Aᴴ * L₁ᴴ := by
      simp [B, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hBh, Matrix.traceNorm_isometry_right (by convert hL₁),
      Matrix.traceNorm_isometry_left (by convert hR₁)]
  rw [← hB2, Matrix.traceNorm_conjTranspose, hB1]

private theorem isHermitian_transpose_mul_self_real {m n : Type*}
    [Fintype m] [Fintype n] (Q : Matrix m n ℝ) : (Qᵀ * Q).IsHermitian := by
  simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]

private theorem posSemidef_transpose_mul_self_real {m n : Type*}
    [Fintype m] [Fintype n] (Q : Matrix m n ℝ) : (Qᵀ * Q).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_transpose_mul_self_real Q, fun x => ?_⟩
  have h : star x ⬝ᵥ ((Qᵀ * Q) *ᵥ x) = ∑ i : m, (Q *ᵥ x) i ^ 2 := by
    calc star x ⬝ᵥ ((Qᵀ * Q) *ᵥ x)
        = x ⬝ᵥ (Qᵀ *ᵥ (Q *ᵥ x)) := by rw [star_trivial, Matrix.mulVec_mulVec]
      _ = ∑ j : n, ∑ i : m, x j * (Q i j * (Q *ᵥ x) i) := by
            simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
      _ = ∑ i : m, (Q *ᵥ x) i * (∑ j : n, Q i j * x j) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : m, (Q *ᵥ x) i ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => by simp [Matrix.mulVec, dotProduct, sq]
  rw [h]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem real_matrix_traceNorm_eq_sum_sqrt_eigs {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (Q : Matrix m n ℝ) :
    (Q.map Complex.ofReal).traceNorm =
      ∑ j : n, Real.sqrt ((isHermitian_transpose_mul_self_real Q).eigenvalues j) := by
  let hH := isHermitian_transpose_mul_self_real Q
  have heig_nn : ∀ j, 0 ≤ hH.eigenvalues j := (posSemidef_transpose_mul_self_real Q).eigenvalues_nonneg
  let U : Matrix n n ℝ := hH.eigenvectorUnitary
  let Uℂ : Matrix n n ℂ := U.map Complex.ofReal
  have hstarU : star U = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
  have hU_ortho : Uᵀ * U = 1 := by
    rw [← hstarU]
    exact Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUℂ_ortho : Uℂᴴ * Uℂ = 1 := by
    ext a b
    have h := congrFun (congrFun hU_ortho a) b
    simp only [Uℂ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
      Complex.star_def, Complex.conj_ofReal, Matrix.one_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
    simp_rw [← Complex.ofReal_mul]
    rw [← Complex.ofReal_sum, h]
    split_ifs <;> simp
  have hspec : Qᵀ * Q = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    rw [← hstarU]
    simpa [U, conjStarAlgAut_apply] using hH.spectral_theorem
  have hQC : (Q.map Complex.ofReal)ᴴ * (Q.map Complex.ofReal) =
      Uℂ * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) * Uℂᴴ := by
    ext a b
    have h := congrFun (congrFun hspec a) b
    have hL : ((Q.map Complex.ofReal)ᴴ * (Q.map Complex.ofReal)) a b =
        (((Qᵀ * Q) a b : ℝ) : ℂ) := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
        Complex.conj_ofReal]
    have hR : (Uℂ * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) * Uℂᴴ) a b =
        (((U * Matrix.diagonal hH.eigenvalues * Uᵀ) a b : ℝ) : ℂ) := by
      simp [Uℂ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply, Complex.conj_ofReal]
    rw [hL, hR, h]
  let Dsqrt : Matrix n n ℂ := Matrix.diagonal (fun j => (Real.sqrt (hH.eigenvalues j) : ℂ))
  let S : Matrix n n ℂ := Uℂ * Dsqrt * Uℂᴴ
  have hS_psd : S.PosSemidef := by
    have hD_psd : Dsqrt.PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro j
      exact RCLike.nonneg_iff.mpr ⟨Real.sqrt_nonneg _, by simp⟩
    exact hD_psd.mul_mul_conjTranspose_same Uℂ
  have hS_sq : S * S = (Q.map Complex.ofReal)ᴴ * (Q.map Complex.ofReal) := by
    rw [hQC]
    calc Uℂ * Dsqrt * Uℂᴴ * (Uℂ * Dsqrt * Uℂᴴ)
        = Uℂ * Dsqrt * (Uℂᴴ * Uℂ) * Dsqrt * Uℂᴴ := by simp [Matrix.mul_assoc]
      _ = Uℂ * (Dsqrt * Dsqrt) * Uℂᴴ := by rw [hUℂ_ortho, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = Uℂ * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) * Uℂᴴ := by
          congr 2
          ext i j
          by_cases hij : i = j
          · subst hij
            simp [Dsqrt, ← Complex.ofReal_mul, Real.mul_self_sqrt (heig_nn i)]
          · simp [Dsqrt, hij]
  open MatrixOrder in
  have hsqrt_eq : CFC.sqrt ((Q.map Complex.ofReal)ᴴ * (Q.map Complex.ofReal)) = S := by
    apply (CFC.sqrt_eq_iff _ _
      (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self _))
      (Matrix.nonneg_iff_posSemidef.mpr hS_psd)).mpr
    exact hS_sq
  unfold Matrix.traceNorm
  rw [hsqrt_eq]
  have htrS : S.trace = Dsqrt.trace := by
    calc (Uℂ * Dsqrt * Uℂᴴ).trace = (Uℂᴴ * (Uℂ * Dsqrt)).trace := Matrix.trace_mul_comm _ _
      _ = (Uℂᴴ * Uℂ * Dsqrt).trace := by rw [Matrix.mul_assoc]
      _ = Dsqrt.trace := by rw [hUℂ_ortho, Matrix.one_mul]
  rw [htrS]
  simp [Dsqrt, Matrix.trace_diagonal]

private theorem real_svd_trace_duality {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (Q : Matrix m n ℝ) :
    (∀ L : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m,
      |∑ i : n, ∑ k : m, Q k i * L (EuclideanSpace.single i 1) k| ≤
        ‖L‖ * (Q.map Complex.ofReal).traceNorm) ∧
    (∃ L : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m,
      ‖L‖ ≤ 1 ∧
      ∑ i : n, ∑ k : m, Q k i * L (EuclideanSpace.single i 1) k =
        -(Q.map Complex.ofReal).traceNorm) := by
  let hH := isHermitian_transpose_mul_self_real Q
  have heig_nn : ∀ j, 0 ≤ hH.eigenvalues j := (posSemidef_transpose_mul_self_real Q).eigenvalues_nonneg
  let v : n → EuclideanSpace ℝ n := fun j => hH.eigenvectorBasis j
  let σ : n → ℝ := fun j => Real.sqrt (hH.eigenvalues j)
  let Qv : n → EuclideanSpace ℝ m := fun j => WithLp.toLp 2 (Q *ᵥ (v j).ofLp)
  let u : n → EuclideanSpace ℝ m := fun j => if σ j = 0 then 0 else (σ j)⁻¹ • Qv j
  have hv_ortho : ∀ j₁ j₂, ⟪v j₁, v j₂⟫_ℝ = if j₁ = j₂ then 1 else 0 := by
    intro j₁ j₂
    by_cases h : j₁ = j₂
    · subst h
      have hv1 : ‖v j₁‖ = 1 := hH.eigenvectorBasis.orthonormal.1 j₁
      simp only [↓reduceIte, real_inner_self_eq_norm_sq, hv1, one_pow]
    · simp only [h, ↓reduceIte]
      exact hH.eigenvectorBasis.orthonormal.2 h
  have hv_complete : ∀ i₁ i₂, ∑ j : n, v j i₁ * v j i₂ = if i₁ = i₂ then 1 else 0 := by
    intro i₁ i₂
    have hU := congrFun (congrFun (Unitary.coe_mul_star_self hH.eigenvectorUnitary) i₁) i₂
    simp only [Matrix.mul_apply, Matrix.one_apply] at hU
    simpa [v, Matrix.IsHermitian.eigenvectorUnitary_apply] using hU
  have hQv_inner : ∀ j₁ j₂, ⟪Qv j₁, Qv j₂⟫_ℝ = if j₁ = j₂ then hH.eigenvalues j₁ else 0 := by
    intro j₁ j₂
    have hspec : (Qᵀ * Q) *ᵥ (v j₂).ofLp = hH.eigenvalues j₂ • (v j₂).ofLp :=
      hH.mulVec_eigenvectorBasis j₂
    calc ⟪Qv j₁, Qv j₂⟫_ℝ
        = ∑ k : m, (Q *ᵥ (v j₂).ofLp) k * (Q *ᵥ (v j₁).ofLp) k := by
            rw [PiLp.inner_apply]; simp [Qv]
      _ = (v j₁).ofLp ⬝ᵥ ((Qᵀ * Q) *ᵥ (v j₂).ofLp) := by
            calc ∑ k : m, (Q *ᵥ (v j₂).ofLp) k * (Q *ᵥ (v j₁).ofLp) k
                = ∑ k : m, (Q *ᵥ (v j₂).ofLp) k * ∑ i₁ : n, Q k i₁ * (v j₁).ofLp i₁ := rfl
              _ = ∑ i₁ : n, (v j₁).ofLp i₁ * ∑ k : m, Q k i₁ * (Q *ᵥ (v j₂).ofLp) k := by
                    simp_rw [Finset.mul_sum]
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun k _ => by ring
              _ = (v j₁).ofLp ⬝ᵥ (Qᵀ *ᵥ (Q *ᵥ (v j₂).ofLp)) := rfl
              _ = (v j₁).ofLp ⬝ᵥ ((Qᵀ * Q) *ᵥ (v j₂).ofLp) := by rw [Matrix.mulVec_mulVec]
      _ = hH.eigenvalues j₂ * ⟪v j₁, v j₂⟫_ℝ := by
            rw [hspec, dotProduct_smul, smul_eq_mul, PiLp.inner_apply]
            simp [dotProduct, mul_comm]
      _ = if j₁ = j₂ then hH.eigenvalues j₁ else 0 := by
            rw [hv_ortho]
            split_ifs with h
            · subst h; ring
            · ring
  have hQv_eq : ∀ j, Qv j = σ j • u j := by
    intro j
    by_cases h0 : σ j = 0
    · simp only [u, h0, ↓reduceIte, zero_smul]
      have hsq : ‖Qv j‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, hQv_inner j j, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
        have := congrArg (· ^ 2) h0
        simpa [σ, Real.sq_sqrt (heig_nn j)] using this
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · simp [u, h0, smul_smul]
  have hu_ortho : ∀ j₁ j₂, ⟪u j₁, u j₂⟫_ℝ = if j₁ = j₂ ∧ σ j₁ ≠ 0 then 1 else 0 := by
    intro j₁ j₂
    by_cases h1 : σ j₁ = 0
    · simp [u, h1]
    · by_cases h2 : σ j₂ = 0
      · simp [u, h2]
        intro h; exfalso; exact h1 (h ▸ h2)
      · simp only [u, h1, h2, ↓reduceIte, inner_smul_left, inner_smul_right, hQv_inner,
          conj_trivial]
        by_cases heq : j₁ = j₂
        · subst heq
          simp only [↓reduceIte, h1, ne_eq, not_false_eq_true, and_self]
          have hsq : hH.eigenvalues j₁ = σ j₁ * σ j₁ := (Real.mul_self_sqrt (heig_nn j₁)).symm
          rw [hsq]
          field_simp [h1]
        · simp [heq]
  have hu_norm_le : ∀ j, ‖u j‖ ≤ 1 := by
    intro j
    have hsq : ‖u j‖ ^ 2 ≤ 1 := by
      rw [← real_inner_self_eq_norm_sq, hu_ortho j j]
      split_ifs <;> norm_num
    nlinarith [norm_nonneg (u j)]
  have hv_norm : ∀ j, ‖v j‖ = 1 := by
    intro j
    have hsq : ‖v j‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hv_ortho j j, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    nlinarith [norm_nonneg (v j)]
  have htr_id : ∀ L : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m,
      ∑ i : n, ∑ k : m, Q k i * L (EuclideanSpace.single i 1) k =
        ∑ j : n, σ j * ⟪u j, L (v j)⟫_ℝ := by
    intro L
    have hL_v : ∀ j k, L (v j) k = ∑ i : n, L (EuclideanSpace.single i 1) k * v j i :=
      fun j k => euclideanSpace_apply_sum_single L (v j) k
    have hrhs : ∑ j : n, σ j * ⟪u j, L (v j)⟫_ℝ = ∑ j : n, ⟪Qv j, L (v j)⟫_ℝ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hQv_eq j, inner_smul_left, conj_trivial]
    rw [hrhs]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Qv,
      hL_v, Matrix.mulVec, dotProduct]
    have h1 : ∑ i : n, ∑ k : m, Q k i * L (EuclideanSpace.single i 1) k =
        ∑ k : m, ∑ i₁ : n, ∑ i₂ : n,
          L (EuclideanSpace.single i₁ 1) k * Q k i₂ * (if i₁ = i₂ then (1 : ℝ) else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i₁ _ => ?_
      simp [mul_comm]
    rw [h1]
    simp_rw [← hv_complete]
    have h2 : ∑ k : m, ∑ i₁ : n, ∑ i₂ : n,
          L (EuclideanSpace.single i₁ 1) k * Q k i₂ * (∑ j : n, v j i₁ * v j i₂) =
        ∑ j : n, ∑ k : m,
          (∑ i₁ : n, L (EuclideanSpace.single i₁ 1) k * v j i₁) *
          (∑ i₂ : n, Q k i₂ * v j i₂) := by
      calc ∑ k : m, ∑ i₁ : n, ∑ i₂ : n,
              L (EuclideanSpace.single i₁ 1) k * Q k i₂ * (∑ j : n, v j i₁ * v j i₂)
          = ∑ k : m, ∑ j : n, ∑ i₁ : n, ∑ i₂ : n,
              (L (EuclideanSpace.single i₁ 1) k * v j i₁) * (Q k i₂ * v j i₂) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              simp_rw [Finset.mul_sum]
              trans ∑ i₁ : n, ∑ j : n, ∑ i₂ : n,
                  L (EuclideanSpace.single i₁ 1) k * Q k i₂ * (v j i₁ * v j i₂)
              · refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_comm
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ =>
                  Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => by ring
        _ = ∑ j : n, ∑ k : m,
              (∑ i₁ : n, L (EuclideanSpace.single i₁ 1) k * v j i₁) *
              (∑ i₂ : n, Q k i₂ * v j i₂) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_mul_sum]
    exact h2
  constructor
  · intro L
    rw [htr_id L, real_matrix_traceNorm_eq_sum_sqrt_eigs Q, Finset.mul_sum]
    calc |∑ j : n, σ j * ⟪u j, L (v j)⟫_ℝ|
        ≤ ∑ j : n, |σ j * ⟪u j, L (v j)⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : n, ‖L‖ * σ j := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          have h1 : |⟪u j, L (v j)⟫_ℝ| ≤ ‖u j‖ * ‖L (v j)‖ := abs_real_inner_le_norm _ _
          have h2 : ‖L (v j)‖ ≤ ‖L‖ := by
            simpa [hv_norm j] using L.le_opNorm (v j)
          have h3 : ‖u j‖ * ‖L (v j)‖ ≤ ‖L‖ := by
            calc ‖u j‖ * ‖L (v j)‖ ≤ 1 * ‖L‖ :=
                  mul_le_mul (hu_norm_le j) h2 (norm_nonneg _) zero_le_one
              _ = ‖L‖ := one_mul _
          calc σ j * |⟪u j, L (v j)⟫_ℝ| ≤ σ j * ‖L‖ :=
                mul_le_mul_of_nonneg_left (h1.trans h3) (Real.sqrt_nonneg _)
            _ = ‖L‖ * σ j := mul_comm _ _
  · let Llin : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ m :=
      { toFun := fun x => - ∑ j : n, ⟪v j, x⟫_ℝ • u j
        map_add' := fun x y => by
          simp only [inner_add_right, add_smul, Finset.sum_add_distrib, neg_add]
        map_smul' := fun r x => by
          simp only [inner_smul_right, RingHom.id_apply, mul_smul, ← Finset.smul_sum, smul_neg] }
    let L : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m := Llin.toContinuousLinearMap
    refine ⟨L, ?_, ?_⟩
    · refine ContinuousLinearMap.opNorm_le_bound L zero_le_one fun x => ?_
      rw [one_mul]
      have hLsq : ‖L x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        have h1 : ‖L x‖ ^ 2 = ∑ j : n, (if σ j ≠ 0 then ⟪v j, x⟫_ℝ ^ 2 else 0) := by
          rw [← real_inner_self_eq_norm_sq]
          change ⟪-∑ j, ⟪v j, x⟫_ℝ • u j, -∑ j, ⟪v j, x⟫_ℝ • u j⟫_ℝ = _
          rw [inner_neg_left, inner_neg_right, neg_neg, sum_inner]
          refine Finset.sum_congr rfl fun j₁ _ => ?_
          rw [inner_sum]
          simp only [inner_smul_left, inner_smul_right, conj_trivial, hu_ortho, mul_ite, mul_one,
            mul_zero]
          by_cases h0 : σ j₁ = 0
          · simp [h0]
          · simp only [h0, ne_eq, not_false_eq_true, and_true, Finset.sum_ite_eq, Finset.mem_univ,
              ↓reduceIte, sq]
        have h2 : ∑ j : n, ⟪v j, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
          calc ∑ j : n, (∑ i : n, x i * v j i) ^ 2
              = ∑ j : n, ∑ i₁ : n, ∑ i₂ : n, (x i₁ * v j i₁) * (x i₂ * v j i₂) := by
                  refine Finset.sum_congr rfl fun j _ => by rw [sq, Finset.sum_mul_sum]
            _ = ∑ i₁ : n, ∑ i₂ : n, x i₁ * x i₂ * (∑ j : n, v j i₁ * v j i₂) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun i₁ _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun i₂ _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => by ring
            _ = ∑ i : n, x i ^ 2 := by
                  simp_rw [hv_complete]
                  refine Finset.sum_congr rfl fun i₁ _ => ?_
                  simp [sq]
        rw [h1, ← h2]
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs
        · exact le_rfl
        · exact sq_nonneg _
      nlinarith [norm_nonneg (L x), norm_nonneg x]
    · rw [htr_id L, real_matrix_traceNorm_eq_sum_sqrt_eigs Q, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hLv : L (v j) = - u j := by
        change - ∑ j' : n, ⟪v j', v j⟫_ℝ • u j' = - u j
        simp [hv_ortho]
      rw [hLv, inner_neg_right, hu_ortho j j]
      by_cases h0 : σ j = 0
      · simp [σ, h0]
      · simp [σ, h0]

private def partialTrace2 (ρ : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ) :
    Matrix (Fin d₁) (Fin d₁) ℂ :=
  Matrix.of fun a a' => ∑ b : Fin d₂, ρ (a, b) (a', b)

private def partialTrace1 (ρ : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ) :
    Matrix (Fin d₂) (Fin d₂) ℂ :=
  Matrix.of fun b b' => ∑ a : Fin d₁, ρ (a, b) (a, b')

private theorem partialTrace2_posSemidef {ρ : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ}
    (hρ : ρ.PosSemidef) : (partialTrace2 ρ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext a a'
    simp only [partialTrace2, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum]
    refine Finset.sum_congr rfl fun b _ => congrFun (congrFun hρ.1.eq (a, b)) (a', b)
  · have hsum : star x ⬝ᵥ (partialTrace2 ρ *ᵥ x) =
        ∑ b : Fin d₂,
          star (fun p : Fin d₁ × Fin d₂ => if p.2 = b then x p.1 else 0) ⬝ᵥ
            (ρ *ᵥ fun p : Fin d₁ × Fin d₂ => if p.2 = b then x p.1 else 0) := by
      have hterm : ∀ b : Fin d₂,
          star (fun p : Fin d₁ × Fin d₂ => if p.2 = b then x p.1 else 0) ⬝ᵥ
            (ρ *ᵥ fun p : Fin d₁ × Fin d₂ => if p.2 = b then x p.1 else 0) =
          ∑ a : Fin d₁, star (x a) * ∑ a' : Fin d₁, ρ (a, b) (a', b) * x a' := by
        intro b
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply, apply_ite star,
          star_zero, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
      simp_rw [hterm]
      change ∑ a : Fin d₁, star (x a) * ∑ a' : Fin d₁, (∑ b : Fin d₂, ρ (a, b) (a', b)) * x a' =
        ∑ b : Fin d₂, ∑ a : Fin d₁, star (x a) * ∑ a' : Fin d₁, ρ (a, b) (a', b) * x a'
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    rw [hsum]
    exact Finset.sum_nonneg fun b _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ).2 _

private theorem partialTrace1_posSemidef {ρ : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ}
    (hρ : ρ.PosSemidef) : (partialTrace1 ρ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun y => ?_⟩
  · ext b b'
    simp only [partialTrace1, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum]
    refine Finset.sum_congr rfl fun a _ => congrFun (congrFun hρ.1.eq (a, b)) (a, b')
  · have hsum : star y ⬝ᵥ (partialTrace1 ρ *ᵥ y) =
        ∑ a : Fin d₁,
          star (fun p : Fin d₁ × Fin d₂ => if p.1 = a then y p.2 else 0) ⬝ᵥ
            (ρ *ᵥ fun p : Fin d₁ × Fin d₂ => if p.1 = a then y p.2 else 0) := by
      have hterm : ∀ a : Fin d₁,
          star (fun p : Fin d₁ × Fin d₂ => if p.1 = a then y p.2 else 0) ⬝ᵥ
            (ρ *ᵥ fun p : Fin d₁ × Fin d₂ => if p.1 = a then y p.2 else 0) =
          ∑ b : Fin d₂, star (y b) * ∑ b' : Fin d₂, ρ (a, b) (a, b') * y b' := by
        intro a
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply, apply_ite star,
          star_zero, ite_mul, zero_mul, mul_ite, mul_zero]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        congr 1
        rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp_rw [hterm]
      change ∑ b : Fin d₂, star (y b) * ∑ b' : Fin d₂, (∑ a : Fin d₁, ρ (a, b) (a, b')) * y b' =
        ∑ a : Fin d₁, ∑ b : Fin d₂, star (y b) * ∑ b' : Fin d₂, ρ (a, b) (a, b') * y b'
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    rw [hsum]
    exact Finset.sum_nonneg fun a _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ).2 _

private theorem partialTrace2_trace {ρ : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ} :
    (partialTrace2 ρ).trace = ρ.trace := by
  simp [partialTrace2, Matrix.trace, Matrix.diag, Fintype.sum_prod_type]

private theorem partialTrace1_trace {ρ : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ} :
    (partialTrace1 ρ).trace = ρ.trace := by
  simp only [partialTrace1, Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

private theorem partialTrace2_pairing (ρ : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ)
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) :
    ((A ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) * ρ).trace = (A * partialTrace2 ρ).trace := by
  simp only [partialTrace2, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.of_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_comm

private theorem partialTrace1_pairing (ρ : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    (((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ B) * ρ).trace = (B * partialTrace1 ρ).trace := by
  simp only [partialTrace1, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  trans ∑ a : Fin d₁, ∑ b' : Fin d₂, B b b' * ρ (a, b') (a, b)
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => ?_
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · exact Finset.sum_comm

/-- **Theorem 3** (`arXiv:2308.07019v6`, §3, Eqs. (41)–(51)):
For every bipartite density matrix `ρ ∈ D(ℋ_{d₁} ⊗ ℋ_{d₂})`, `ρ` is non-negative on the entire
class of entanglement witnesses characterized by Eq. (11) if and only if it satisfies the
`(0, 0)` realignment-like (de Vicente) criterion `‖Q‖₁ ≤ √((d₁ - 1)(d₂ - 1) / (d₁ d₂))`. -/
theorem theorem_3_witness_realignment_equivalence
    (B₁ : OrthonormalHermitianBasis d₁ ι₁) (B₂ : OrthonormalHermitianBasis d₂ ι₂)
    (ρ : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ)
    (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1) :
    (∀ (R₀₀ : ℝ) (s : EuclideanSpace ℝ ι₁) (t : EuclideanSpace ℝ ι₂)
        (L : EuclideanSpace ℝ ι₁ →L[ℝ] EuclideanSpace ℝ ι₂),
        affineCond d₁ d₂ R₀₀ s t L →
        0 ≤ (choiMatrix (affineMap B₁ B₂ R₀₀ s t L) * ρ).trace.re) ↔
      (tracelessCorr B₁ B₂ ρ).traceNorm ≤
        Real.sqrt (((d₁ : ℝ) - 1) * ((d₂ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ))) := by
  have hd1 : (0 : ℝ) < d₁ := by exact_mod_cast B₁.pos_dim
  have hd2 : (0 : ℝ) < d₂ := by exact_mod_cast B₂.pos_dim
  have hd1_1 : (0 : ℝ) ≤ (d₁ : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast B₁.pos_dim)
  have hd2_1 : (0 : ℝ) ≤ (d₂ : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast B₂.pos_dim)
  have hsq12 : 0 < Real.sqrt ((d₁ : ℝ) * (d₂ : ℝ)) := Real.sqrt_pos.mpr (mul_pos hd1 hd2)
  -- Local Bloch data r₁, r₂ and real correlation matrix Q_{ki} = Tr((Γ_iᵀ ⊗ Ω_k) ρ) (Eq. (42))
  let r₁ : EuclideanSpace ℝ ι₁ :=
    WithLp.toLp 2 (fun i => (((B₁.elem i)ᵀ ⊗ₖ B₂.elem0) * ρ).trace.re)
  let r₂ : EuclideanSpace ℝ ι₂ :=
    WithLp.toLp 2 (fun k => ((B₁.elem0ᵀ ⊗ₖ B₂.elem k) * ρ).trace.re)
  let Qmat : Matrix ι₂ ι₁ ℝ := Matrix.of fun k i => (((B₁.elem i)ᵀ ⊗ₖ B₂.elem k) * ρ).trace.re
  have hT_herm : ∀ {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}, M.IsHermitian → Mᵀ.IsHermitian := by
    intro d M hM
    ext a b
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using
      congrFun (congrFun hM.eq b) a
  have hK_herm : ∀ {A : Matrix (Fin d₁) (Fin d₁) ℂ} {B : Matrix (Fin d₂) (Fin d₂) ℂ},
      A.IsHermitian → B.IsHermitian → (A ⊗ₖ B).IsHermitian := by
    intro A B hA hB
    ext ⟨a, c⟩ ⟨b, e⟩
    simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
    rw [show star (A b a) = A a b from congrFun (congrFun hA.eq a) b,
      show star (B e c) = B c e from congrFun (congrFun hB.eq c) e]
  -- Eq. (43): Tr(W ρ) = R₀₀ / √(d₁ d₂) + ⟪r₁, s⟫ + ⟪r₂, t⟫ + ∑_i ∑_k Q_{ki} L_{ki}
  have hW_pairing : ∀ (R₀₀ : ℝ) (s : EuclideanSpace ℝ ι₁) (t : EuclideanSpace ℝ ι₂)
      (L : EuclideanSpace ℝ ι₁ →L[ℝ] EuclideanSpace ℝ ι₂),
      (choiMatrix (affineMap B₁ B₂ R₀₀ s t L) * ρ).trace.re =
        R₀₀ / Real.sqrt ((d₁ : ℝ) * (d₂ : ℝ)) + ⟪r₁, s⟫_ℝ + ⟪r₂, t⟫_ℝ +
          ∑ i : ι₁, ∑ k : ι₂, Qmat k i * L (EuclideanSpace.single i 1) k := by
    intro R₀₀ s t L
    rw [choiMatrix_affineMap_eq]
    simp only [Matrix.add_mul, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have h00 : ((B₁.elem0ᵀ ⊗ₖ B₂.elem0) * ρ).trace.re = (Real.sqrt ((d₁ : ℝ) * (d₂ : ℝ)))⁻¹ := by
      have hkron : B₁.elem0ᵀ ⊗ₖ B₂.elem0 =
          (((Real.sqrt ((d₁ : ℝ) * (d₂ : ℝ)))⁻¹ : ℝ) : ℂ) •
            (1 : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ) := by
        ext ⟨a, c⟩ ⟨b, e⟩
        simp only [OrthonormalHermitianBasis.elem0, Matrix.transpose_smul, Matrix.transpose_one,
          Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          Real.sqrt_mul hd1.le, mul_inv, Complex.ofReal_mul]
        by_cases h1 : a = b <;> by_cases h2 : c = e <;> simp [h1, h2]
      rw [hkron, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, hρtr, smul_eq_mul, mul_one,
        Complex.ofReal_re]
    have hr1 : ∑ i : ι₁, s i * (((B₁.elem i)ᵀ ⊗ₖ B₂.elem0) * ρ).trace.re = ⟪r₁, s⟫_ℝ := by
      rw [PiLp.inner_apply]; simp [r₁]
    have hr2 : ∑ k : ι₂, t k * ((B₁.elem0ᵀ ⊗ₖ B₂.elem k) * ρ).trace.re = ⟪r₂, t⟫_ℝ := by
      rw [PiLp.inner_apply]; simp [r₂]
    have hLterm : ∑ k : ι₂, ∑ i : ι₁,
        L (EuclideanSpace.single i 1) k * (((B₁.elem i)ᵀ ⊗ₖ B₂.elem k) * ρ).trace.re =
        ∑ i : ι₁, ∑ k : ι₂, Qmat k i * L (EuclideanSpace.single i 1) k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
        simp [Qmat, mul_comm]
    rw [h00, hr1, hr2, hLterm, div_eq_mul_inv]
  -- Match ‖Qmat‖₁ = ‖tracelessCorr B₁ B₂ ρ‖₁
  have hQ_norm : (Qmat.map Complex.ofReal).traceNorm = (tracelessCorr B₁ B₂ ρ).traceNorm := by
    have hEq : Qmat.map Complex.ofReal = (tracelessCorr B₁ B₂ ρ)ᴴ := by
      ext k i
      simp only [Matrix.map_apply, Qmat, Matrix.of_apply, Matrix.conjTranspose_apply,
        tracelessCorr, correlation]
      have hcomm : (ρ * ((B₁.elem i)ᵀ ⊗ₖ B₂.elem k)).trace =
          (((B₁.elem i)ᵀ ⊗ₖ B₂.elem k) * ρ).trace := Matrix.trace_mul_comm _ _
      have hreal := OrthonormalHermitianBasis.trace_mul_hermitian_real
        (hK_herm (hT_herm (B₁.isHermitian i)) (B₂.isHermitian k)) hρ.1
      rw [hcomm, hreal, Complex.star_def, ← hreal, Complex.conj_ofReal]
    rw [hEq, rectangular_traceNorm_conjTranspose]
  -- Reduced-state Bloch bounds F₁, F₂ ≥ 0 (p. 9, Eq. (50))
  have hr₁_bound : ‖r₁‖ ≤ Real.sqrt (((d₁ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ))) := by
    let ρ₁ := (partialTrace2 ρ)ᵀ
    have hρ₁ : ρ₁.PosSemidef := (partialTrace2_posSemidef hρ).transpose
    have hρ₁tr : ρ₁.trace = 1 := by rw [Matrix.trace_transpose, partialTrace2_trace, hρtr]
    have hr₁_eq : r₁ = (Real.sqrt (d₂ : ℝ))⁻¹ • B₁.blochVec ρ₁ := by
      ext i
      simp only [r₁, OrthonormalHermitianBasis.blochVec, PiLp.smul_apply,
        smul_eq_mul, OrthonormalHermitianBasis.elem0, Matrix.kronecker_smul, Matrix.smul_mul,
        Matrix.trace_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, partialTrace2_pairing]
      congr 1
      have htrT : ((B₁.elem i)ᵀ * partialTrace2 ρ).trace = (B₁.elem i * ρ₁).trace := by
        calc ((B₁.elem i)ᵀ * partialTrace2 ρ).trace
            = (((B₁.elem i)ᵀ * partialTrace2 ρ)ᵀ).trace := (Matrix.trace_transpose _).symm
          _ = (ρ₁ * B₁.elem i).trace := by
              rw [Matrix.transpose_mul, Matrix.transpose_transpose]
          _ = (B₁.elem i * ρ₁).trace := Matrix.trace_mul_comm _ _
      rw [htrT]
    rw [hr₁_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have hle := B₁.blochVec_norm_le_of_posSemidef hρ₁
    have hx0 : B₁.traceCoord ρ₁ = (Real.sqrt (d₁ : ℝ))⁻¹ := by
      rw [B₁.traceCoord_eq_div_sqrt, hρ₁tr]; simp [div_eq_inv_mul]
    rw [hx0] at hle
    calc (Real.sqrt (d₂ : ℝ))⁻¹ * ‖B₁.blochVec ρ₁‖
        ≤ (Real.sqrt (d₂ : ℝ))⁻¹ * ((Real.sqrt (d₁ : ℝ))⁻¹ * Real.sqrt ((d₁ : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = Real.sqrt (((d₁ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ))) := by
          rw [Real.sqrt_div hd1_1, Real.sqrt_mul hd1.le]
          ring
  have hr₂_bound : ‖r₂‖ ≤ Real.sqrt (((d₂ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ))) := by
    let ρ₂ := partialTrace1 ρ
    have hρ₂ : ρ₂.PosSemidef := partialTrace1_posSemidef hρ
    have hρ₂tr : ρ₂.trace = 1 := by rw [partialTrace1_trace, hρtr]
    have hr₂_eq : r₂ = (Real.sqrt (d₁ : ℝ))⁻¹ • B₂.blochVec ρ₂ := by
      ext k
      simp only [r₂, OrthonormalHermitianBasis.blochVec, PiLp.smul_apply,
        smul_eq_mul, OrthonormalHermitianBasis.elem0, Matrix.transpose_smul, Matrix.transpose_one,
        Matrix.smul_kronecker, Matrix.smul_mul, Matrix.trace_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, partialTrace1_pairing]
      rfl
    rw [hr₂_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have hle := B₂.blochVec_norm_le_of_posSemidef hρ₂
    have hx0 : B₂.traceCoord ρ₂ = (Real.sqrt (d₂ : ℝ))⁻¹ := by
      rw [B₂.traceCoord_eq_div_sqrt, hρ₂tr]; simp [div_eq_inv_mul]
    rw [hx0] at hle
    calc (Real.sqrt (d₁ : ℝ))⁻¹ * ‖B₂.blochVec ρ₂‖
        ≤ (Real.sqrt (d₁ : ℝ))⁻¹ * ((Real.sqrt (d₂ : ℝ))⁻¹ * Real.sqrt ((d₂ : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = Real.sqrt (((d₂ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ))) := by
          rw [Real.sqrt_div hd2_1, Real.sqrt_mul hd1.le]
          ring
  obtain ⟨hdual_le, Lopt, hLopt_norm, hLopt_eq⟩ := real_svd_trace_duality Qmat
  constructor
  · intro hAll
    let R₀₀ := Real.sqrt (((d₁ : ℝ) - 1) * ((d₂ : ℝ) - 1))
    have hcond : affineCond d₁ d₂ R₀₀ 0 0 Lopt := by
      unfold affineCond
      simp only [norm_zero, mul_zero, add_zero, zero_add]
      calc R₀₀ * ‖Lopt‖ ≤ R₀₀ * 1 := mul_le_mul_of_nonneg_left hLopt_norm (Real.sqrt_nonneg _)
        _ = R₀₀ := mul_one _
    have h0 := hAll R₀₀ 0 0 Lopt hcond
    rw [hW_pairing R₀₀ 0 0 Lopt, inner_zero_right, inner_zero_right, add_zero, add_zero,
      hLopt_eq, hQ_norm] at h0
    have hRdiv : R₀₀ / Real.sqrt ((d₁ : ℝ) * (d₂ : ℝ)) =
        Real.sqrt (((d₁ : ℝ) - 1) * ((d₂ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ))) :=
      (Real.sqrt_div (mul_nonneg hd1_1 hd2_1) _).symm
    linarith
  · intro hQle R₀₀ s t L hcond
    rw [hW_pairing R₀₀ s t L]
    have h1 : - (‖r₁‖ * ‖s‖) ≤ ⟪r₁, s⟫_ℝ := neg_le_of_abs_le (abs_real_inner_le_norm r₁ s)
    have h2 : - (‖r₂‖ * ‖t‖) ≤ ⟪r₂, t⟫_ℝ := neg_le_of_abs_le (abs_real_inner_le_norm r₂ t)
    have h3 : - (‖L‖ * (tracelessCorr B₁ B₂ ρ).traceNorm) ≤
        ∑ i : ι₁, ∑ k : ι₂, Qmat k i * L (EuclideanSpace.single i 1) k := by
      rw [← hQ_norm]
      exact neg_le_of_abs_le (hdual_le L)
    have hs_term : ‖r₁‖ * ‖s‖ ≤
        Real.sqrt ((d₁ : ℝ) - 1) * ‖s‖ / Real.sqrt ((d₁ : ℝ) * (d₂ : ℝ)) := by
      calc ‖r₁‖ * ‖s‖
          ≤ Real.sqrt (((d₁ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ))) * ‖s‖ :=
            mul_le_mul_of_nonneg_right hr₁_bound (norm_nonneg s)
        _ = Real.sqrt ((d₁ : ℝ) - 1) * ‖s‖ / Real.sqrt ((d₁ : ℝ) * (d₂ : ℝ)) := by
            rw [Real.sqrt_div hd1_1]; ring
    have ht_term : ‖r₂‖ * ‖t‖ ≤
        Real.sqrt ((d₂ : ℝ) - 1) * ‖t‖ / Real.sqrt ((d₁ : ℝ) * (d₂ : ℝ)) := by
      calc ‖r₂‖ * ‖t‖
          ≤ Real.sqrt (((d₂ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ))) * ‖t‖ :=
            mul_le_mul_of_nonneg_right hr₂_bound (norm_nonneg t)
        _ = Real.sqrt ((d₂ : ℝ) - 1) * ‖t‖ / Real.sqrt ((d₁ : ℝ) * (d₂ : ℝ)) := by
            rw [Real.sqrt_div hd2_1]; ring
    have hL_term : ‖L‖ * (tracelessCorr B₁ B₂ ρ).traceNorm ≤
        Real.sqrt (((d₁ : ℝ) - 1) * ((d₂ : ℝ) - 1)) * ‖L‖ / Real.sqrt ((d₁ : ℝ) * (d₂ : ℝ)) := by
      calc ‖L‖ * (tracelessCorr B₁ B₂ ρ).traceNorm
          ≤ ‖L‖ * Real.sqrt (((d₁ : ℝ) - 1) * ((d₂ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ))) :=
            mul_le_mul_of_nonneg_left hQle (norm_nonneg L)
        _ = Real.sqrt (((d₁ : ℝ) - 1) * ((d₂ : ℝ) - 1)) * ‖L‖ /
              Real.sqrt ((d₁ : ℝ) * (d₂ : ℝ)) := by
            rw [Real.sqrt_div (mul_nonneg hd1_1 hd2_1)]; ring
    have hcond_div :
        (Real.sqrt ((d₂ : ℝ) - 1) * ‖t‖ + Real.sqrt ((d₁ : ℝ) - 1) * ‖s‖ +
          Real.sqrt (((d₁ : ℝ) - 1) * ((d₂ : ℝ) - 1)) * ‖L‖) / Real.sqrt ((d₁ : ℝ) * (d₂ : ℝ)) ≤
        R₀₀ / Real.sqrt ((d₁ : ℝ) * (d₂ : ℝ)) :=
      div_le_div_of_nonneg_right hcond hsq12.le
    have hsum_div :
        Real.sqrt ((d₂ : ℝ) - 1) * ‖t‖ / Real.sqrt ((d₁ : ℝ) * (d₂ : ℝ)) +
        Real.sqrt ((d₁ : ℝ) - 1) * ‖s‖ / Real.sqrt ((d₁ : ℝ) * (d₂ : ℝ)) +
        Real.sqrt (((d₁ : ℝ) - 1) * ((d₂ : ℝ) - 1)) * ‖L‖ / Real.sqrt ((d₁ : ℝ) * (d₂ : ℝ)) =
        (Real.sqrt ((d₂ : ℝ) - 1) * ‖t‖ + Real.sqrt ((d₁ : ℝ) - 1) * ‖s‖ +
          Real.sqrt (((d₁ : ℝ) - 1) * ((d₂ : ℝ) - 1)) * ‖L‖) /
          Real.sqrt ((d₁ : ℝ) * (d₂ : ℝ)) := by ring
    linarith

end RealignmentAndEquivalence

end QatlibQuantumEntanglement.Papers.AffRealign23
