module

public import QatlibQuantumEntanglement.Papers.VerticalBell07.VerticalSchmidtScore
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global vertical-measurement optimality for pure and mixed two-qubit states

Complete formalization of Yang Xiang and Shi-Jie Xiong, *Local vertical measurements and
violation of Bell inequality*, `arXiv:0711.0087v1` (Phys. Rev. A 77, 014104 (2008)):

1. Eqs. (5)–(7) & (16): Exact Bell operator `W`, its eigenvalues `{-2√2, 0, 2√2, 0}` and
   orthonormal eigenvectors `η₁, η₂, η₃, η₄`, and the spectral trace formula Eq. (16).
2. Global Ky Fan 2-norm bound for arbitrary local vertical (orthogonal) spin measurements
   `a ⊥ a'`, `b ⊥ b'` on any diagonal correlation tensor.
3. Eqs. (8)–(15) & Figs. 1–2: Global vertical-measurement upper bound `√2 (1 + sin θ)` and
   exact attainment for arbitrary pure two-qubit states `|ψ(θ, χ)⟩`, independence of `χ`,
   exact violation threshold `sin θ > √2 - 1`, and maximal violation `2√2` iff `sin θ = 1`.
4. Eq. (17) & Fig. 3: Exact global vertical-measurement optimum
   `√2 (max (7/9) (2λ/9) + 2λ/9)` for the mixed state `ρ(λ)` (`0 ≤ λ ≤ 4`), exact turning
   point `λ = 7/2`, exact violation threshold `C(λ) = 2λ/9 > √2 - 7/9` (hence `C(λ) > 0.6`),
   and impossibility of reaching the Tsirelson bound `2√2`.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.VerticalBell07

open Real Matrix
open scoped Kronecker
open QatlibQuantumEntanglement.Concepts.Separability.XBlocks
open QatlibQuantumEntanglement.Papers.NessBell20
open QatlibQuantumEntanglement.Papers.FullBloch25

/-! ## Local vertical measurement predicates and Bell expectation -/

/-- A unit vector in `ℝ³` representing a spin measurement axis. -/
def IsUnitVec (v : Fin 3 → ℝ) : Prop :=
  (∑ i : Fin 3, v i ^ 2) = 1

/-- An orthogonal pair of unit vectors (local vertical measurements `a · a' = 0`). -/
def IsOrthoPair (v v' : Fin 3 → ℝ) : Prop :=
  IsUnitVec v ∧ IsUnitVec v' ∧ (∑ i : Fin 3, v i * v' i) = 0

/-- Bell operator `W = A ⊗ (B + B') + A' ⊗ (B - B')` for local Bloch axes `a, a', b, b'` (Eq. (1)). -/
noncomputable def bellOp (a a' b b' : Fin 3 → ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  observable a ⊗ₖ (observable b + observable b') +
    observable a' ⊗ₖ (observable b - observable b')

/-- Standard vertical Bell operator `W` of Eqs. (5)–(6). -/
noncomputable def standardW : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  bellOp axisZ axisX (bob false) (bob true)

/-- Real CHSH expectation value `Tr(ρ · W(a, a', b, b'))` for a two-qubit matrix `ρ`. -/
noncomputable def bellExp (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (a a' b b' : Fin 3 → ℝ) : ℝ :=
  (ρ * bellOp a a' b b').trace.re

/-! ## Eqs. (6)–(7) and Eq. (16): Exact spectrum of `W` -/

/-- Eigenvector `η₁ = (1, 0, 0, 1)ᵀ / √2` of `W` with eigenvalue `-2√2` (Eq. (7)). -/
noncomputable def eta1 : Fin 2 × Fin 2 → ℂ := fun p =>
  if p = (0, 0) ∨ p = (1, 1) then ((Real.sqrt 2)⁻¹ : ℝ) else 0

/-- Eigenvector `η₂ = (-1, 0, 0, 1)ᵀ / √2` of `W` with eigenvalue `0` (Eq. (7)). -/
noncomputable def eta2 : Fin 2 × Fin 2 → ℂ := fun p =>
  if p = (0, 0) then -((Real.sqrt 2)⁻¹ : ℝ)
  else if p = (1, 1) then ((Real.sqrt 2)⁻¹ : ℝ) else 0

/-- Eigenvector `η₃ = (0, -1, 1, 0)ᵀ / √2` of `W` with eigenvalue `2√2` (Eq. (7)). -/
noncomputable def eta3 : Fin 2 × Fin 2 → ℂ := fun p =>
  if p = (0, 1) then -((Real.sqrt 2)⁻¹ : ℝ)
  else if p = (1, 0) then ((Real.sqrt 2)⁻¹ : ℝ) else 0

/-- Eigenvector `η₄ = (0, 1, 1, 0)ᵀ / √2` of `W` with eigenvalue `0` (Eq. (7)). -/
noncomputable def eta4 : Fin 2 × Fin 2 → ℂ := fun p =>
  if p = (0, 1) ∨ p = (1, 0) then ((Real.sqrt 2)⁻¹ : ℝ) else 0

/-- Rank-one projector `|v⟩⟨v|` on `ℂ² ⊗ ℂ²`. -/
def ketBra (v : Fin 2 × Fin 2 → ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun i j => v i * star (v j)

/-- Exact Eq. (6) matrix entries of the standard vertical Bell operator `W`. -/
theorem standardW_entries :
    standardW (0, 0) (0, 0) = -(Real.sqrt 2 : ℂ) ∧
    standardW (0, 0) (1, 1) = -(Real.sqrt 2 : ℂ) ∧
    standardW (0, 1) (0, 1) = (Real.sqrt 2 : ℂ) ∧
    standardW (0, 1) (1, 0) = -(Real.sqrt 2 : ℂ) ∧
    standardW (1, 0) (0, 1) = -(Real.sqrt 2 : ℂ) ∧
    standardW (1, 0) (1, 0) = (Real.sqrt 2 : ℂ) ∧
    standardW (1, 1) (0, 0) = -(Real.sqrt 2 : ℂ) ∧
    standardW (1, 1) (1, 1) = -(Real.sqrt 2 : ℂ) := by
  have hs : (Real.sqrt 2 : ℂ) / 2 + (Real.sqrt 2 : ℂ) / 2 = (Real.sqrt 2 : ℂ) := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [standardW, bellOp, observable, axisX, axisZ, bob, Matrix.kroneckerMap_apply] <;>
    ring

/-- Eq. (7): `η₁, η₂, η₃, η₄` are eigenvectors of `W` with eigenvalues `-2√2, 0, 2√2, 0`. -/
theorem standardW_eigenvectors :
    standardW *ᵥ eta1 = (-(2 * Real.sqrt 2) : ℂ) • eta1 ∧
    standardW *ᵥ eta2 = 0 ∧
    standardW *ᵥ eta3 = ((2 * Real.sqrt 2) : ℂ) • eta3 ∧
    standardW *ᵥ eta4 = 0 := by
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext ⟨a, b⟩
    fin_cases a <;> fin_cases b <;>
      simp [standardW, bellOp, observable, axisX, axisZ, bob, eta1, eta2, eta3, eta4,
        Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.kroneckerMap_apply] <;>
      field_simp [hne] <;>
      ring

/-- Eq. (7) spectral decomposition of `W`: `W = 2√2 (|η₃⟩⟨η₃| - |η₁⟩⟨η₁|)`. -/
theorem standardW_spectral_decomp :
    standardW = ((2 * Real.sqrt 2 : ℝ) : ℂ) • (ketBra eta3 - ketBra eta1) := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [standardW, bellOp, observable, axisX, axisZ, bob, ketBra, eta1, eta3,
      Matrix.kroneckerMap_apply] <;>
    field_simp [hne] <;>
    (try ring_nf) <;>
    (try simp only [hsq]) <;>
    (try norm_num)

/-- Eq. (16): For any local unitary `U` and state `ρ`,
`Tr(U† W U ρ) = 2√2 (Tr(U† |η₃⟩⟨η₃| U ρ) - Tr(U† |η₁⟩⟨η₁| U ρ))`. -/
theorem eq16_trace_formula (U ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (Uᴴ * standardW * U * ρ).trace =
      ((2 * Real.sqrt 2 : ℝ) : ℂ) *
        ((Uᴴ * ketBra eta3 * U * ρ).trace - (Uᴴ * ketBra eta1 * U * ρ).trace) := by
  rw [standardW_spectral_decomp]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul]

/-! ## Elementary Ky Fan 2-norm bound for arbitrary orthogonal local measurements -/

/-- For any orthogonal unit pair `v ⊥ v'` in `ℝ³`, each coordinate satisfies `v_k² + v'_k² ≤ 1`. -/
theorem orthoPair_coord_sq_le_one {v v' : Fin 3 → ℝ} (h : IsOrthoPair v v') (k : Fin 3) :
    v k ^ 2 + v' k ^ 2 ≤ 1 := by
  rcases h with ⟨hv, hv', hdot⟩
  unfold IsUnitVec at hv hv'
  simp only [Fin.sum_univ_three] at hv hv' hdot
  fin_cases k
  · change v 0 ^ 2 + v' 0 ^ 2 ≤ 1
    have hid : v 0 ^ 2 + v' 0 ^ 2 + (v 1 * v' 2 - v 2 * v' 1) ^ 2 = 1 := by
      linear_combination (1 - v 0 ^ 2) * hv' + (v' 1 ^ 2 + v' 2 ^ 2) * hv -
        (v 1 * v' 1 + v 2 * v' 2 - v 0 * v' 0) * hdot
    nlinarith [sq_nonneg (v 1 * v' 2 - v 2 * v' 1)]
  · change v 1 ^ 2 + v' 1 ^ 2 ≤ 1
    have hid : v 1 ^ 2 + v' 1 ^ 2 + (v 2 * v' 0 - v 0 * v' 2) ^ 2 = 1 := by
      linear_combination (1 - v 1 ^ 2) * hv' + (v' 2 ^ 2 + v' 0 ^ 2) * hv -
        (v 2 * v' 2 + v 0 * v' 0 - v 1 * v' 1) * hdot
    nlinarith [sq_nonneg (v 2 * v' 0 - v 0 * v' 2)]
  · change v 2 ^ 2 + v' 2 ^ 2 ≤ 1
    have hid : v 2 ^ 2 + v' 2 ^ 2 + (v 0 * v' 1 - v 1 * v' 0) ^ 2 = 1 := by
      linear_combination (1 - v 2 ^ 2) * hv' + (v' 0 ^ 2 + v' 1 ^ 2) * hv -
        (v 0 * v' 0 + v 1 * v' 1 - v 2 * v' 2) * hdot
    nlinarith [sq_nonneg (v 0 * v' 1 - v 1 * v' 0)]

/-- Normalized bisectors `(b + b') / √2` and `(b - b') / √2` of an orthogonal unit pair
form another orthogonal unit pair. -/
theorem orthoPair_bisectors {b b' : Fin 3 → ℝ} (hb : IsOrthoPair b b') :
    IsOrthoPair (fun i => (b i + b' i) / Real.sqrt 2) (fun i => (b i - b' i) / Real.sqrt 2) := by
  rcases hb with ⟨h1, h2, hdot⟩
  unfold IsUnitVec at h1 h2
  simp only [Fin.sum_univ_three] at h1 h2 hdot
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [IsUnitVec, Fin.sum_univ_three] <;>
    field_simp [hne] <;>
    nlinarith [hs, h1, h2, hdot]

/-- Ky Fan 2-norm bound for diagonal correlation matrices: for any orthogonal pairs `a ⊥ a'`
and `b ⊥ b'`, the vertical Bell expectation is bounded by `√2` times the sum of the two
largest absolute diagonal entries `|t₀|, |t₁|, |t₂|`. -/
theorem diagonal_vertical_bound (t₀ t₁ t₂ : ℝ) {a a' b b' : Fin 3 → ℝ}
    (ha : IsOrthoPair a a') (hb : IsOrthoPair b b') :
    |t₀ * (a 0 * (b 0 + b' 0) + a' 0 * (b 0 - b' 0)) +
      t₁ * (a 1 * (b 1 + b' 1) + a' 1 * (b 1 - b' 1)) +
      t₂ * (a 2 * (b 2 + b' 2) + a' 2 * (b 2 - b' 2))| ≤
      Real.sqrt 2 * max (|t₀| + |t₁|) (max (|t₀| + |t₂|) (|t₁| + |t₂|)) := by
  let u : Fin 3 → ℝ := fun i => (b i + b' i) / Real.sqrt 2
  let v : Fin 3 → ℝ := fun i => (b i - b' i) / Real.sqrt 2
  have huv : IsOrthoPair u v := orthoPair_bisectors hb
  have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrew :
      t₀ * (a 0 * (b 0 + b' 0) + a' 0 * (b 0 - b' 0)) +
        t₁ * (a 1 * (b 1 + b' 1) + a' 1 * (b 1 - b' 1)) +
        t₂ * (a 2 * (b 2 + b' 2) + a' 2 * (b 2 - b' 2)) =
      Real.sqrt 2 *
        (t₀ * (a 0 * u 0 + a' 0 * v 0) +
          t₁ * (a 1 * u 1 + a' 1 * v 1) +
          t₂ * (a 2 * u 2 + a' 2 * v 2)) := by
    dsimp [u, v]
    have hne : Real.sqrt 2 ≠ 0 := hspos.ne'
    field_simp [hne]
  rw [hrew, abs_mul, abs_of_pos hspos]
  refine mul_le_mul_of_nonneg_left ?_ hspos.le
  let p : Fin 3 → ℝ := fun k => |a k * u k + a' k * v k|
  have hp0 : ∀ k : Fin 3, 0 ≤ p k := fun k => abs_nonneg _
  have hp1 : ∀ k : Fin 3, p k ≤ 1 := by
    intro k
    have hca := orthoPair_coord_sq_le_one ha k
    have hcu := orthoPair_coord_sq_le_one huv k
    have hcs : (a k * u k + a' k * v k) ^ 2 ≤ (a k ^ 2 + a' k ^ 2) * (u k ^ 2 + v k ^ 2) := by
      nlinarith [sq_nonneg (a k * v k - a' k * u k)]
    have hsq1 : (a k * u k + a' k * v k) ^ 2 ≤ 1 := by
      have ha0 : 0 ≤ a k ^ 2 + a' k ^ 2 := by positivity
      have hu0 : 0 ≤ u k ^ 2 + v k ^ 2 := by positivity
      nlinarith
    have habs : |a k * u k + a' k * v k| ^ 2 ≤ 1 ^ 2 := by simpa [sq_abs] using hsq1
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp habs
  have hpsum : p 0 + p 1 + p 2 ≤ 2 := by
    have hle : ∀ k : Fin 3, p k ≤ (a k ^ 2 + a' k ^ 2 + u k ^ 2 + v k ^ 2) / 2 := by
      intro k
      have hpos : a k * u k + a' k * v k ≤ (a k ^ 2 + a' k ^ 2 + u k ^ 2 + v k ^ 2) / 2 := by
        nlinarith [sq_nonneg (a k - u k), sq_nonneg (a' k - v k)]
      have hneg : -(a k * u k + a' k * v k) ≤ (a k ^ 2 + a' k ^ 2 + u k ^ 2 + v k ^ 2) / 2 := by
        nlinarith [sq_nonneg (a k + u k), sq_nonneg (a' k + v k)]
      exact abs_le.mpr ⟨by linarith, hpos⟩
    have ha1 := ha.1; have ha2 := ha.2.1; have hu1 := huv.1; have hu2 := huv.2.1
    unfold IsUnitVec at ha1 ha2 hu1 hu2
    simp only [Fin.sum_univ_three] at ha1 ha2 hu1 hu2
    linarith [hle 0, hle 1, hle 2]
  have htri :
      |t₀ * (a 0 * u 0 + a' 0 * v 0) + t₁ * (a 1 * u 1 + a' 1 * v 1) +
          t₂ * (a 2 * u 2 + a' 2 * v 2)| ≤
        |t₀| * p 0 + |t₁| * p 1 + |t₂| * p 2 := by
    have h1 := abs_add_le (t₀ * (a 0 * u 0 + a' 0 * v 0) + t₁ * (a 1 * u 1 + a' 1 * v 1))
      (t₂ * (a 2 * u 2 + a' 2 * v 2))
    have h2 := abs_add_le (t₀ * (a 0 * u 0 + a' 0 * v 0)) (t₁ * (a 1 * u 1 + a' 1 * v 1))
    simp only [abs_mul] at h1 h2
    dsimp [p]
    linarith
  refine htri.trans ?_
  let d₀ := |t₀|; let d₁ := |t₁|; let d₂ := |t₂|
  have hM01 : d₀ + d₁ ≤ max (d₀ + d₁) (max (d₀ + d₂) (d₁ + d₂)) := le_max_left _ _
  have hM02 : d₀ + d₂ ≤ max (d₀ + d₁) (max (d₀ + d₂) (d₁ + d₂)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hM12 : d₁ + d₂ ≤ max (d₀ + d₁) (max (d₀ + d₂) (d₁ + d₂)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hp00 := hp0 0; have hp01 := hp0 1; have hp02 := hp0 2
  have hp10 := hp1 0; have hp11 := hp1 1; have hp12 := hp1 2
  have hd0 : 0 ≤ d₀ := abs_nonneg _
  have hd1 : 0 ≤ d₁ := abs_nonneg _
  have hd2 : 0 ≤ d₂ := abs_nonneg _
  -- Case split on the smallest of d₀, d₁, d₂
  rcases le_total d₂ d₀ with h20 | h02 <;> rcases le_total d₂ d₁ with h21 | h12
  · -- d₂ ≤ d₀ and d₂ ≤ d₁ ⇒ d₀ p₀ + d₁ p₁ + d₂ p₂ ≤ d₀ + d₁
    have hle : d₀ * p 0 + d₁ * p 1 + d₂ * p 2 ≤ d₀ + d₁ := by
      nlinarith [mul_nonneg (show 0 ≤ d₀ - d₂ by linarith) (show 0 ≤ 1 - p 0 by linarith),
        mul_nonneg (show 0 ≤ d₁ - d₂ by linarith) (show 0 ≤ 1 - p 1 by linarith),
        mul_nonneg hd2 (show 0 ≤ 2 - p 0 - p 1 - p 2 by linarith)]
    linarith
  · -- d₁ ≤ d₂ ≤ d₀ ⇒ d₀ p₀ + d₁ p₁ + d₂ p₂ ≤ d₀ + d₂
    have hle : d₀ * p 0 + d₁ * p 1 + d₂ * p 2 ≤ d₀ + d₂ := by
      nlinarith [mul_nonneg (show 0 ≤ d₀ - d₁ by linarith) (show 0 ≤ 1 - p 0 by linarith),
        mul_nonneg (show 0 ≤ d₂ - d₁ by linarith) (show 0 ≤ 1 - p 2 by linarith),
        mul_nonneg hd1 (show 0 ≤ 2 - p 0 - p 1 - p 2 by linarith)]
    linarith
  · -- d₀ ≤ d₂ ≤ d₁ ⇒ d₀ p₀ + d₁ p₁ + d₂ p₂ ≤ d₁ + d₂
    have hle : d₀ * p 0 + d₁ * p 1 + d₂ * p 2 ≤ d₁ + d₂ := by
      nlinarith [mul_nonneg (show 0 ≤ d₁ - d₀ by linarith) (show 0 ≤ 1 - p 1 by linarith),
        mul_nonneg (show 0 ≤ d₂ - d₀ by linarith) (show 0 ≤ 1 - p 2 by linarith),
        mul_nonneg hd0 (show 0 ≤ 2 - p 0 - p 1 - p 2 by linarith)]
    linarith
  · -- d₀ ≤ d₂ and d₁ ≤ d₂
    rcases le_total d₀ d₁ with h01 | h10
    · have hle : d₀ * p 0 + d₁ * p 1 + d₂ * p 2 ≤ d₁ + d₂ := by
        nlinarith [mul_nonneg (show 0 ≤ d₁ - d₀ by linarith) (show 0 ≤ 1 - p 1 by linarith),
          mul_nonneg (show 0 ≤ d₂ - d₀ by linarith) (show 0 ≤ 1 - p 2 by linarith),
          mul_nonneg hd0 (show 0 ≤ 2 - p 0 - p 1 - p 2 by linarith)]
      linarith
    · have hle : d₀ * p 0 + d₁ * p 1 + d₂ * p 2 ≤ d₀ + d₂ := by
        nlinarith [mul_nonneg (show 0 ≤ d₀ - d₁ by linarith) (show 0 ≤ 1 - p 0 by linarith),
          mul_nonneg (show 0 ≤ d₂ - d₁ by linarith) (show 0 ≤ 1 - p 2 by linarith),
          mul_nonneg hd1 (show 0 ≤ 2 - p 0 - p 1 - p 2 by linarith)]
      linarith

/-! ## Pure two-qubit state global vertical optimality (Eqs. (9), (12)–(15), Figs. 1–2) -/

/-- General pure two-qubit Schmidt state `|ψ(θ, χ)⟩ = cos(θ/2)|01⟩ + e^{iχ} sin(θ/2)|10⟩` (Eq. (9)). -/
noncomputable def pureKet (θ χ : ℝ) : Fin 2 × Fin 2 → ℂ
  | (0, 1) => ((Real.cos (θ / 2) : ℝ) : ℂ)
  | (1, 0) => Complex.exp (Complex.I * (χ : ℂ)) * ((Real.sin (θ / 2) : ℝ) : ℂ)
  | _ => 0

/-- Density matrix `|ψ(θ, χ)⟩⟨ψ(θ, χ)|` of Eq. (9). -/
noncomputable def pureRho (θ χ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ketBra (pureKet θ χ)

/-- Rotation of a Bloch vector `b` in the `(x, y)` plane by angle `χ`. -/
noncomputable def rotZ (χ : ℝ) (b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![Real.cos χ * b 0 - Real.sin χ * b 1,
    Real.sin χ * b 0 + Real.cos χ * b 1,
    b 2]

/-- `rotZ χ` preserves orthogonal pairs of unit vectors. -/
theorem rotZ_orthoPair (χ : ℝ) {b b' : Fin 3 → ℝ} (hb : IsOrthoPair b b') :
    IsOrthoPair (rotZ χ b) (rotZ χ b') := by
  rcases hb with ⟨h1, h2, hdot⟩
  unfold IsUnitVec at h1 h2
  simp only [Fin.sum_univ_three] at h1 h2 hdot
  have hsc := Real.sin_sq_add_cos_sq χ
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [IsUnitVec, Fin.sum_univ_three, rotZ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
  · linear_combination h1 + (b 0 ^ 2 + b 1 ^ 2) * hsc
  · linear_combination h2 + (b' 0 ^ 2 + b' 1 ^ 2) * hsc
  · linear_combination hdot + (b 0 * b' 0 + b 1 * b' 1) * hsc

/-- Exact correlation function of `|ψ(θ, χ)⟩`: equals a diagonal tensor `(sin θ, sin θ, -1)`
after rotating Bob's vector in the `xy`-plane by `χ`. -/
theorem pureRho_corr (θ χ : ℝ) (a b : Fin 3 → ℝ) :
    (pureRho θ χ * (observable a ⊗ₖ observable b)).trace.re =
      Real.sin θ * (a 0 * rotZ χ b 0 + a 1 * rotZ χ b 1) - a 2 * rotZ χ b 2 := by
  have hexp : Complex.exp (Complex.I * (χ : ℂ)) =
      ((Real.cos χ : ℝ) : ℂ) + ((Real.sin χ : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
  have hconj : (starRingEnd ℂ) (Complex.exp (Complex.I * (χ : ℂ))) =
      ((Real.cos χ : ℝ) : ℂ) - ((Real.sin χ : ℝ) : ℂ) * Complex.I := by
    rw [hexp, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hsc := Real.sin_sq_add_cos_sq (θ / 2)
  have hsin2 : 2 * Real.sin (θ / 2) * Real.cos (θ / 2) = Real.sin θ := by
    have := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    linarith
  have hcs2 : Real.cos χ ^ 2 + Real.sin χ ^ 2 = 1 := by
    linarith [Real.sin_sq_add_cos_sq χ]
  simp only [pureRho, ketBra, pureKet, observable, rotZ, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Complex.star_def, map_zero, map_mul, Complex.conj_ofReal]
  rw [hconj, hexp]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.zero_re, Complex.zero_im]
  linear_combination
    -a 2 * b 2 * Real.sin (θ / 2) ^ 2 * hcs2
    - a 2 * b 2 * hsc
    + (a 0 * (Real.cos χ * b 0 - Real.sin χ * b 1) +
        a 1 * (Real.sin χ * b 0 + Real.cos χ * b 1)) * hsin2

/-- **Global pure-state vertical-measurement upper bound (Eq. (13), Figs. 1–2)**:
For EVERY pure two-qubit state `|ψ(θ, χ)⟩` (`0 ≤ θ ≤ π`, arbitrary `χ`) and EVERY local
vertical measurement scheme `a ⊥ a'`, `b ⊥ b'`,
`|⟨W⟩_{ψ(θ, χ)}| ≤ √2 (1 + sin θ)`. -/
theorem pureRho_vertical_upper_bound {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) (χ : ℝ)
    {a a' b b' : Fin 3 → ℝ} (ha : IsOrthoPair a a') (hb : IsOrthoPair b b') :
    |bellExp (pureRho θ χ) a a' b b'| ≤ Real.sqrt 2 * (1 + Real.sin θ) := by
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ
  have hsin_le : Real.sin θ ≤ 1 := Real.sin_le_one θ
  have hexp_split :
      bellExp (pureRho θ χ) a a' b b' =
        Real.sin θ * (a 0 * (rotZ χ b 0 + rotZ χ b' 0) + a' 0 * (rotZ χ b 0 - rotZ χ b' 0)) +
        Real.sin θ * (a 1 * (rotZ χ b 1 + rotZ χ b' 1) + a' 1 * (rotZ χ b 1 - rotZ χ b' 1)) +
        (-1 : ℝ) * (a 2 * (rotZ χ b 2 + rotZ χ b' 2) + a' 2 * (rotZ χ b 2 - rotZ χ b' 2)) := by
    have hlin :
        bellExp (pureRho θ χ) a a' b b' =
          (pureRho θ χ * (observable a ⊗ₖ observable b)).trace.re +
          (pureRho θ χ * (observable a ⊗ₖ observable b')).trace.re +
          (pureRho θ χ * (observable a' ⊗ₖ observable b)).trace.re -
          (pureRho θ χ * (observable a' ⊗ₖ observable b')).trace.re := by
      unfold bellExp bellOp
      have hsub : observable a' ⊗ₖ (observable b - observable b') =
          observable a' ⊗ₖ observable b - observable a' ⊗ₖ observable b' := by
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        simp [Matrix.kroneckerMap_apply, mul_sub]
      rw [hsub, Matrix.kronecker_add]
      simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
        Complex.add_re, Complex.sub_re]
      ring
    rw [hlin, pureRho_corr, pureRho_corr, pureRho_corr, pureRho_corr]
    ring
  rw [hexp_split]
  have hbd := diagonal_vertical_bound (Real.sin θ) (Real.sin θ) (-1) ha (rotZ_orthoPair χ hb)
  have hmax :
      max (|Real.sin θ| + |Real.sin θ|) (max (|Real.sin θ| + |(-1 : ℝ)|) (|Real.sin θ| + |(-1 : ℝ)|)) =
        1 + Real.sin θ := by
    rw [abs_of_nonneg hsin_nn, abs_neg, abs_one, max_self, max_eq_right (by linarith)]
    ring
  rwa [hmax] at hbd

/-- **Exact attainment for every `(θ, χ)` (Eqs. (13)–(15), Fig. 2)**:
There exists a local vertical measurement scheme `(a ⊥ a', b ⊥ b')` achieving
`|⟨W⟩_{ψ(θ, χ)}| = √2 (1 + sin θ)`, confirming independence of `χ`. -/
theorem pureRho_vertical_attained {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) (χ : ℝ) :
    ∃ a a' b b' : Fin 3 → ℝ,
      IsOrthoPair a a' ∧ IsOrthoPair b b' ∧
      |bellExp (pureRho θ χ) a a' b b'| = Real.sqrt 2 * (1 + Real.sin θ) := by
  -- Choose a = axisZ, a' = -axisX, and Bob = rotZ (-χ) applied to bob false / bob true
  let a' : Fin 3 → ℝ := fun i => -axisX i
  let b := rotZ (-χ) (bob false)
  let b' := rotZ (-χ) (bob true)
  have ha : IsOrthoPair axisZ a' := by
    have hv := vertical_axes
    refine ⟨hv.2.1, ?_, ?_⟩
    · unfold IsUnitVec
      simpa [a', neg_sq] using hv.1
    · have hdot : (∑ i : Fin 3, axisZ i * axisX i) = 0 := by
        simpa [mul_comm] using hv.2.2.2.2.1
      simpa [a', mul_neg, Finset.sum_neg_distrib] using congrArg Neg.neg hdot
  have hbob : IsOrthoPair (bob false) (bob true) := by
    have hv := vertical_axes
    exact ⟨hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.2⟩
  have hb : IsOrthoPair b b' := rotZ_orthoPair (-χ) hbob
  refine ⟨axisZ, a', b, b', ha, hb, ?_⟩
  have hrot_cancel : ∀ v : Fin 3 → ℝ, rotZ χ (rotZ (-χ) v) = v := by
    intro v
    have hsc := Real.sin_sq_add_cos_sq χ
    ext i
    fin_cases i <;>
      simp [rotZ, Real.cos_neg, Real.sin_neg]
    · linear_combination v 0 * hsc
    · linear_combination v 1 * hsc
  have hlin :
      bellExp (pureRho θ χ) axisZ a' b b' =
        (pureRho θ χ * (observable axisZ ⊗ₖ observable b)).trace.re +
        (pureRho θ χ * (observable axisZ ⊗ₖ observable b')).trace.re +
        (pureRho θ χ * (observable a' ⊗ₖ observable b)).trace.re -
        (pureRho θ χ * (observable a' ⊗ₖ observable b')).trace.re := by
    unfold bellExp bellOp
    have hsub : observable a' ⊗ₖ (observable b - observable b') =
        observable a' ⊗ₖ observable b - observable a' ⊗ₖ observable b' := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp [Matrix.kroneckerMap_apply, mul_sub]
    rw [hsub, Matrix.kronecker_add]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
      Complex.add_re, Complex.sub_re]
    ring
  rw [hlin, pureRho_corr, pureRho_corr, pureRho_corr, pureRho_corr]
  simp only [a', b, b', hrot_cancel, axisZ, axisX, bob, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]
  have hval :
      (Real.sin θ * (0 * (-1 * Real.sqrt 2 / 2) + 0 * 0) - 1 * -(Real.sqrt 2 / 2)) +
      (Real.sin θ * (0 * (1 * Real.sqrt 2 / 2) + 0 * 0) - 1 * -(Real.sqrt 2 / 2)) +
      (Real.sin θ * (-1 * (-1 * Real.sqrt 2 / 2) + -0 * 0) - -0 * -(Real.sqrt 2 / 2)) -
      (Real.sin θ * (-1 * (1 * Real.sqrt 2 / 2) + -0 * 0) - -0 * -(Real.sqrt 2 / 2)) =
      Real.sqrt 2 * (1 + Real.sin θ) := by ring
  rw [hval, abs_of_nonneg]
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ
  positivity

/-- Exact pure-state vertical violation threshold (Eq. (15)):
a pure state `|ψ(θ, χ)⟩` (`0 ≤ θ ≤ π`) violates the CHSH inequality under some local vertical
measurement iff its concurrence `sin θ` exceeds `√2 - 1`. -/
theorem pureRho_violation_iff {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) (χ : ℝ) :
    (∃ a a' b b' : Fin 3 → ℝ,
      IsOrthoPair a a' ∧ IsOrthoPair b b' ∧ 2 < |bellExp (pureRho θ χ) a a' b b'|) ↔
    Real.sqrt 2 - 1 < Real.sin θ := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · rintro ⟨a, a', b, b', ha, hb, hgt⟩
    have hle := pureRho_vertical_upper_bound hθ0 hθπ χ ha hb
    have h2 : Real.sqrt 2 * Real.sqrt 2 < Real.sqrt 2 * (1 + Real.sin θ) := by
      have : Real.sqrt 2 * Real.sqrt 2 = 2 := by nlinarith [hs]
      linarith
    have h1 := (mul_lt_mul_iff_right₀ hp).mp h2
    linarith
  · intro hsin
    obtain ⟨a, a', b, b', ha, hb, heq⟩ := pureRho_vertical_attained hθ0 hθπ χ
    refine ⟨a, a', b, b', ha, hb, ?_⟩
    rw [heq]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := by nlinarith [hs]
    nlinarith [mul_lt_mul_of_pos_left (show Real.sqrt 2 < 1 + Real.sin θ by linarith) hp]

/-- Maximal Tsirelson violation `2√2` under local vertical measurements occurs iff `sin θ = 1`
(maximally entangled pure state, `θ = π/2`). -/
theorem pureRho_maximal_iff (θ : ℝ) :
    Real.sqrt 2 * (1 + Real.sin θ) = 2 * Real.sqrt 2 ↔ Real.sin θ = 1 := by
  have hp : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  constructor
  · intro h
    have : Real.sqrt 2 * (Real.sin θ - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h1
    · exact absurd h0 hp
    · linarith
  · intro h; rw [h]; ring

/-! ## Mixed state Eq. (17) and Fig. 3: Global vertical optimum and concurrence threshold -/

/-- The `y`-axis unit vector in `ℝ³`. -/
def axisY : Fin 3 → ℝ := ![0, 1, 0]

/-- The mixed two-qubit state `ρ(λ)` of Eq. (17) (`0 ≤ λ ≤ 4`):
`ρ(λ) = (1/9)|00⟩⟨00| + (4/9)|01⟩⟨01| + (4/9)|10⟩⟨10| + (λ/9)(|01⟩⟨10| + |10⟩⟨01|)`. -/
noncomputable def mixedRho (lam : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  NessBell20.density (1 / 9) (4 / 9) (4 / 9) 0 0 (lam / 9)

/-- Exact closed-form global vertical optimum `W_max(λ) = √2 (max (7/9) (2λ/9) + 2λ/9)`
for the mixed state `ρ(λ)` of Eq. (17) and Fig. 3. -/
noncomputable def mixedOptimal (lam : ℝ) : ℝ :=
  Real.sqrt 2 * (max (7 / 9 : ℝ) (2 * lam / 9) + 2 * lam / 9)

/-- Exact matrix entries of `ρ(λ)` matching Eq. (17) of Xiang and Xiong (2007). -/
theorem mixedRho_entries (lam : ℝ) :
    mixedRho lam (0, 0) (0, 0) = (1 / 9 : ℂ) ∧
    mixedRho lam (0, 1) (0, 1) = (4 / 9 : ℂ) ∧
    mixedRho lam (1, 0) (1, 0) = (4 / 9 : ℂ) ∧
    mixedRho lam (1, 1) (1, 1) = 0 ∧
    mixedRho lam (0, 1) (1, 0) = ((lam / 9 : ℝ) : ℂ) ∧
    mixedRho lam (1, 0) (0, 1) = ((lam / 9 : ℝ) : ℂ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [mixedRho, NessBell20.density, xState, pairedLabel, pairBlock,
      Matrix.blockDiagonal_apply, Matrix.submatrix_apply, Equiv.swap_apply_def, map_ofNat]

/-- `ρ(λ)` has unit trace and is Hermitian for all real `λ`. -/
theorem mixedRho_trace_and_hermitian (lam : ℝ) :
    (mixedRho lam).trace = 1 ∧ (mixedRho lam).IsHermitian := by
  constructor
  · simp [mixedRho, NessBell20.density, xState, pairedLabel, pairBlock,
      Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.blockDiagonal_apply, Matrix.submatrix_apply, Equiv.swap_apply_def]
    norm_num
  · ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp [mixedRho, NessBell20.density, xState, pairedLabel, pairBlock,
        Matrix.conjTranspose_apply, Matrix.blockDiagonal_apply, Matrix.submatrix_apply,
        Equiv.swap_apply_def, map_ofNat]

/-- `ρ(λ)` is positive semidefinite for `0 ≤ λ ≤ 4` (indeed for `|λ| ≤ 4`). -/
theorem mixedRho_quadForm_nonneg {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam4 : lam ≤ 4)
    (v : Fin 2 × Fin 2 → ℂ) :
    0 ≤ (star v ⬝ᵥ (mixedRho lam *ᵥ v)).re := by
  have h1 :
      (star v ⬝ᵥ (mixedRho lam *ᵥ v)).re =
        (1 / 9) * ((v (0, 0)).re ^ 2 + (v (0, 0)).im ^ 2) +
        (4 / 9) * ((v (0, 1)).re ^ 2 + (v (0, 1)).im ^ 2 +
          (v (1, 0)).re ^ 2 + (v (1, 0)).im ^ 2) +
        (2 * lam / 9) * ((v (0, 1)).re * (v (1, 0)).re + (v (0, 1)).im * (v (1, 0)).im) := by
    have h9 : (starRingEnd ℂ) (9 : ℂ) = 9 := map_ofNat (starRingEnd ℂ) 9
    simp only [mixedRho, NessBell20.density, xState, pairedLabel, pairBlock,
      dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.blockDiagonal_apply, Matrix.submatrix_apply, Equiv.swap_apply_def,
      Pi.star_apply, Complex.star_def, Complex.add_re, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    norm_num [h9]
    ring
  rw [h1]
  have hre : 0 ≤ (4 - lam) / 9 * ((v (0, 1)).re ^ 2 + (v (1, 0)).re ^ 2) +
      lam / 9 * ((v (0, 1)).re + (v (1, 0)).re) ^ 2 := by
    have h4 : 0 ≤ 4 - lam := by linarith
    positivity
  have him : 0 ≤ (4 - lam) / 9 * ((v (0, 1)).im ^ 2 + (v (1, 0)).im ^ 2) +
      lam / 9 * ((v (0, 1)).im + (v (1, 0)).im) ^ 2 := by
    have h4 : 0 ≤ 4 - lam := by linarith
    positivity
  nlinarith [sq_nonneg (v (0, 0)).re, sq_nonneg (v (0, 0)).im]

/-- Exact Bell expectation of `ρ(λ)` expanded in diagonal correlation tensor `(2λ/9, 2λ/9, -7/9)`. -/
theorem mixedRho_bellExp (lam : ℝ) (a a' b b' : Fin 3 → ℝ) :
    bellExp (mixedRho lam) a a' b b' =
      (2 * lam / 9) * (a 0 * (b 0 + b' 0) + a' 0 * (b 0 - b' 0)) +
      (2 * lam / 9) * (a 1 * (b 1 + b' 1) + a' 1 * (b 1 - b' 1)) +
      (-7 / 9 : ℝ) * (a 2 * (b 2 + b' 2) + a' 2 * (b 2 - b' 2)) := by
  have hlin :
      bellExp (mixedRho lam) a a' b b' =
        NessBell20.correlation (1 / 9) (4 / 9) (4 / 9) 0 0 (lam / 9) a b +
        NessBell20.correlation (1 / 9) (4 / 9) (4 / 9) 0 0 (lam / 9) a b' +
        NessBell20.correlation (1 / 9) (4 / 9) (4 / 9) 0 0 (lam / 9) a' b -
        NessBell20.correlation (1 / 9) (4 / 9) (4 / 9) 0 0 (lam / 9) a' b' := by
    unfold bellExp bellOp mixedRho NessBell20.correlation
    have hsub : observable a' ⊗ₖ (observable b - observable b') =
        observable a' ⊗ₖ observable b - observable a' ⊗ₖ observable b' := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp [Matrix.kroneckerMap_apply, mul_sub]
    rw [hsub, Matrix.kronecker_add]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
      Complex.add_re, Complex.sub_re]
    ring
  rw [hlin, NessBell20.correlation_eq, NessBell20.correlation_eq,
    NessBell20.correlation_eq, NessBell20.correlation_eq]
  ring

/-- **Global mixed-state vertical-measurement upper bound (Eq. (17), Fig. 3)**:
For every `0 ≤ λ ≤ 4` and EVERY local vertical measurement scheme `a ⊥ a'`, `b ⊥ b'`,
`|⟨W⟩_{ρ(λ)}| ≤ √2 (max (7/9) (2λ/9) + 2λ/9)`. -/
theorem mixedRho_vertical_upper_bound {lam : ℝ} (hlam0 : 0 ≤ lam)
    {a a' b b' : Fin 3 → ℝ} (ha : IsOrthoPair a a') (hb : IsOrthoPair b b') :
    |bellExp (mixedRho lam) a a' b b'| ≤ mixedOptimal lam := by
  rw [mixedRho_bellExp]
  have hbd := diagonal_vertical_bound (2 * lam / 9) (2 * lam / 9) (-7 / 9) ha hb
  have hmax :
      max (|2 * lam / 9| + |2 * lam / 9|)
          (max (|2 * lam / 9| + |-7 / 9|) (|2 * lam / 9| + |-7 / 9|)) =
        max (7 / 9 : ℝ) (2 * lam / 9) + 2 * lam / 9 := by
    have hnn : 0 ≤ 2 * lam / 9 := by positivity
    rw [abs_of_nonneg hnn, show |(-7 / 9 : ℝ)| = 7 / 9 by norm_num, max_self]
    rcases le_total (2 * lam / 9) (7 / 9) with hle | hge
    · rw [max_eq_right (by linarith), max_eq_left hle]; ring
    · rw [max_eq_left (by linarith), max_eq_right hge]
  unfold mixedOptimal
  rwa [hmax] at hbd

/-- **Exact attainment for `ρ(λ)` across both regimes `0 ≤ λ ≤ 7/2` and `7/2 ≤ λ ≤ 4` (Fig. 3)**:
Every `λ ≥ 0` admits a local vertical measurement pair achieving `|⟨W⟩_{ρ(λ)}| = mixedOptimal λ`. -/
theorem mixedRho_vertical_attained {lam : ℝ} (hlam0 : 0 ≤ lam) :
    ∃ a a' b b' : Fin 3 → ℝ,
      IsOrthoPair a a' ∧ IsOrthoPair b b' ∧
      |bellExp (mixedRho lam) a a' b b'| = mixedOptimal lam := by
  have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rcases le_total lam (7 / 2) with hle | hge
  · -- Regime 0 ≤ λ ≤ 7/2: xz-plane measurements attain √2 (7/9 + 2λ/9)
    let a' : Fin 3 → ℝ := fun i => -axisX i
    have ha : IsOrthoPair axisZ a' := by
      have hv := vertical_axes
      refine ⟨hv.2.1, ?_, ?_⟩
      · unfold IsUnitVec; simpa [a', neg_sq] using hv.1
      · have hdot : (∑ i : Fin 3, axisZ i * axisX i) = 0 := by
          simpa [mul_comm] using hv.2.2.2.2.1
        simpa [a', mul_neg, Finset.sum_neg_distrib] using congrArg Neg.neg hdot
    have hb : IsOrthoPair (bob false) (bob true) := by
      have hv := vertical_axes
      exact ⟨hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.2⟩
    refine ⟨axisZ, a', bob false, bob true, ha, hb, ?_⟩
    rw [mixedRho_bellExp]
    simp only [a', axisZ, axisX, bob, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Bool.false_eq_true, ↓reduceIte]
    have hval :
        (2 * lam / 9) * (0 * (-1 * Real.sqrt 2 / 2 + 1 * Real.sqrt 2 / 2) +
          -1 * (-1 * Real.sqrt 2 / 2 - 1 * Real.sqrt 2 / 2)) +
        (2 * lam / 9) * (0 * (0 + 0) + -0 * (0 - 0)) +
        (-7 / 9 : ℝ) * (1 * (-(Real.sqrt 2 / 2) + -(Real.sqrt 2 / 2)) +
          -0 * (-(Real.sqrt 2 / 2) - -(Real.sqrt 2 / 2))) =
        Real.sqrt 2 * (7 / 9 + 2 * lam / 9) := by ring
    rw [hval, abs_of_nonneg (by positivity)]
    unfold mixedOptimal
    rw [max_eq_left (by linarith)]
  · -- Regime λ ≥ 7/2: xy-plane measurements attain √2 (4λ/9)
    let b : Fin 3 → ℝ := ![Real.sqrt 2 / 2, Real.sqrt 2 / 2, 0]
    let b' : Fin 3 → ℝ := ![Real.sqrt 2 / 2, -(Real.sqrt 2 / 2), 0]
    have ha : IsOrthoPair axisX axisY := by
      refine ⟨?_, ?_, ?_⟩ <;>
        simp [IsUnitVec, axisX, axisY, Fin.sum_univ_three]
    have hb : IsOrthoPair b b' := by
      refine ⟨?_, ?_, ?_⟩ <;>
        simp only [IsUnitVec, b, b', Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val] <;>
        nlinarith [hsq]
    refine ⟨axisX, axisY, b, b', ha, hb, ?_⟩
    rw [mixedRho_bellExp]
    simp only [axisX, axisY, b, b', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hval :
        (2 * lam / 9) * (1 * (Real.sqrt 2 / 2 + Real.sqrt 2 / 2) +
          0 * (Real.sqrt 2 / 2 - Real.sqrt 2 / 2)) +
        (2 * lam / 9) * (0 * (Real.sqrt 2 / 2 + -(Real.sqrt 2 / 2)) +
          1 * (Real.sqrt 2 / 2 - -(Real.sqrt 2 / 2))) +
        (-7 / 9 : ℝ) * (0 * (0 + 0) + 0 * (0 - 0)) =
        Real.sqrt 2 * (2 * lam / 9 + 2 * lam / 9) := by ring
    rw [hval, abs_of_nonneg (by positivity)]
    unfold mixedOptimal
    rw [max_eq_right (by linarith)]

/-- Exact turning point of Fig. 3: the two linear branches `√2 (7 + 2λ)/9` and `4√2 λ/9`
cross uniquely at `λ = 7/2 = 3.5`. -/
theorem mixedRho_turning_point (lam : ℝ) :
    (7 / 9 : ℝ) + 2 * lam / 9 = 2 * lam / 9 + 2 * lam / 9 ↔ lam = 7 / 2 := by
  constructor <;> intro h <;> linarith

/-- Exact mixed-state vertical violation threshold (Eq. (17), Fig. 3):
for `0 ≤ λ ≤ 4`, `ρ(λ)` violates the CHSH inequality under some local vertical measurement
iff its concurrence `C(λ) = 2λ/9` satisfies `2λ/9 > √2 - 7/9` (which implies `C(λ) > 0.6`). -/
theorem mixedRho_violation_iff {lam : ℝ} (hlam0 : 0 ≤ lam) :
    (∃ a a' b b' : Fin 3 → ℝ,
      IsOrthoPair a a' ∧ IsOrthoPair b b' ∧ 2 < |bellExp (mixedRho lam) a a' b b'|) ↔
    Real.sqrt 2 - 7 / 9 < 2 * lam / 9 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2eq : Real.sqrt 2 * Real.sqrt 2 = 2 := by nlinarith [hs]
  have hopt_iff : 2 < mixedOptimal lam ↔ Real.sqrt 2 - 7 / 9 < 2 * lam / 9 := by
    unfold mixedOptimal
    have h2lt : (2 : ℝ) < Real.sqrt 2 * (max (7 / 9 : ℝ) (2 * lam / 9) + 2 * lam / 9) ↔
        Real.sqrt 2 * Real.sqrt 2 < Real.sqrt 2 * (max (7 / 9 : ℝ) (2 * lam / 9) + 2 * lam / 9) := by
      rw [h2eq]
    rw [h2lt, mul_lt_mul_iff_right₀ hp]
    rcases le_total (2 * lam / 9) (7 / 9) with hle | hge
    · rw [max_eq_left hle]
      constructor <;> intro h <;> linarith
    · rw [max_eq_right hge]
      have hsq2 : Real.sqrt 2 < 14 / 9 := by
        have h1 : (2 : ℝ) < (14 / 9 : ℝ) ^ 2 := by norm_num
        nlinarith [hs, hp]
      constructor <;> intro h <;> linarith
  rw [← hopt_iff]
  constructor
  · rintro ⟨a, a', b, b', ha, hb, hgt⟩
    exact lt_of_lt_of_le hgt (mixedRho_vertical_upper_bound hlam0 ha hb)
  · intro hgt
    obtain ⟨a, a', b, b', ha, hb, heq⟩ := mixedRho_vertical_attained hlam0
    exact ⟨a, a', b, b', ha, hb, by rwa [heq]⟩

/-- Any vertical-measurement CHSH violation of `ρ(λ)` requires concurrence `2λ/9 > 0.6` (p. 4). -/
theorem mixedRho_violation_concurrence_gt_06 {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hviol : ∃ a a' b b' : Fin 3 → ℝ,
      IsOrthoPair a a' ∧ IsOrthoPair b b' ∧ 2 < |bellExp (mixedRho lam) a a' b b'|) :
    (6 / 10 : ℝ) < 2 * lam / 9 := by
  have hgt := (mixedRho_violation_iff hlam0).mp hviol
  have hsq2 : (14 / 10 : ℝ) < Real.sqrt 2 := by
    have h1 : (14 / 10 : ℝ) ^ 2 < 2 := by norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- For all `0 ≤ λ ≤ 4`, `ρ(λ)` never reaches the Tsirelson bound `2√2` under local vertical
measurements: `|⟨W⟩_{ρ(λ)}| ≤ 16√2 / 9 < 2√2` (p. 4, Fig. 3). -/
theorem mixedRho_strictly_below_tsirelson {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam4 : lam ≤ 4)
    {a a' b b' : Fin 3 → ℝ} (ha : IsOrthoPair a a') (hb : IsOrthoPair b b') :
    |bellExp (mixedRho lam) a a' b b'| < 2 * Real.sqrt 2 := by
  have hle := mixedRho_vertical_upper_bound hlam0 ha hb
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hmax_le : max (7 / 9 : ℝ) (2 * lam / 9) + 2 * lam / 9 ≤ 16 / 9 := by
    rcases le_total (2 * lam / 9) (7 / 9) with h1 | h2
    · rw [max_eq_left h1]; linarith
    · rw [max_eq_right h2]; linarith
  have h16 : mixedOptimal lam ≤ Real.sqrt 2 * (16 / 9) := by
    unfold mixedOptimal
    exact mul_le_mul_of_nonneg_left hmax_le hp.le
  nlinarith

end QatlibQuantumEntanglement.Papers.VerticalBell07
