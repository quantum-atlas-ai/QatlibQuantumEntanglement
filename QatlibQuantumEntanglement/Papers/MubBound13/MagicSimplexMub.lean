module

public import QatlibQuantumEntanglement.Papers.MubBound13.MubOverlap
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mutually unbiased bases and PPT-bound entanglement in the magic simplex

Formalizes the mathematical results of Beatrix C. Hiesmayr and Wolfgang Löffler,
*Mutually Unbiased Bases and Bound Entanglement* (`arXiv:1309.2271v1`,
Phys. Scr. T160 (2014) 014017):
- The general MUB separability criterion `I_m(ρ) ≤ 1 + (m - 1) / d` (Eq. (9)) for
  arbitrary finite dimension `d ≥ 1` and arbitrary `m`-MUB families;
- Weyl operators `W_{k,l}`, generalized Bell states `P_{k,l}` (Eqs. (4)–(6)), and the
  Eq. (10) magic-simplex family `ρ[d]` in both `(q₁, q₂, q₃, q)` and spectral-weight
  `(A, B, C, D, E)` coordinates;
- Exact positivity and exact PPT (partial-transpose positivity) characterizations for
  every dimension `d ≥ 3` via the block-diagonal swap decomposition of `ρ[d]^{T_A}`;
- Exact closed-form evaluation of `I_m(ρ[d])` for any `m`-MUB family containing the
  computational basis, yielding the exact universal minimum
  `min_{ρ[d] ≥ 0, PPT} (2 - I_{d+1}(ρ[d])) = -1 / (d + 2√d)` for all `d ≥ 3`
  (matching Eq. (11) for `d = 3, 4, 5, 7, 8, 9`), no bound entanglement for `d = 2`,
  and exact non-detection for every `m ≤ d - 1` (including `d = 6, m = 3`);
- **Confirmed counterexample (`e001`)** refuting the §4 claim that PPT-bound entanglement
  in Eq. (10) can only be detected by a complete set `m = d + 1` of MUBs: in `d = 3`
  with only `m = 3 < 4` explicit qutrit MUBs, the exact rational Eq. (10) state
  `(q₁, q₂, q₃) = (85/129, -8/129, 35/43)` is PSD, unit-trace, PPT, yet violates the
  `m = 3` separability bound with `I_3 = 218/129 > 5/3 = 215/129`, and the same `m = d`
  detection occurs in every dimension `d ≥ 3`.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MubBound13

open Matrix
open scoped ComplexOrder

/-! ### Section 1: Mutually unbiased bases and the Eq. (9) separability bound -/

/-- An orthonormal basis of `α → ℂ` indexed by `α`. -/
def IsOrthonormalBasis {α : Type*} [Fintype α] [DecidableEq α] (B : α → α → ℂ) : Prop :=
  ∀ i j : α, ∑ k : α, star (B i k) * B j k = if i = j then 1 else 0

/-- A family of `m` mutually unbiased orthonormal bases on `α → ℂ` (Eq. (1)). -/
def IsMubFamily {α : Type*} [Fintype α] [DecidableEq α] (m : ℕ)
    (B : Fin m → α → α → ℂ) : Prop :=
  (∀ s : Fin m, IsOrthonormalBasis (B s)) ∧
  (∀ s t : Fin m, s ≠ t → ∀ i j : α,
    Complex.normSq (∑ k : α, star (B s i k) * B t j k) = (Fintype.card α : ℝ)⁻¹)

/-- Mutual predictability correlation `C_{A, B}(ρ) = ∑_i ⟨a_i ⊗ b_i | ρ | a_i ⊗ b_i⟩` (§3). -/
def mubCorrelation {α : Type*} [Fintype α] (A B : α → α → ℂ)
    (ρ : Matrix (α × α) (α × α) ℂ) : ℝ :=
  ∑ i : α,
    (star (fun p : α × α => A i p.1 * B i p.2) ⬝ᵥ
      (ρ *ᵥ fun p : α × α => A i p.1 * B i p.2)).re

/-- The `m`-MUB correlation sum `I_m(ρ) = ∑_{s=1}^m C_{A_s, B_s}(ρ)` (Eq. (9)). -/
def mubIndex {α : Type*} [Fintype α] {m : ℕ} (A B : Fin m → α → α → ℂ)
    (ρ : Matrix (α × α) (α × α) ℂ) : ℝ :=
  ∑ s : Fin m, mubCorrelation (A s) (B s) ρ

/-- Pure product projector `|u ⊗ v⟩⟨u ⊗ v|`. -/
def prodState {α : Type*} (u v : α → ℂ) : Matrix (α × α) (α × α) ℂ :=
  fun p q => (u p.1 * v p.2) * star (u q.1 * v q.2)

/-- A bipartite matrix `ρ` is separable if it is a finite convex combination of
normalized pure product states `|u_r ⊗ v_r⟩⟨u_r ⊗ v_r|` (Eqs. (2)–(3)). -/
def IsSeparable {α : Type*} [Fintype α] (ρ : Matrix (α × α) (α × α) ℂ) : Prop :=
  ∃ (K : ℕ) (p : Fin K → ℝ) (u v : Fin K → α → ℂ),
    (∀ r, 0 ≤ p r) ∧
    (∑ r, p r = 1) ∧
    (∀ r, ∑ k : α, Complex.normSq (u r k) = 1) ∧
    (∀ r, ∑ k : α, Complex.normSq (v r k) = 1) ∧
    ρ = ∑ r : Fin K, (p r : ℂ) • prodState (u r) (v r)

/-- Partial transpose on the first subsystem `A`: `(ρ^{T_A})_{(i,j),(i',j')} = ρ_{(i',j),(i,j')}`. -/
def partialTransposeA {α β : Type*} (ρ : Matrix (α × β) (α × β) ℂ) :
    Matrix (α × β) (α × β) ℂ :=
  fun p q => ρ (q.1, p.2) (p.1, q.2)

/-- Outcome probability `|⟨b_i | u⟩|²` of vector `u` in basis `B`. -/
def basisProb {α : Type*} [Fintype α] (B : α → α → ℂ) (u : α → ℂ) (i : α) : ℝ :=
  Complex.normSq (∑ k : α, star (B i k) * u k)

private theorem isOrthonormalBasis_dual {α : Type*} [Fintype α] [DecidableEq α]
    {B : α → α → ℂ} (hB : IsOrthonormalBasis B) (p q : α) :
    ∑ i : α, B i p * star (B i q) = if p = q then 1 else 0 := by
  let U : Matrix α α ℂ := Matrix.of fun i k => B i k
  have hUUh : U * Uᴴ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.of_apply, U]
    have h1 := congrArg star (hB i j)
    simp only [star_sum, star_mul, star_star] at h1
    calc
      ∑ k : α, B i k * star (B j k) = ∑ k : α, star (B j k) * B i k :=
        Finset.sum_congr rfl fun k _ => mul_comm _ _
      _ = star (if i = j then (1 : ℂ) else 0) := by
        simpa only [mul_comm] using h1
      _ = if i = j then 1 else 0 := by split_ifs <;> simp
  have hUhU : Uᴴ * U = 1 := mul_eq_one_comm.mp hUUh
  have hqp := congrArg (fun M : Matrix α α ℂ => M q p) hUhU
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.of_apply, U] at hqp
  simpa only [mul_comm, eq_comm] using hqp

private theorem sum_basisProb_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {B : α → α → ℂ} (hB : IsOrthonormalBasis B)
    {u : α → ℂ} (hu : ∑ k : α, Complex.normSq (u k) = 1) :
    ∑ i : α, basisProb B u i = 1 := by
  apply Complex.ofReal_injective
  push_cast
  have h1 : ∀ i : α, (basisProb B u i : ℂ) =
      ∑ k : α, ∑ l : α, (star (u k) * u l) * (B i k * star (B i l)) := by
    intro i
    simp only [basisProb, Complex.normSq_eq_conj_mul_self, starRingEnd_apply, star_sum, star_mul,
      star_star, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  calc
    ∑ k : α, ∑ i : α, ∑ l : α, (star (u k) * u l) * (B i k * star (B i l))
      = ∑ k : α, ∑ l : α, (star (u k) * u l) * (∑ i : α, B i k * star (B i l)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← Finset.mul_sum]
    _ = ∑ k : α, star (u k) * u k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp_rw [isOrthonormalBasis_dual hB]
          simp
    _ = ∑ k : α, (Complex.normSq (u k) : ℂ) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
    _ = 1 := by exact_mod_cast hu

/-- Bessel-type fourth-moment bound for any `m`-MUB family on a finite-dimensional Hilbert space:
`∑_{s, i} |⟨a_{s,i} | u⟩|⁴ ≤ 1 + (m - 1) / d` for every unit vector `u`. -/
theorem mub_fourth_moment_le {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {m : ℕ} {A : Fin m → α → α → ℂ} (hA : IsMubFamily m A)
    {u : α → ℂ} (hu : ∑ k : α, Complex.normSq (u k) = 1) :
    ∑ s : Fin m, ∑ i : α, (basisProb (A s) u i) ^ 2 ≤
      1 + ((m : ℝ) - 1) / (Fintype.card α : ℝ) := by
  set d : ℝ := (Fintype.card α : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  let X : α → α → ℂ := fun p q => u p * star (u q) - if p = q then (d : ℂ)⁻¹ else 0
  let c : Fin m → α → ℝ := fun s i => basisProb (A s) u i - d⁻¹
  let P : Fin m → α → α → ℂ := fun s p q =>
    ∑ i : α, (c s i : ℂ) * (A s i p * star (A s i q))
  let R : α → α → ℂ := fun p q => X p q - ∑ s : Fin m, P s p q
  have hc_sum : ∀ s : Fin m, ∑ i : α, c s i = 0 := by
    intro s
    simp only [c, Finset.sum_sub_distrib, sum_basisProb_eq_one (hA.1 s) hu, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    have : d ≠ 0 := hd_pos.ne'
    field_simp
    ring
  have hXX : ∑ p : α, ∑ q : α, star (X p q) * X p q = ((1 - d⁻¹ : ℝ) : ℂ) := by
    have hsplit : ∀ p q : α, star (X p q) * X p q =
        (Complex.normSq (u p) : ℂ) * (Complex.normSq (u q) : ℂ)
        - (if p = q then (d : ℂ)⁻¹ * (Complex.normSq (u p) : ℂ) else 0)
        - (if p = q then (d : ℂ)⁻¹ * (Complex.normSq (u p) : ℂ) else 0)
        + (if p = q then (d : ℂ)⁻¹ * (d : ℂ)⁻¹ else 0) := by
      intro p q
      have hsd : star ((d : ℂ)⁻¹) = (d : ℂ)⁻¹ := by
        rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
      by_cases hpq : p = q
      · subst hpq
        simp only [X, ite_true, star_sub, star_mul, star_star, hsd,
          Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
        ring
      · simp only [X, hpq, ite_false, sub_zero, add_zero, star_mul, star_star,
          Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
        ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ p : α, ∑ q : α, (Complex.normSq (u p) : ℂ) * (Complex.normSq (u q) : ℂ) = 1 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have hu' : ∑ k : α, (Complex.normSq (u k) : ℂ) = 1 := by exact_mod_cast hu
      rw [hu', mul_one]
    have h2 : ∑ p : α, ∑ q : α, (if p = q then (d : ℂ)⁻¹ * (Complex.normSq (u p) : ℂ) else 0) =
        (d : ℂ)⁻¹ := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum]
      have hu' : ∑ k : α, (Complex.normSq (u k) : ℂ) = 1 := by exact_mod_cast hu
      rw [hu', mul_one]
    have h3 : ∑ p : α, ∑ q : α, (if p = q then (d : ℂ)⁻¹ * (d : ℂ)⁻¹ else 0) = (d : ℂ)⁻¹ := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      change (d : ℂ) * ((d : ℂ)⁻¹ * (d : ℂ)⁻¹) = (d : ℂ)⁻¹
      field_simp [hd_ne]
    rw [h1, h2, h3]
    push_cast
    ring
  have hPX : ∀ s : Fin m, ∑ p : α, ∑ q : α, star (P s p q) * X p q =
      ((∑ i : α, (c s i) ^ 2 : ℝ) : ℂ) := by
    intro s
    have hinner : ∀ i : α, ∑ p : α, ∑ q : α,
        (star (A s i p) * A s i q) * X p q = (c s i : ℂ) := by
      intro i
      have hterm : ∀ p q : α, (star (A s i p) * A s i q) * X p q =
          (star (A s i p) * u p) * (A s i q * star (u q))
          - if p = q then (d : ℂ)⁻¹ * (star (A s i p) * A s i p) else 0 := by
        intro p q
        simp only [X]
        by_cases hpq : p = q
        · subst hpq; simp only [ite_true]; ring
        · simp only [hpq, ite_false, sub_zero]; ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      have hpart1 : ∑ p : α, ∑ q : α, (star (A s i p) * u p) * (A s i q * star (u q)) =
          (basisProb (A s) u i : ℂ) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, basisProb, Complex.normSq_eq_conj_mul_self,
          starRingEnd_apply, star_sum, star_mul, star_star]
        rw [mul_comm]
        congr 1
        refine Finset.sum_congr rfl fun q _ => mul_comm _ _
      have hpart2 : ∑ p : α, ∑ q : α,
          (if p = q then (d : ℂ)⁻¹ * (star (A s i p) * A s i p) else 0) = (d : ℂ)⁻¹ := by
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum]
        have := hA.1 s i i
        simp only [ite_true] at this
        rw [this, mul_one]
      rw [hpart1, hpart2]
      simp [c]
    have hcs : ∀ i : α, star (c s i : ℂ) = (c s i : ℂ) := fun i => by
      rw [Complex.star_def, Complex.conj_ofReal]
    calc
      ∑ p : α, ∑ q : α, star (P s p q) * X p q
        = ∑ p : α, ∑ q : α, ∑ i : α, (c s i : ℂ) * ((star (A s i p) * A s i q) * X p q) := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            simp only [P, star_sum, star_mul, star_star, hcs, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : α, (c s i : ℂ) * (∑ p : α, ∑ q : α, (star (A s i p) * A s i q) * X p q) := by
            rw [Finset.sum_comm]
            calc
              ∑ q : α, ∑ p : α, ∑ i : α, (c s i : ℂ) * ((star (A s i p) * A s i q) * X p q)
                = ∑ q : α, ∑ i : α, ∑ p : α, (c s i : ℂ) * ((star (A s i p) * A s i q) * X p q) := by
                    refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
              _ = ∑ i : α, ∑ q : α, ∑ p : α, (c s i : ℂ) * ((star (A s i p) * A s i q) * X p q) :=
                    Finset.sum_comm
              _ = ∑ i : α, (c s i : ℂ) * (∑ p : α, ∑ q : α, (star (A s i p) * A s i q) * X p q) := by
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [Finset.sum_comm]
                    simp_rw [Finset.mul_sum]
      _ = ∑ i : α, (c s i : ℂ) * (c s i : ℂ) := by simp_rw [hinner]
      _ = ((∑ i : α, (c s i) ^ 2 : ℝ) : ℂ) := by
            push_cast
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
  have hXP : ∀ s : Fin m, ∑ p : α, ∑ q : α, star (X p q) * P s p q =
      ((∑ i : α, (c s i) ^ 2 : ℝ) : ℂ) := by
    intro s
    have h := congrArg star (hPX s)
    have hre : star (((∑ i : α, (c s i) ^ 2 : ℝ) : ℂ)) = ((∑ i : α, (c s i) ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    simp only [star_sum, star_mul, star_star, hre] at h
    exact h
  have hPP : ∀ s t : Fin m, ∑ p : α, ∑ q : α, star (P s p q) * P t p q =
      if s = t then ((∑ i : α, (c s i) ^ 2 : ℝ) : ℂ) else 0 := by
    intro s t
    have hinner : ∀ i j : α, ∑ p : α, ∑ q : α,
        (star (A s i p) * A s i q) * (A t j p * star (A t j q)) =
        (Complex.normSq (∑ p : α, star (A s i p) * A t j p) : ℂ) := by
      intro i j
      have hterm : ∀ p q : α, (star (A s i p) * A s i q) * (A t j p * star (A t j q)) =
          (star (A s i p) * A t j p) * (A s i q * star (A t j q)) := fun p q => by ring
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, Complex.normSq_eq_conj_mul_self,
        starRingEnd_apply, star_sum, star_mul, star_star]
      rw [mul_comm]
      congr 1
      refine Finset.sum_congr rfl fun q _ => mul_comm _ _
    have hcs : ∀ i : α, star (c s i : ℂ) = (c s i : ℂ) := fun i => by
      rw [Complex.star_def, Complex.conj_ofReal]
    have hexpand : ∑ p : α, ∑ q : α, star (P s p q) * P t p q =
        ∑ i : α, ∑ j : α, (c s i : ℂ) * (c t j : ℂ) *
          (Complex.normSq (∑ p : α, star (A s i p) * A t j p) : ℂ) := by
      calc
        ∑ p : α, ∑ q : α, star (P s p q) * P t p q
          = ∑ p : α, ∑ q : α, ∑ i : α, ∑ j : α,
              (c s i : ℂ) * (c t j : ℂ) *
                ((star (A s i p) * A s i q) * (A t j p * star (A t j q))) := by
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
              simp only [P, star_sum, star_mul, star_star, hcs, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : α, ∑ j : α, (c s i : ℂ) * (c t j : ℂ) *
              (∑ p : α, ∑ q : α, (star (A s i p) * A s i q) * (A t j p * star (A t j q))) := by
              have hswap : ∀ f : α → α → α → α → ℂ,
                  (∑ p : α, ∑ q : α, ∑ i : α, ∑ j : α, f p q i j) =
                  ∑ i : α, ∑ j : α, ∑ p : α, ∑ q : α, f p q i j := by
                intro f
                calc
                  ∑ p, ∑ q, ∑ i, ∑ j, f p q i j
                    = ∑ p, ∑ i, ∑ q, ∑ j, f p q i j := Finset.sum_congr rfl fun p _ => Finset.sum_comm
                  _ = ∑ i, ∑ p, ∑ q, ∑ j, f p q i j := Finset.sum_comm
                  _ = ∑ i, ∑ p, ∑ j, ∑ q, f p q i j :=
                      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => Finset.sum_comm
                  _ = ∑ i, ∑ j, ∑ p, ∑ q, f p q i j :=
                      Finset.sum_congr rfl fun i _ => Finset.sum_comm
              rw [hswap]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              simp_rw [Finset.mul_sum]
        _ = _ := by simp_rw [hinner]
    rw [hexpand]
    by_cases hst : s = t
    · subst hst
      simp only [ite_true]
      have hon : ∀ i j : α, (Complex.normSq (∑ p : α, star (A s i p) * A s j p) : ℂ) =
          if i = j then 1 else 0 := by
        intro i j
        rw [hA.1 s i j]
        split_ifs <;> simp
      simp_rw [hon]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [pow_two]
    · simp only [hst, ite_false]
      have hmub : ∀ i j : α, (Complex.normSq (∑ p : α, star (A s i p) * A t j p) : ℂ) =
          (d : ℂ)⁻¹ := by
        intro i j
        rw [hA.2 s t hst i j]
        simp [d]
      simp_rw [hmub]
      have hfac : ∑ i : α, ∑ j : α, (c s i : ℂ) * (c t j : ℂ) * (d : ℂ)⁻¹ =
          ((∑ i : α, (c s i : ℂ)) * (∑ j : α, (c t j : ℂ))) * (d : ℂ)⁻¹ := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hfac]
      have hs0 : ∑ i : α, (c s i : ℂ) = 0 := by exact_mod_cast hc_sum s
      rw [hs0, zero_mul, zero_mul]
  have hRR_nonneg : 0 ≤ ∑ p : α, ∑ q : α, Complex.normSq (R p q) :=
    Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => Complex.normSq_nonneg _
  have hRR_eq : ((∑ p : α, ∑ q : α, Complex.normSq (R p q) : ℝ) : ℂ) =
      (((1 - d⁻¹) - ∑ s : Fin m, ∑ i : α, (c s i) ^ 2 : ℝ) : ℂ) := by
    have hnorm : ((∑ p : α, ∑ q : α, Complex.normSq (R p q) : ℝ) : ℂ) =
        ∑ p : α, ∑ q : α, star (R p q) * R p q := by
      push_cast
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
    rw [hnorm]
    have hexp : ∀ p q : α, star (R p q) * R p q =
        star (X p q) * X p q
        - ∑ s : Fin m, star (P s p q) * X p q
        - ∑ s : Fin m, star (X p q) * P s p q
        + ∑ s : Fin m, ∑ t : Fin m, star (P s p q) * P t p q := by
      intro p q
      simp only [R, star_sub, star_sum]
      calc
        (star (X p q) - ∑ s : Fin m, star (P s p q)) * (X p q - ∑ t : Fin m, P t p q)
          = star (X p q) * X p q - (∑ s : Fin m, star (P s p q)) * X p q
            - star (X p q) * (∑ t : Fin m, P t p q)
            + (∑ s : Fin m, star (P s p q)) * (∑ t : Fin m, P t p q) := by ring
        _ = _ := by
            rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun s _ => Finset.mul_sum _ _ _
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hsum1 : (∑ p : α, ∑ q : α, ∑ s : Fin m, star (P s p q) * X p q) =
        ∑ s : Fin m, ((∑ i : α, (c s i) ^ 2 : ℝ) : ℂ) := by
      calc
        ∑ p, ∑ q, ∑ s, star (P s p q) * X p q
          = ∑ p, ∑ s, ∑ q, star (P s p q) * X p q := Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ s, ∑ p, ∑ q, star (P s p q) * X p q := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun s _ => hPX s
    have hsum2 : (∑ p : α, ∑ q : α, ∑ s : Fin m, star (X p q) * P s p q) =
        ∑ s : Fin m, ((∑ i : α, (c s i) ^ 2 : ℝ) : ℂ) := by
      calc
        ∑ p, ∑ q, ∑ s, star (X p q) * P s p q
          = ∑ p, ∑ s, ∑ q, star (X p q) * P s p q := Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ s, ∑ p, ∑ q, star (X p q) * P s p q := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun s _ => hXP s
    have hsum3 : (∑ p : α, ∑ q : α, ∑ s : Fin m, ∑ t : Fin m, star (P s p q) * P t p q) =
        ∑ s : Fin m, ((∑ i : α, (c s i) ^ 2 : ℝ) : ℂ) := by
      calc
        ∑ p, ∑ q, ∑ s, ∑ t, star (P s p q) * P t p q
          = ∑ p, ∑ s, ∑ q, ∑ t, star (P s p q) * P t p q :=
              Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ s, ∑ p, ∑ q, ∑ t, star (P s p q) * P t p q := Finset.sum_comm
        _ = ∑ s, ∑ p, ∑ t, ∑ q, star (P s p q) * P t p q :=
              Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ s, ∑ t, ∑ p, ∑ q, star (P s p q) * P t p q :=
              Finset.sum_congr rfl fun s _ => Finset.sum_comm
        _ = ∑ s, ∑ t, if s = t then ((∑ i : α, (c s i) ^ 2 : ℝ) : ℂ) else 0 :=
              Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => hPP s t
        _ = ∑ s, ((∑ i : α, (c s i) ^ 2 : ℝ) : ℂ) := by simp
    rw [hXX, hsum1, hsum2, hsum3]
    push_cast
    ring
  have hBessel : ∑ s : Fin m, ∑ i : α, (c s i) ^ 2 ≤ 1 - d⁻¹ := by
    have := Complex.ofReal_injective hRR_eq
    linarith
  have hshift : ∀ s : Fin m, ∑ i : α, (c s i) ^ 2 =
      (∑ i : α, (basisProb (A s) u i) ^ 2) - d⁻¹ := by
    intro s
    have hsq : ∀ i : α, (c s i) ^ 2 =
        (basisProb (A s) u i) ^ 2 - 2 * d⁻¹ * basisProb (A s) u i + d⁻¹ ^ 2 := fun i => by
      simp only [c]; ring
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_basisProb_eq_one (hA.1 s) hu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : d ≠ 0 := hd_pos.ne'
    change (∑ i : α, (basisProb (A s) u i) ^ 2) - 2 * d⁻¹ * 1 + d * d⁻¹ ^ 2 = _
    field_simp
    ring
  simp_rw [hshift, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hBessel
  have : d ≠ 0 := hd_pos.ne'
  have hrew : (1 : ℝ) + ((m : ℝ) - 1) / d = 1 - d⁻¹ + (m : ℝ) * d⁻¹ := by
    field_simp
    ring
  linarith

private theorem mubCorrelation_prodState {α : Type*} [Fintype α]
    (A B : α → α → ℂ) (u v : α → ℂ) :
    mubCorrelation A B (prodState u v) = ∑ i : α, basisProb A u i * basisProb B v i := by
  unfold mubCorrelation
  refine Finset.sum_congr rfl fun i _ => ?_
  have hval : star (fun p : α × α => A i p.1 * B i p.2) ⬝ᵥ
      (prodState u v *ᵥ fun p : α × α => A i p.1 * B i p.2) =
      ((basisProb A u i * basisProb B v i : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, prodState, Fintype.sum_prod_type]
    have hlhs : ∑ p1 : α, ∑ p2 : α, star (A i p1 * B i p2) *
        ∑ q1 : α, ∑ q2 : α, (u p1 * v p2 * star (u q1 * v q2)) * (A i q1 * B i q2) =
        ((∑ p1 : α, star (A i p1) * u p1) * (∑ q1 : α, star (u q1) * A i q1)) *
        ((∑ p2 : α, star (B i p2) * v p2) * (∑ q2 : α, star (v q2) * B i q2)) := by
      calc
        ∑ p1 : α, ∑ p2 : α, star (A i p1 * B i p2) *
            ∑ q1 : α, ∑ q2 : α, (u p1 * v p2 * star (u q1 * v q2)) * (A i q1 * B i q2)
          = ∑ p1 : α, ∑ p2 : α, ∑ q1 : α, ∑ q2 : α,
              ((star (A i p1) * u p1) * (star (u q1) * A i q1)) *
              ((star (B i p2) * v p2) * (star (v q2) * B i q2)) := by
              refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q1 _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q2 _ => ?_
              simp only [star_mul]; ring
        _ = ∑ p1 : α, ∑ q1 : α, ∑ p2 : α, ∑ q2 : α,
              ((star (A i p1) * u p1) * (star (u q1) * A i q1)) *
              ((star (B i p2) * v p2) * (star (v q2) * B i q2)) :=
              Finset.sum_congr rfl fun p1 _ => Finset.sum_comm
        _ = ((∑ p1 : α, star (A i p1) * u p1) * (∑ q1 : α, star (u q1) * A i q1)) *
            ((∑ p2 : α, star (B i p2) * v p2) * (∑ q2 : α, star (v q2) * B i q2)) := by
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
              congr 1
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hlhs]
    simp only [basisProb, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, starRingEnd_apply,
      star_sum, star_mul, star_star]
    congr 1 <;> rw [mul_comm]
  rw [hval, Complex.ofReal_re]

private theorem mubCorrelation_sum_smul {α ι : Type*} [Fintype α] [Fintype ι]
    (A B : α → α → ℂ) (p : ι → ℝ) (ρ : ι → Matrix (α × α) (α × α) ℂ) :
    mubCorrelation A B (∑ r : ι, (p r : ℂ) • ρ r) =
      ∑ r : ι, p r * mubCorrelation A B (ρ r) := by
  unfold mubCorrelation
  calc
    ∑ i : α, (star (fun q : α × α => A i q.1 * B i q.2) ⬝ᵥ
        ((∑ r : ι, (p r : ℂ) • ρ r) *ᵥ fun q : α × α => A i q.1 * B i q.2)).re
      = ∑ i : α, ∑ r : ι, p r * (star (fun q : α × α => A i q.1 * B i q.2) ⬝ᵥ
          (ρ r *ᵥ fun q : α × α => A i q.1 * B i q.2)).re := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
            smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
    _ = ∑ r : ι, p r * ∑ i : α, (star (fun q : α × α => A i q.1 * B i q.2) ⬝ᵥ
          (ρ r *ᵥ fun q : α × α => A i q.1 * B i q.2)).re := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm

/-- **Eq. (9) (MUB separability criterion)**: for any finite dimension `d ≥ 1`, any two
`m`-MUB families `A, B`, and any separable bipartite state `ρ`,
`I_m(ρ) ≤ 1 + (m - 1) / d` (with `I_{d+1}(ρ) ≤ 2` for `m = d + 1`). -/
theorem mubIndex_le_of_separable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {m : ℕ} {A B : Fin m → α → α → ℂ} (hA : IsMubFamily m A) (hB : IsMubFamily m B)
    {ρ : Matrix (α × α) (α × α) ℂ} (hsep : IsSeparable ρ) :
    mubIndex A B ρ ≤ 1 + ((m : ℝ) - 1) / (Fintype.card α : ℝ) := by
  rcases hsep with ⟨K, p, u, v, hp_nonneg, hp_sum, hu, hv, rfl⟩
  have hprod : ∀ r : Fin K,
      mubIndex A B (prodState (u r) (v r)) ≤ 1 + ((m : ℝ) - 1) / (Fintype.card α : ℝ) := by
    intro r
    have h1 := mub_fourth_moment_le hA (hu r)
    have h2 := mub_fourth_moment_le hB (hv r)
    have hle : mubIndex A B (prodState (u r) (v r)) ≤
        (∑ s : Fin m, ∑ i : α, (basisProb (A s) (u r) i) ^ 2 +
         ∑ s : Fin m, ∑ i : α, (basisProb (B s) (v r) i) ^ 2) / 2 := by
      unfold mubIndex
      simp_rw [mubCorrelation_prodState]
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith [sq_nonneg (basisProb (A s) (u r) i - basisProb (B s) (v r) i)]
    linarith
  have hlin : mubIndex A B (∑ r : Fin K, (p r : ℂ) • prodState (u r) (v r)) =
      ∑ r : Fin K, p r * mubIndex A B (prodState (u r) (v r)) := by
    unfold mubIndex
    simp_rw [mubCorrelation_sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
  rw [hlin]
  calc
    ∑ r : Fin K, p r * mubIndex A B (prodState (u r) (v r))
      ≤ ∑ r : Fin K, p r * (1 + ((m : ℝ) - 1) / (Fintype.card α : ℝ)) :=
          Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hprod r) (hp_nonneg r)
    _ = (∑ r : Fin K, p r) * (1 + ((m : ℝ) - 1) / (Fintype.card α : ℝ)) :=
          (Finset.sum_mul _ _ _).symm
    _ = 1 + ((m : ℝ) - 1) / (Fintype.card α : ℝ) := by rw [hp_sum, one_mul]

/-! ### Section 2: Weyl operators, Bell projectors, and the Eq. (10) magic simplex -/

private theorem star_stdAddChar {d : ℕ} [NeZero d] (a : ZMod d) :
    star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  have hz : ZMod.stdAddChar a ≠ 0 := by simp [ZMod.stdAddChar_apply]
  apply mul_right_cancel₀ hz
  calc
    star (ZMod.stdAddChar a) * ZMod.stdAddChar a = 1 := by
      change (starRingEnd ℂ) (ZMod.stdAddChar a) * ZMod.stdAddChar a = 1
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, ZMod.stdAddChar_apply,
        Circle.norm_coe]
      norm_num
    _ = ZMod.stdAddChar (-a) * ZMod.stdAddChar a := by
      rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]

/-- Weyl operator `W_{k,l}|s⟩ = ω^{k(s-l)} |s-l⟩` (Eq. (6)). -/
noncomputable def weylOp (d : ℕ) [NeZero d] (k l : ZMod d) : Matrix (ZMod d) (ZMod d) ℂ :=
  fun r s => if r = s - l then ZMod.stdAddChar (k * r) else 0

/-- Generalized Bell state `|Ω_{k,l}⟩ = (1/√d) ∑_s ω^{k(s-l)} |s, s-l⟩` (Eqs. (4)–(5)). -/
noncomputable def bellState (d : ℕ) [NeZero d] (k l : ZMod d) : ZMod d × ZMod d → ℂ :=
  fun p => if p.2 = p.1 - l then (1 / (Real.sqrt d : ℂ)) * ZMod.stdAddChar (k * p.2) else 0

/-- Generalized Bell projector `P_{k,l} = |Ω_{k,l}⟩⟨Ω_{k,l}|` (Eq. (5)). -/
noncomputable def bellProj (d : ℕ) [NeZero d] (k l : ZMod d) :
    Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ :=
  fun p q => bellState d k l p * star (bellState d k l q)

private theorem inv_sqrt_mul_star (d : ℕ) [NeZero d] :
    (1 / (Real.sqrt d : ℂ)) * star (1 / (Real.sqrt d : ℂ)) = (d : ℂ)⁻¹ := by
  have hs : ((Real.sqrt (d : ℝ) : ℂ)) ^ 2 = (d : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg d)
  change (1 / (Real.sqrt d : ℂ)) * (starRingEnd ℂ) (1 / (Real.sqrt d : ℂ)) = (d : ℂ)⁻¹
  rw [map_div₀, map_one, Complex.conj_ofReal, div_mul_div_comm, one_mul, ← pow_two, hs, one_div]

/-- Eq. (5): `|Ω_{k,l}⟩` is obtained from `|Ω_{0,0}⟩` by applying `I_d ⊗ W_{k,l}`. -/
theorem bellState_eq_weyl_apply (d : ℕ) [NeZero d] (k l : ZMod d) (p : ZMod d × ZMod d) :
    bellState d k l p =
      ∑ q : ZMod d × ZMod d,
        ((if p.1 = q.1 then (1 : ℂ) else 0) * weylOp d k l p.2 q.2) * bellState d 0 0 q := by
  rw [Fintype.sum_prod_type]
  simp only [bellState, weylOp, sub_zero, zero_mul, AddChar.map_zero_eq_one, mul_one]
  rw [Finset.sum_eq_single p.1]
  · rw [Finset.sum_eq_single p.1]
    · simp only [ite_true, one_mul]
      by_cases h : p.2 = p.1 - l
      · simp [h, mul_comm]
      · simp [h]
    · intro b _ hb
      simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [Ne.symm ha]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The `d²` Bell states are orthonormal: `⟨Ω_{k,l} | Ω_{k',l'}⟩ = δ_{k,k'} δ_{l,l'}`. -/
theorem bellState_inner (d : ℕ) [NeZero d] (k l k' l' : ZMod d) :
    star (bellState d k l) ⬝ᵥ bellState d k' l' =
      if k = k' ∧ l = l' then 1 else 0 := by
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  simp only [dotProduct, Pi.star_apply, bellState, Fintype.sum_prod_type]
  by_cases hll : l = l'
  · subst hll
    have hsum : ∑ a : ZMod d, ∑ b : ZMod d,
        star (if b = a - l then (1 / (Real.sqrt d : ℂ)) * ZMod.stdAddChar (k * b) else 0) *
          (if b = a - l then (1 / (Real.sqrt d : ℂ)) * ZMod.stdAddChar (k' * b) else 0) =
        (d : ℂ)⁻¹ * ∑ a : ZMod d, ZMod.stdAddChar ((a - l) * (k' - k)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single (a - l)]
      · simp only [ite_true, star_mul, star_stdAddChar]
        calc
          ZMod.stdAddChar (-(k * (a - l))) * star (1 / (Real.sqrt d : ℂ)) *
              (1 / (Real.sqrt d : ℂ) * ZMod.stdAddChar (k' * (a - l)))
            = ((1 / (Real.sqrt d : ℂ)) * star (1 / (Real.sqrt d : ℂ))) *
                (ZMod.stdAddChar (-(k * (a - l))) * ZMod.stdAddChar (k' * (a - l))) := by ring
          _ = (d : ℂ)⁻¹ * ZMod.stdAddChar ((a - l) * (k' - k)) := by
                  rw [inv_sqrt_mul_star, ← AddChar.map_add_eq_mul]
                  congr 2; ring
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    have hshift : ∑ a : ZMod d, ZMod.stdAddChar ((a - l) * (k' - k)) =
        ∑ s : ZMod d, ZMod.stdAddChar (s * (k' - k)) :=
      Fintype.sum_equiv (Equiv.subRight l) _ _ fun _ => rfl
    rw [hshift, AddChar.sum_mulShift (k' - k) (ZMod.isPrimitive_stdAddChar d), ZMod.card]
    by_cases hkk : k = k'
    · subst hkk
      simp [inv_mul_cancel₀ hd_ne]
    · have hne : k' - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hkk)
      simp [hkk, hne]
  · have hzero : ∑ a : ZMod d, ∑ b : ZMod d,
        star (if b = a - l then (1 / (Real.sqrt d : ℂ)) * ZMod.stdAddChar (k * b) else 0) *
          (if b = a - l' then (1 / (Real.sqrt d : ℂ)) * ZMod.stdAddChar (k' * b) else 0) = 0 := by
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases h1 : b = a - l
      · have h2 : b ≠ a - l' := by
          intro heq
          apply hll
          have : a - l = a - l' := h1.symm.trans heq
          exact sub_right_inj.mp this
        simp only [ite_eq_left h1, ite_eq_right h2, mul_zero]
      · simp only [ite_eq_right h1, star_zero, zero_mul]
    rw [hzero]
    simp [hll]

/-- Every generalized Bell projector `P_{k,l}` is positive semidefinite. -/
theorem bellProj_posSemidef (d : ℕ) [NeZero d] (k l : ZMod d) :
    (bellProj d k l).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext p q
    simp only [Matrix.conjTranspose_apply, bellProj, star_mul, star_star, mul_comm]
  · intro x
    have hquad : star x ⬝ᵥ (bellProj d k l *ᵥ x) =
        star (star (bellState d k l) ⬝ᵥ x) * (star (bellState d k l) ⬝ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, bellProj, star_sum, star_mul, star_star,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      ring
    rw [hquad, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
    exact Complex.zero_le_real.mpr (Complex.normSq_nonneg _)

/-- Every generalized Bell projector `P_{k,l}` has unit trace. -/
theorem bellProj_trace (d : ℕ) [NeZero d] (k l : ZMod d) :
    Matrix.trace (bellProj d k l) = 1 := by
  have h := bellState_inner d k l k l
  simp only [and_self, ite_true] at h
  simp only [Matrix.trace, Matrix.diag, bellProj, dotProduct, Pi.star_apply] at h ⊢
  simpa only [mul_comm] using h

/-- **Key diagonal-sum identity**: summing the Bell projectors over the phase index `k`
yields the purely diagonal projector onto `{(i, j) | j = i - l}`. -/
theorem sum_bellProj_k (d : ℕ) [NeZero d] (l : ZMod d) (p q : ZMod d × ZMod d) :
    (∑ k : ZMod d, bellProj d k l) p q =
      if p = q ∧ p.2 = p.1 - l then 1 else 0 := by
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  simp only [Matrix.sum_apply, bellProj, bellState]
  by_cases hp : p.2 = p.1 - l
  · by_cases hq : q.2 = q.1 - l
    · simp only [ite_eq_left hp, ite_eq_left hq]
      have hsum : ∑ k : ZMod d,
          ((1 / (Real.sqrt d : ℂ)) * ZMod.stdAddChar (k * p.2)) *
            star ((1 / (Real.sqrt d : ℂ)) * ZMod.stdAddChar (k * q.2)) =
          (d : ℂ)⁻¹ * ∑ k : ZMod d, ZMod.stdAddChar (k * (p.2 - q.2)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [star_mul, star_stdAddChar]
        calc
          1 / (Real.sqrt d : ℂ) * ZMod.stdAddChar (k * p.2) *
              (ZMod.stdAddChar (-(k * q.2)) * star (1 / (Real.sqrt d : ℂ)))
            = ((1 / (Real.sqrt d : ℂ)) * star (1 / (Real.sqrt d : ℂ))) *
                (ZMod.stdAddChar (k * p.2) * ZMod.stdAddChar (-(k * q.2))) := by ring
          _ = (d : ℂ)⁻¹ * ZMod.stdAddChar (k * (p.2 - q.2)) := by
                rw [inv_sqrt_mul_star, ← AddChar.map_add_eq_mul]
                congr 2; ring
      rw [hsum, AddChar.sum_mulShift (p.2 - q.2) (ZMod.isPrimitive_stdAddChar d), ZMod.card]
      by_cases hpq2 : p.2 = q.2
      · have hpq1 : p.1 = q.1 := by
          have : p.1 - l = q.1 - l := hp.symm.trans (hpq2.trans hq)
          exact sub_left_inj.mp this
        have hpq : p = q := Prod.ext hpq1 hpq2
        simp [hpq, hq, inv_mul_cancel₀ hd_ne]
      · have hne : p.2 - q.2 ≠ 0 := sub_ne_zero.mpr hpq2
        have hpq : p ≠ q := fun h => hpq2 (congrArg Prod.snd h)
        simp [hpq, hne]
    · have hpq : p ≠ q := fun h => hq (by rw [← h]; exact hp)
      simp [hp, hq, hpq]
  · simp [hp]

/-- Completeness of the `d²` Bell projectors: `∑_{k, l} P_{k,l} = I_{d²}`. -/
theorem sum_bellProj_eq_one (d : ℕ) [NeZero d] :
    ∑ l : ZMod d, ∑ k : ZMod d, bellProj d k l = 1 := by
  ext p q
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp_rw [sum_bellProj_k d]
  by_cases hpq : p = q
  · subst hpq
    simp only [ite_true, true_and]
    rw [Finset.sum_eq_single (p.1 - p.2)]
    · simp
    · intro l _ hl
      have : p.2 ≠ p.1 - l := fun h => hl (by linear_combination h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp [hpq]

/-- Spectral-weight function for the Eq. (10) magic-simplex family. -/
def simplexWeight (d : ℕ) (A B C D E : ℝ) (k l : ZMod d) : ℝ :=
  if l = 0 then (if k = 0 then A else B)
  else if l = 1 then C
  else if l = -1 then E
  else D

/-- Magic-simplex state in spectral weights `(A, B, C, D, E)`:
`ρ = A P_{0,0} + B ∑_{k≠0} P_{k,0} + C ∑_k P_{k,1} + E ∑_k P_{k,-1} + D ∑_{l∉{0,1,-1}} ∑_k P_{k,l}`. -/
noncomputable def simplexWeightState (d : ℕ) [NeZero d] (A B C D E : ℝ) :
    Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ :=
  ∑ l : ZMod d, ∑ k : ZMod d, (simplexWeight d A B C D E k l : ℂ) • bellProj d k l

/-- Exact Eq. (10) state `ρ[d](q₁, q₂, q₃, q)` as printed in Hiesmayr–Löffler §4 (valid for `d ≥ 3`). -/
noncomputable def eq10State (d : ℕ) [NeZero d] (q1 q2 q3 q : ℝ) :
    Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ :=
  let dr : ℝ := (d : ℝ)
  let c0 : ℝ := (1 - q1 / (dr ^ 2 - (dr + 1)) - q2 / (dr + 1) - q3 - (dr - 3) * q) / dr ^ 2
  (c0 : ℂ) • (1 : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ)
    + ((q1 / (dr ^ 2 - (dr + 1)) : ℝ) : ℂ) • bellProj d 0 0
    + ((q2 / ((dr + 1) * (dr - 1)) : ℝ) : ℂ) • (∑ k ∈ Finset.univ.erase (0 : ZMod d), bellProj d k 0)
    + ((q3 / dr : ℝ) : ℂ) • (∑ k : ZMod d, bellProj d k 1)
    + ((q / dr : ℝ) : ℂ) •
        (∑ l ∈ ((Finset.univ.erase (0 : ZMod d)).erase 1).erase (-1),
          ∑ k : ZMod d, bellProj d k l)

private theorem zmod_one_ne_zero {d : ℕ} (hd : 3 ≤ d) : (1 : ZMod d) ≠ 0 := by
  have : NeZero d := ⟨by omega⟩
  intro h
  have h1 := congrArg ZMod.val h
  simp only [ZMod.val_zero] at h1
  rw [ZMod.val_one'' (by omega)] at h1
  omega

private theorem zmod_neg_one_ne_zero {d : ℕ} (hd : 3 ≤ d) : (-1 : ZMod d) ≠ 0 := by
  intro h
  exact zmod_one_ne_zero hd (neg_eq_zero.mp h)

private theorem zmod_neg_one_ne_one {d : ℕ} (hd : 3 ≤ d) : (-1 : ZMod d) ≠ 1 := by
  have : NeZero d := ⟨by omega⟩
  intro h
  have h2 : ((2 : ℕ) : ZMod d) = 0 := by push_cast; linear_combination -h
  have hv := congrArg ZMod.val h2
  rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega : 2 < d)] at hv
  omega

private theorem zmod_two_not_mem {d : ℕ} (hd : 4 ≤ d) :
    (2 : ZMod d) ≠ 0 ∧ (2 : ZMod d) ≠ 1 ∧ (2 : ZMod d) ≠ -1 := by
  have : NeZero d := ⟨by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h2 : ((2 : ℕ) : ZMod d) = 0 := by simpa using h
    have hv := congrArg ZMod.val h2
    rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega : 2 < d)] at hv
    omega
  · intro h
    have h1 : (1 : ZMod d) = 0 := by linear_combination h
    exact zmod_one_ne_zero (by omega) h1
  · intro h
    have h3 : ((3 : ℕ) : ZMod d) = 0 := by push_cast; linear_combination h
    have hv := congrArg ZMod.val h3
    rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega : 3 < d)] at hv
    omega

/-- Exact identity between the printed Eq. (10) state `eq10State d q1 q2 q3 q` and
`simplexWeightState d A B C D E` for every dimension `d ≥ 3`. -/
theorem eq10State_eq_simplexWeightState (d : ℕ) [NeZero d] (hd : 3 ≤ d) (q1 q2 q3 q : ℝ) :
    let dr : ℝ := (d : ℝ)
    let E : ℝ := (1 - q1 / (dr ^ 2 - (dr + 1)) - q2 / (dr + 1) - q3 - (dr - 3) * q) / dr ^ 2
    eq10State d q1 q2 q3 q =
      simplexWeightState d
        (E + q1 / (dr ^ 2 - (dr + 1)))
        (E + q2 / ((dr + 1) * (dr - 1)))
        (E + q3 / dr)
        (E + q / dr)
        E := by
  intro dr E
  have h10 : (1 : ZMod d) ≠ 0 := zmod_one_ne_zero hd
  have hm10 : (-1 : ZMod d) ≠ 0 := zmod_neg_one_ne_zero hd
  have hm11 : (-1 : ZMod d) ≠ 1 := zmod_neg_one_ne_one hd
  have h1m1 : (1 : ZMod d) ≠ -1 := hm11.symm
  unfold eq10State simplexWeightState
  have hterm_q0 : (E : ℂ) • (1 : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ) =
      ∑ l : ZMod d, ∑ k : ZMod d, (E : ℂ) • bellProj d k l := by
    rw [← sum_bellProj_eq_one d, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.smul_sum
  have hterm_q1 : ((q1 / (dr ^ 2 - (dr + 1)) : ℝ) : ℂ) • bellProj d 0 0 =
      ∑ l : ZMod d, ∑ k : ZMod d,
        (if l = 0 ∧ k = 0 then ((q1 / (dr ^ 2 - (dr + 1)) : ℝ) : ℂ) else 0) • bellProj d k l := by
    symm
    rw [Finset.sum_eq_single (0 : ZMod d)]
    · rw [Finset.sum_eq_single (0 : ZMod d)]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro l _ hl; refine Finset.sum_eq_zero fun k _ => by simp [hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hterm_q2 : ((q2 / ((dr + 1) * (dr - 1)) : ℝ) : ℂ) •
        (∑ k ∈ Finset.univ.erase (0 : ZMod d), bellProj d k 0) =
      ∑ l : ZMod d, ∑ k : ZMod d,
        (if l = 0 ∧ k ≠ 0 then ((q2 / ((dr + 1) * (dr - 1)) : ℝ) : ℂ) else 0) • bellProj d k l := by
    symm
    rw [Finset.sum_eq_single (0 : ZMod d)]
    · rw [Finset.smul_sum]
      have hsub : Finset.univ.erase (0 : ZMod d) =
          Finset.univ.filter (fun k : ZMod d => k ≠ 0) := by
        ext k; simp [Finset.mem_erase]
      rw [hsub, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ≠ 0 <;> simp [hk]
    · intro l _ hl; refine Finset.sum_eq_zero fun k _ => by simp [hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hterm_q3 : ((q3 / dr : ℝ) : ℂ) • (∑ k : ZMod d, bellProj d k 1) =
      ∑ l : ZMod d, ∑ k : ZMod d,
        (if l = 1 then ((q3 / dr : ℝ) : ℂ) else 0) • bellProj d k l := by
    symm
    rw [Finset.sum_eq_single (1 : ZMod d)]
    · simp [Finset.smul_sum]
    · intro l _ hl; refine Finset.sum_eq_zero fun k _ => by simp [hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hterm_q : ((q / dr : ℝ) : ℂ) •
        (∑ l ∈ ((Finset.univ.erase (0 : ZMod d)).erase 1).erase (-1),
          ∑ k : ZMod d, bellProj d k l) =
      ∑ l : ZMod d, ∑ k : ZMod d,
        (if l ≠ 0 ∧ l ≠ 1 ∧ l ≠ -1 then ((q / dr : ℝ) : ℂ) else 0) • bellProj d k l := by
    rw [Finset.smul_sum]
    have hsub : ((Finset.univ.erase (0 : ZMod d)).erase 1).erase (-1) =
        Finset.univ.filter (fun l : ZMod d => l ≠ 0 ∧ l ≠ 1 ∧ l ≠ -1) := by
      ext l; simp [Finset.mem_erase, and_assoc, and_comm]
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l ≠ 0 ∧ l ≠ 1 ∧ l ≠ -1
    · simp [hl, Finset.smul_sum]
    · simp [hl]
  change (E : ℂ) • (1 : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ) +
      ((q1 / (dr ^ 2 - (dr + 1)) : ℝ) : ℂ) • bellProj d 0 0 +
      ((q2 / ((dr + 1) * (dr - 1)) : ℝ) : ℂ) • (∑ k ∈ Finset.univ.erase (0 : ZMod d), bellProj d k 0) +
      ((q3 / dr : ℝ) : ℂ) • (∑ k : ZMod d, bellProj d k 1) +
      ((q / dr : ℝ) : ℂ) •
        (∑ l ∈ ((Finset.univ.erase (0 : ZMod d)).erase 1).erase (-1),
          ∑ k : ZMod d, bellProj d k l) = _
  rw [hterm_q0, hterm_q1, hterm_q2, hterm_q3, hterm_q]
  simp only [← Finset.sum_add_distrib, ← add_smul]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1
  simp only [simplexWeight]
  by_cases hl0 : l = 0
  · subst hl0
    by_cases hk0 : k = 0
    · subst hk0; simp [E, dr, h10.symm, hm10.symm]
    · simp [E, dr, hk0, h10.symm, hm10.symm]
  · by_cases hl1 : l = 1
    · subst hl1; simp [E, dr, h10, h1m1]
    · by_cases hlm1 : l = -1
      · subst hlm1; simp [E, dr, hm10, hm11]
      · simp [E, dr, hl0, hl1, hlm1]

/-- Exact diagonal-plus-Bell decomposition of `simplexWeightState d A B C D E`:
`ρ = (A - B) P_{0,0} + diag(w(i - j))`, where `w(0) = B, w(1) = C, w(-1) = E, w(l) = D`. -/
theorem simplexWeightState_eq_bell_add_diag (d : ℕ) [NeZero d] (_hd : 3 ≤ d)
    (A B C D E : ℝ) :
    simplexWeightState d A B C D E =
      ((A - B : ℝ) : ℂ) • bellProj d 0 0 +
      Matrix.diagonal (fun p : ZMod d × ZMod d =>
        ((if p.1 - p.2 = 0 then B
          else if p.1 - p.2 = 1 then C
          else if p.1 - p.2 = -1 then E
          else D : ℝ) : ℂ)) := by
  let w : ZMod d → ℝ := fun l =>
    if l = 0 then B else if l = 1 then C else if l = -1 then E else D
  have hw : ∀ k l : ZMod d, simplexWeight d A B C D E k l =
      (if k = 0 ∧ l = 0 then A - B else 0) + w l := by
    intro k l
    by_cases hk : k = 0 <;> by_cases hl : l = 0 <;> simp [simplexWeight, w, hk, hl]
  ext p q
  simp only [simplexWeightState, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.diagonal_apply]
  have h1 : ∑ l : ZMod d, ∑ k : ZMod d, (simplexWeight d A B C D E k l : ℂ) * bellProj d k l p q =
      ((A - B : ℝ) : ℂ) * bellProj d 0 0 p q +
      ∑ l : ZMod d, (w l : ℂ) * (∑ k : ZMod d, bellProj d k l) p q := by
    have hsplit : ∀ l : ZMod d, ∑ k : ZMod d,
        (simplexWeight d A B C D E k l : ℂ) * bellProj d k l p q =
        (if l = 0 then ((A - B : ℝ) : ℂ) * bellProj d 0 0 p q else 0) +
        (w l : ℂ) * (∑ k : ZMod d, bellProj d k l) p q := by
      intro l
      simp_rw [hw, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
      congr 1
      · by_cases hl0 : l = 0
        · subst hl0
          rw [Finset.sum_eq_single (0 : ZMod d)]
          · simp
          · intro k _ hk; simp [hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp [hl0]
      · rw [Matrix.sum_apply, Finset.mul_sum]
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp
  rw [h1]
  congr 1
  simp_rw [sum_bellProj_k d]
  by_cases hpq : p = q
  · subst hpq
    simp only [ite_true, true_and]
    rw [Finset.sum_eq_single (p.1 - p.2)]
    · simp [w]
    · intro l _ hl
      have : p.2 ≠ p.1 - l := fun h => hl (by linear_combination h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp [hpq]

/-- Exact trace of `simplexWeightState d A B C D E` for `d ≥ 3`. -/
theorem simplexWeightState_trace (d : ℕ) [NeZero d] (hd : 3 ≤ d) (A B C D E : ℝ) :
    Matrix.trace (simplexWeightState d A B C D E) =
      ((A + ((d : ℝ) - 1) * B + (d : ℝ) * C + (d : ℝ) * ((d : ℝ) - 3) * D + (d : ℝ) * E : ℝ) : ℂ) := by
  have h10 : (1 : ZMod d) ≠ 0 := zmod_one_ne_zero hd
  have hm10 : (-1 : ZMod d) ≠ 0 := zmod_neg_one_ne_zero hd
  have hm11 : (-1 : ZMod d) ≠ 1 := zmod_neg_one_ne_one hd
  simp only [simplexWeightState, Matrix.trace_sum, Matrix.trace_smul, bellProj_trace, smul_eq_mul,
    mul_one]
  have hinner : ∀ l : ZMod d, ∑ k : ZMod d, (simplexWeight d A B C D E k l : ℂ) =
      if l = 0 then ((A + ((d : ℝ) - 1) * B : ℝ) : ℂ)
      else if l = 1 then (((d : ℝ) * C : ℝ) : ℂ)
      else if l = -1 then (((d : ℝ) * E : ℝ) : ℂ)
      else (((d : ℝ) * D : ℝ) : ℂ) := by
    intro l
    by_cases hl0 : l = 0
    · subst hl0
      simp only [simplexWeight, ite_true]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod d))]
      have hrest : ∑ k ∈ Finset.univ.erase (0 : ZMod d),
          ((if k = 0 then A else B : ℝ) : ℂ) = (((d : ℝ) - 1) * B : ℝ) := by
        have : ∀ k ∈ Finset.univ.erase (0 : ZMod d),
            ((if k = 0 then A else B : ℝ) : ℂ) = (B : ℂ) := by
          intro k hk
          have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
          simp [hk0]
        rw [Finset.sum_congr rfl this, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, nsmul_eq_mul]
        have hd1 : 1 ≤ d := by omega
        push_cast [Nat.cast_sub hd1]
        ring
      simp [hrest]
    · by_cases hl1 : l = 1
      · subst hl1
        simp [simplexWeight, h10, Finset.sum_const, ZMod.card]
      · by_cases hlm1 : l = -1
        · subst hlm1
          simp [simplexWeight, hm10, hm11, Finset.sum_const, ZMod.card]
        · simp [simplexWeight, hl0, hl1, hlm1, Finset.sum_const, ZMod.card]
  simp_rw [hinner]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod d))]
  have h1mem : (1 : ZMod d) ∈ Finset.univ.erase 0 := Finset.mem_erase.mpr ⟨h10, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ h1mem]
  have hm1mem : (-1 : ZMod d) ∈ (Finset.univ.erase (0 : ZMod d)).erase 1 :=
    Finset.mem_erase.mpr ⟨hm11, Finset.mem_erase.mpr ⟨hm10, Finset.mem_univ _⟩⟩
  rw [← Finset.add_sum_erase _ _ hm1mem]
  have hrem : ∑ l ∈ ((Finset.univ.erase (0 : ZMod d)).erase 1).erase (-1),
      (if l = 0 then ((A + ((d : ℝ) - 1) * B : ℝ) : ℂ)
       else if l = 1 then (((d : ℝ) * C : ℝ) : ℂ)
       else if l = -1 then (((d : ℝ) * E : ℝ) : ℂ)
       else (((d : ℝ) * D : ℝ) : ℂ)) =
      (((d : ℝ) * ((d : ℝ) - 3) * D : ℝ) : ℂ) := by
    have hconst : ∀ l ∈ ((Finset.univ.erase (0 : ZMod d)).erase 1).erase (-1),
        (if l = 0 then ((A + ((d : ℝ) - 1) * B : ℝ) : ℂ)
         else if l = 1 then (((d : ℝ) * C : ℝ) : ℂ)
         else if l = -1 then (((d : ℝ) * E : ℝ) : ℂ)
         else (((d : ℝ) * D : ℝ) : ℂ)) = (((d : ℝ) * D : ℝ) : ℂ) := by
      intro l hl
      rcases Finset.mem_erase.mp hl with ⟨hlm1, hl'⟩
      rcases Finset.mem_erase.mp hl' with ⟨hl1, hl''⟩
      rcases Finset.mem_erase.mp hl'' with ⟨hl0, _⟩
      simp [hl0, hl1, hlm1]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const,
      Finset.card_erase_of_mem hm1mem, Finset.card_erase_of_mem h1mem,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hd3 : d - 1 - 1 - 1 = d - 3 := by omega
    rw [hd3]
    push_cast [Nat.cast_sub hd]
    ring
  simp only [ite_true, h10, hm10, hm11, ite_false, hrem]
  push_cast
  ring

/-- Unit trace condition for Eq. (10)'s printed parameterization `eq10State` (`d ≥ 3`). -/
theorem eq10State_trace (d : ℕ) [NeZero d] (hd : 3 ≤ d) (q1 q2 q3 q : ℝ) :
    Matrix.trace (eq10State d q1 q2 q3 q) = 1 := by
  rw [eq10State_eq_simplexWeightState d hd q1 q2 q3 q, simplexWeightState_trace d hd]
  set dr : ℝ := (d : ℝ)
  have hdr_pos : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_ne : dr ≠ 0 := by simp only [dr]; linarith
  have h1_ne : dr ^ 2 - (dr + 1) ≠ 0 := by simp only [dr]; nlinarith
  have h2_ne : dr + 1 ≠ 0 := by simp only [dr]; linarith
  have h3_ne : dr - 1 ≠ 0 := by simp only [dr]; linarith
  apply congrArg Complex.ofReal
  field_simp [hd_ne, h1_ne, h2_ne, h3_ne]
  ring

/-- **Exact positivity characterization** of `simplexWeightState d A B C D E` for all `d ≥ 3`. -/
theorem simplexWeightState_posSemidef_iff (d : ℕ) [NeZero d] (hd : 3 ≤ d) (A B C D E : ℝ) :
    (simplexWeightState d A B C D E).PosSemidef ↔
      0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ (4 ≤ d → 0 ≤ D) ∧ 0 ≤ E := by
  constructor
  · intro hpsd
    have htest : ∀ k l : ZMod d, 0 ≤ simplexWeight d A B C D E k l := by
      intro k l
      have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (bellState d k l)
      have hval : star (bellState d k l) ⬝ᵥ
          (simplexWeightState d A B C D E *ᵥ bellState d k l) =
          (simplexWeight d A B C D E k l : ℂ) := by
        simp only [simplexWeightState, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum,
          dotProduct_smul, smul_eq_mul]
        have hterm : ∀ l' k' : ZMod d,
            star (bellState d k l) ⬝ᵥ (bellProj d k' l' *ᵥ bellState d k l) =
            if k = k' ∧ l = l' then 1 else 0 := by
          intro l' k'
          have hfac : star (bellState d k l) ⬝ᵥ (bellProj d k' l' *ᵥ bellState d k l) =
              (star (bellState d k l) ⬝ᵥ bellState d k' l') *
              (star (bellState d k' l') ⬝ᵥ bellState d k l) := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, bellProj, Finset.sum_mul,
              Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            ring
          rw [hfac, bellState_inner, bellState_inner]
          by_cases h : k = k' ∧ l = l'
          · rcases h with ⟨rfl, rfl⟩; simp
          · simp [h]
        simp_rw [hterm]
        rw [Finset.sum_eq_single l]
        · rw [Finset.sum_eq_single k]
          · simp
          · intro k' _ hk'; simp [Ne.symm hk']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro l' _ hl'; refine Finset.sum_eq_zero fun k' _ => by simp [Ne.symm hl']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hval] at hq
      exact Complex.zero_le_real.mp hq
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [simplexWeight] using htest 0 0
    · simpa [simplexWeight, zmod_one_ne_zero hd] using htest 1 0
    · simpa [simplexWeight, zmod_one_ne_zero hd] using htest 0 1
    · intro hd4
      rcases zmod_two_not_mem hd4 with ⟨h20, h21, h2m1⟩
      simpa [simplexWeight, h20, h21, h2m1] using htest 0 2
    · simpa [simplexWeight, zmod_neg_one_ne_zero hd, zmod_neg_one_ne_one hd] using htest 0 (-1)
  · rintro ⟨hA, hB, hC, hD, hE⟩
    have hw_nonneg : ∀ k l : ZMod d, 0 ≤ simplexWeight d A B C D E k l := by
      intro k l
      simp only [simplexWeight]
      by_cases hl0 : l = 0
      · simp only [hl0, ite_true]
        split_ifs <;> assumption
      · by_cases hl1 : l = 1
        · subst hl1; simp only [zmod_one_ne_zero hd, ite_false, ite_true]; exact hC
        · by_cases hlm1 : l = -1
          · subst hlm1
            simp only [zmod_neg_one_ne_zero hd, zmod_neg_one_ne_one hd, ite_false, ite_true]
            exact hE
          · simp only [hl0, hl1, hlm1, ite_false]
            have hd4 : 4 ≤ d := by
              by_contra hlt
              have hd3 : d = 3 := by omega
              subst hd3
              fin_cases l
              · exact hl0 rfl
              · exact hl1 rfl
              · exact hlm1 (by show (2 : ZMod 3) = -1; decide)
            exact hD hd4
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext p q
      have hcw : ∀ k l : ZMod d, star (simplexWeight d A B C D E k l : ℂ) =
          (simplexWeight d A B C D E k l : ℂ) := fun k l => by
        rw [Complex.star_def, Complex.conj_ofReal]
      simp only [simplexWeightState, Matrix.conjTranspose_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, star_sum, star_mul, hcw]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
      have hh := (bellProj_posSemidef d k l).1
      have hpq := congrArg (fun M => M p q) hh
      simp only [Matrix.conjTranspose_apply] at hpq
      rw [mul_comm, hpq]
    · intro x
      simp only [simplexWeightState, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum,
        dotProduct_smul, smul_eq_mul]
      refine Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun k _ => ?_
      exact mul_nonneg (Complex.zero_le_real.mpr (hw_nonneg k l))
        ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (bellProj_posSemidef d k l)).2 x)

/-! ### Section 3: Exact partial-transpose block decomposition and PPT characterization -/

private theorem partialTransposeA_bellProj00 (d : ℕ) [NeZero d] (p q : ZMod d × ZMod d) :
    partialTransposeA (bellProj d 0 0) p q =
      if p.1 = q.2 ∧ p.2 = q.1 then (d : ℂ)⁻¹ else 0 := by
  simp only [partialTransposeA, bellProj, bellState, sub_zero, zero_mul, AddChar.map_zero_eq_one,
    mul_one]
  by_cases h1 : p.2 = q.1
  · by_cases h2 : q.2 = p.1
    · simp only [h1, h2, ite_true, and_self, inv_sqrt_mul_star]
    · have h2' : ¬ (p.1 = q.2) := fun h => h2 h.symm
      simp [h1, h2, h2']
  · simp [h1]

private theorem two_by_two_quad_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hdet : b ^ 2 ≤ a * c) (u v : ℂ) :
    0 ≤ a * Complex.normSq u + c * Complex.normSq v +
      2 * b * (star u * v).re := by
  have hcs : |(star u * v).re| ≤ Real.sqrt (Complex.normSq u) * Real.sqrt (Complex.normSq v) := by
    calc
      |(star u * v).re| ≤ ‖star u * v‖ := Complex.abs_re_le_norm _
      _ = ‖star u‖ * ‖v‖ := norm_mul _ _
      _ = ‖u‖ * ‖v‖ := by rw [norm_star]
      _ = Real.sqrt (Complex.normSq u) * Real.sqrt (Complex.normSq v) := by
            rw [Complex.norm_def, Complex.norm_def]
  have h1 : -|b| * (Real.sqrt (Complex.normSq u) * Real.sqrt (Complex.normSq v)) ≤
      b * (star u * v).re := by
    have hab : |b * (star u * v).re| ≤
        |b| * (Real.sqrt (Complex.normSq u) * Real.sqrt (Complex.normSq v)) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hcs (abs_nonneg b)
    linarith [(abs_le.mp hab).1]
  have h2 : |b| ≤ Real.sqrt a * Real.sqrt c := by
    rw [← Real.sqrt_mul ha]
    exact Real.abs_le_sqrt hdet
  have h3 : 2 * |b| * (Real.sqrt (Complex.normSq u) * Real.sqrt (Complex.normSq v)) ≤
      a * Complex.normSq u + c * Complex.normSq v := by
    have hsq := sq_nonneg (Real.sqrt a * Real.sqrt (Complex.normSq u) -
      Real.sqrt c * Real.sqrt (Complex.normSq v))
    have ha' : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha
    have hc' : (Real.sqrt c) ^ 2 = c := Real.sq_sqrt hc
    have hu' : (Real.sqrt (Complex.normSq u)) ^ 2 = Complex.normSq u :=
      Real.sq_sqrt (Complex.normSq_nonneg u)
    have hv' : (Real.sqrt (Complex.normSq v)) ^ 2 = Complex.normSq v :=
      Real.sq_sqrt (Complex.normSq_nonneg v)
    have hge : 2 * (Real.sqrt a * Real.sqrt c) *
        (Real.sqrt (Complex.normSq u) * Real.sqrt (Complex.normSq v)) ≤
        a * Complex.normSq u + c * Complex.normSq v := by
      nlinarith
    have hle : 2 * |b| * (Real.sqrt (Complex.normSq u) * Real.sqrt (Complex.normSq v)) ≤
        2 * (Real.sqrt a * Real.sqrt c) *
          (Real.sqrt (Complex.normSq u) * Real.sqrt (Complex.normSq v)) := by
      have hnn : 0 ≤ Real.sqrt (Complex.normSq u) * Real.sqrt (Complex.normSq v) := by positivity
      nlinarith
    linarith
  linarith

/-- **Exact PPT (partial-transpose positivity) characterization** of `simplexWeightState`
for every finite dimension `d ≥ 3`:
`ρ^{T_A} ⪰ 0 ↔ 0 ≤ A + (d-1)B ∧ 0 ≤ C ∧ 0 ≤ E ∧ (A-B)² ≤ (d C)(d E) ∧ (4 ≤ d → |A-B| ≤ d D)`. -/
theorem partialTransposeA_simplexWeightState_posSemidef_iff (d : ℕ) [NeZero d] (hd : 3 ≤ d)
    (A B C D E : ℝ) :
    (partialTransposeA (simplexWeightState d A B C D E)).PosSemidef ↔
      0 ≤ A + ((d : ℝ) - 1) * B ∧
      0 ≤ C ∧ 0 ≤ E ∧
      (A - B) ^ 2 ≤ ((d : ℝ) * C) * ((d : ℝ) * E) ∧
      (4 ≤ d → |A - B| ≤ (d : ℝ) * D) := by
  set dr : ℝ := (d : ℝ)
  have hdr_pos : 0 < dr := Nat.cast_pos.mpr (by omega)
  have hdr_ne : (dr : ℂ) ≠ 0 := by exact_mod_cast hdr_pos.ne'
  let w : ZMod d → ℝ := fun l =>
    if l = 0 then B else if l = 1 then C else if l = -1 then E else D
  have hentry : ∀ p q : ZMod d × ZMod d,
      partialTransposeA (simplexWeightState d A B C D E) p q =
      (if p.1 = q.2 ∧ p.2 = q.1 then (((A - B) / dr : ℝ) : ℂ) else 0) +
      (if p = q then (w (p.1 - p.2) : ℂ) else 0) := by
    intro p q
    rw [simplexWeightState_eq_bell_add_diag d hd A B C D E]
    simp only [partialTransposeA, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply]
    congr 1
    · have := partialTransposeA_bellProj00 d p q
      simp only [partialTransposeA] at this
      rw [this]
      split_ifs
      · simp [dr, div_eq_mul_inv]
      · simp
    · by_cases hpq : p = q
      · subst hpq; simp [w]
      · have hne : (q.1, p.2) ≠ (p.1, q.2) := by
          intro h
          apply hpq
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          exact Prod.ext h1.symm h2
        simp [hpq, hne]
  have hquad : ∀ v : ZMod d × ZMod d → ℂ,
      star v ⬝ᵥ (partialTransposeA (simplexWeightState d A B C D E) *ᵥ v) =
      (((∑ p : ZMod d × ZMod d,
          (w (p.1 - p.2) * Complex.normSq (v p) +
           ((A - B) / dr) * (star (v p) * v (p.2, p.1)).re)) : ℝ) : ℂ) := by
    intro v
    have h1 : star v ⬝ᵥ (partialTransposeA (simplexWeightState d A B C D E) *ᵥ v) =
        ∑ p : ZMod d × ZMod d,
          ((w (p.1 - p.2) : ℂ) * (Complex.normSq (v p) : ℂ) +
           (((A - B) / dr : ℝ) : ℂ) * (star (v p) * v (p.2, p.1))) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp_rw [hentry p, add_mul, Finset.sum_add_distrib, mul_add]
      rw [add_comm]
      congr 1
      · rw [Finset.sum_eq_single p]
        · simp only [ite_true, Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
          ring
        · intro q _ hq; simp [Ne.symm hq]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_single (p.2, p.1)]
        · simp only [ite_true, and_self]; ring
        · intro q _ hq
          have : ¬ (p.1 = q.2 ∧ p.2 = q.1) := by
            rintro ⟨h1, h2⟩
            exact hq (Prod.ext h2.symm h1.symm)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1]
    have hswap : ∑ p : ZMod d × ZMod d, star (v p) * v (p.2, p.1) =
        ((∑ p : ZMod d × ZMod d, (star (v p) * v (p.2, p.1)).re : ℝ) : ℂ) := by
      have hconj : ∑ p : ZMod d × ZMod d, star (v p) * v (p.2, p.1) =
          ∑ p : ZMod d × ZMod d, star (star (v p) * v (p.2, p.1)) := by
        refine Fintype.sum_equiv (Equiv.prodComm (ZMod d) (ZMod d)) _ _ fun p => ?_
        simp only [Equiv.prodComm_apply, Prod.swap, star_mul, star_star, mul_comm]
      apply Complex.ext
      · simp
      · simp only [Complex.ofReal_im, Complex.im_sum]
        have him := congrArg Complex.im hconj
        simp only [Complex.im_sum, Complex.star_def, Complex.conj_im, Finset.sum_neg_distrib] at him
        simp only [Complex.star_def]
        linarith
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hswap]
    push_cast
    rfl
  -- Helper: test on a 2-point vector supported on {(p, swap p)}
  have h2test : (∀ v : ZMod d × ZMod d → ℂ,
      0 ≤ ∑ p : ZMod d × ZMod d,
        (w (p.1 - p.2) * Complex.normSq (v p) +
         ((A - B) / dr) * (star (v p) * v (p.2, p.1)).re)) →
      ∀ (i j : ZMod d), i ≠ j → ∀ (x y : ℝ),
        0 ≤ w (i - j) * x ^ 2 + w (j - i) * y ^ 2 + 2 * ((A - B) / dr) * (x * y) := by
    intro hnonneg i j hij x y
    let v : ZMod d × ZMod d → ℂ := fun p =>
      if p = (i, j) then (x : ℂ) else if p = (j, i) then (y : ℂ) else 0
    have hne : (i, j) ≠ (j, i) := fun h => hij (congrArg Prod.fst h)
    have hv := hnonneg v
    have hsum : ∑ p : ZMod d × ZMod d,
        (w (p.1 - p.2) * Complex.normSq (v p) +
         ((A - B) / dr) * (star (v p) * v (p.2, p.1)).re) =
        w (i - j) * x ^ 2 + w (j - i) * y ^ 2 + 2 * ((A - B) / dr) * (x * y) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (i, j))]
      have hmem : (j, i) ∈ Finset.univ.erase (i, j) :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      have hrest : ∑ p ∈ (Finset.univ.erase (i, j)).erase (j, i),
          (w (p.1 - p.2) * Complex.normSq (v p) +
           ((A - B) / dr) * (star (v p) * v (p.2, p.1)).re) = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        rcases Finset.mem_erase.mp hp with ⟨hp2, hp'⟩
        rcases Finset.mem_erase.mp hp' with ⟨hp1, _⟩
        simp [v, hp1, hp2]
      rw [hrest, add_zero]
      simp only [v, ite_true, hne, hne.symm, ite_false, Complex.normSq_ofReal, Complex.star_def,
        Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    linarith
  constructor
  · intro hpsd
    have hnonneg : ∀ v : ZMod d × ZMod d → ℂ,
        0 ≤ ∑ p : ZMod d × ZMod d,
          (w (p.1 - p.2) * Complex.normSq (v p) +
           ((A - B) / dr) * (star (v p) * v (p.2, p.1)).re) := by
      intro v
      have := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v
      rw [hquad v] at this
      exact Complex.zero_le_real.mp this
    have h01 : (1 : ZMod d) ≠ 0 := zmod_one_ne_zero hd
    have hm10 : (-1 : ZMod d) ≠ 0 := zmod_neg_one_ne_zero hd
    have hm11 : (-1 : ZMod d) ≠ 1 := zmod_neg_one_ne_one hd
    have hdiag : 0 ≤ A + (dr - 1) * B := by
      let v : ZMod d × ZMod d → ℂ := fun p => if p = (0, 0) then 1 else 0
      have hv := hnonneg v
      rw [Finset.sum_eq_single (0, 0)] at hv
      · simp only [v, sub_self, ite_true, Complex.normSq_one, mul_one, star_one,
          Complex.one_re, w] at hv
        have h1 : 0 ≤ dr * (B + (A - B) / dr) := mul_nonneg hdr_pos.le hv
        have : dr * (B + (A - B) / dr) = A + (dr - 1) * B := by
          field_simp [hdr_pos.ne']
          ring
        linarith
      · intro p _ hp; simp [v, hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hCE : ∀ x y : ℝ, 0 ≤ C * x ^ 2 + E * y ^ 2 + 2 * ((A - B) / dr) * (x * y) := by
      intro x y
      have := h2test hnonneg 1 0 h01 x y
      simpa only [sub_zero, zero_sub, w, h01, hm10, hm11, ite_true, ite_false] using this
    have hC : 0 ≤ C := by simpa using hCE 1 0
    have hE : 0 ≤ E := by simpa using hCE 0 1
    have hdet : (A - B) ^ 2 ≤ (dr * C) * (dr * E) := by
      by_cases hC0 : C = 0
      · subst hC0
        have hAB0 : A - B = 0 := by
          by_contra hne
          have h := hCE (-((E + 1) * dr / (A - B))) 1
          have hsimpl : 0 * (-((E + 1) * dr / (A - B))) ^ 2 + E * 1 ^ 2 +
              2 * ((A - B) / dr) * (-((E + 1) * dr / (A - B)) * 1) = -E - 2 := by
            field_simp [hdr_pos.ne', hne]; ring
          linarith
        rw [hAB0]; norm_num
      · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
        have h := hCE (-((A - B) / (dr * C))) 1
        have hsimpl : C * (-((A - B) / (dr * C))) ^ 2 + E * 1 ^ 2 +
            2 * ((A - B) / dr) * (-((A - B) / (dr * C)) * 1) =
            ((dr * C) * (dr * E) - (A - B) ^ 2) / (dr ^ 2 * C) := by
          field_simp [hdr_pos.ne', hCpos.ne']; ring
        rw [hsimpl] at h
        have hden : 0 < dr ^ 2 * C := by positivity
        have hnum := (div_nonneg_iff.mp h).resolve_right (fun hc => by linarith [hc.2])
        linarith [hnum.1]
    have hD : 4 ≤ d → |A - B| ≤ dr * D := by
      intro hd4
      rcases zmod_two_not_mem hd4 with ⟨h20, h21, h2m1⟩
      have hm20 : (-2 : ZMod d) ≠ 0 := by intro h; exact h20 (neg_eq_zero.mp h)
      have hm21 : (-2 : ZMod d) ≠ 1 := by
        intro h; exact h2m1 (by linear_combination -h)
      have hm2m1 : (-2 : ZMod d) ≠ -1 := by
        intro h; exact h21 (neg_inj.mp h)
      have hpos := h2test hnonneg 2 0 h20 1 1
      have hneg := h2test hnonneg 2 0 h20 1 (-1)
      simp only [sub_zero, zero_sub, w, h20, h21, h2m1, hm20, hm21, hm2m1, ite_false] at hpos hneg
      have h1 : -(dr * D) ≤ A - B := by
        have : 0 ≤ dr * (D * 1 ^ 2 + D * 1 ^ 2 + 2 * ((A - B) / dr) * (1 * 1)) :=
          mul_nonneg hdr_pos.le hpos
        have hrew : dr * (D * 1 ^ 2 + D * 1 ^ 2 + 2 * ((A - B) / dr) * (1 * 1)) =
            2 * (dr * D + (A - B)) := by field_simp [hdr_pos.ne']; ring
        linarith
      have h2 : A - B ≤ dr * D := by
        have : 0 ≤ dr * (D * 1 ^ 2 + D * (-1) ^ 2 + 2 * ((A - B) / dr) * (1 * -1)) :=
          mul_nonneg hdr_pos.le hneg
        have hrew : dr * (D * 1 ^ 2 + D * (-1) ^ 2 + 2 * ((A - B) / dr) * (1 * -1)) =
            2 * (dr * D - (A - B)) := by field_simp [hdr_pos.ne']; ring
        linarith
      exact abs_le.mpr ⟨h1, h2⟩
    exact ⟨hdiag, hC, hE, hdet, hD⟩
  · rintro ⟨hdiag, hC, hE, hdet, hD⟩
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext p q
      simp only [Matrix.conjTranspose_apply, hentry]
      rw [star_add]
      congr 1
      · by_cases h : q.1 = p.2 ∧ q.2 = p.1
        · rcases h with ⟨h1, h2⟩
          simp [h1.symm, h2.symm, Complex.conj_ofReal]
        · have h' : ¬ (p.1 = q.2 ∧ p.2 = q.1) := by tauto
          simp [h, h']
      · by_cases hpq : p = q
        · subst hpq; simp [Complex.conj_ofReal]
        · simp [hpq, Ne.symm hpq]
    · intro v
      rw [hquad v, Complex.zero_le_real]
      -- Symmetrize the sum by averaging each p with (p.2, p.1)!
      have hsym : 2 * ∑ p : ZMod d × ZMod d,
          (w (p.1 - p.2) * Complex.normSq (v p) +
           ((A - B) / dr) * (star (v p) * v (p.2, p.1)).re) =
          ∑ p : ZMod d × ZMod d,
            (w (p.1 - p.2) * Complex.normSq (v p) +
             w (p.2 - p.1) * Complex.normSq (v (p.2, p.1)) +
             2 * ((A - B) / dr) * (star (v p) * v (p.2, p.1)).re) := by
        have hswap : ∑ p : ZMod d × ZMod d,
            (w (p.1 - p.2) * Complex.normSq (v p) +
             ((A - B) / dr) * (star (v p) * v (p.2, p.1)).re) =
            ∑ p : ZMod d × ZMod d,
              (w (p.2 - p.1) * Complex.normSq (v (p.2, p.1)) +
               ((A - B) / dr) * (star (v p) * v (p.2, p.1)).re) := by
          refine Fintype.sum_equiv (Equiv.prodComm (ZMod d) (ZMod d)) _ _ fun p => ?_
          simp only [Equiv.prodComm_apply, Prod.swap]
          congr 2
          simp [Complex.mul_re]
          ring
        calc
          2 * ∑ p : ZMod d × ZMod d,
              (w (p.1 - p.2) * Complex.normSq (v p) +
               ((A - B) / dr) * (star (v p) * v (p.2, p.1)).re)
            = (∑ p : ZMod d × ZMod d,
                (w (p.1 - p.2) * Complex.normSq (v p) +
                 ((A - B) / dr) * (star (v p) * v (p.2, p.1)).re)) +
              (∑ p : ZMod d × ZMod d,
                (w (p.2 - p.1) * Complex.normSq (v (p.2, p.1)) +
                 ((A - B) / dr) * (star (v p) * v (p.2, p.1)).re)) := by
                rw [two_mul]; congr 1
          _ = _ := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun p _ => by ring
      have hterm_nonneg : ∀ p : ZMod d × ZMod d,
          0 ≤ w (p.1 - p.2) * Complex.normSq (v p) +
              w (p.2 - p.1) * Complex.normSq (v (p.2, p.1)) +
              2 * ((A - B) / dr) * (star (v p) * v (p.2, p.1)).re := by
        intro p
        by_cases hl0 : p.1 - p.2 = 0
        · have heq : p.1 = p.2 := sub_eq_zero.mp hl0
          have hl0' : p.2 - p.1 = 0 := sub_eq_zero.mpr heq.symm
          have hswap_eq : (p.2, p.1) = p := Prod.ext heq.symm heq
          rw [hswap_eq, hl0, hl0']
          simp only [w, ite_true]
          have hre : (star (v p) * v p).re = Complex.normSq (v p) := by
            rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
          rw [hre]
          have hcoef : 0 ≤ B + (A - B) / dr := by
            have h1 : B + (A - B) / dr = (A + (dr - 1) * B) / dr := by
              field_simp [hdr_pos.ne']; ring
            rw [h1]
            exact div_nonneg hdiag hdr_pos.le
          have hnn := Complex.normSq_nonneg (v p)
          nlinarith
        · by_cases hl1 : p.1 - p.2 = 1
          · have h2 : p.2 - p.1 = -1 := by linear_combination -hl1
            rw [hl1, h2]
            simp only [w, zmod_one_ne_zero hd, zmod_neg_one_ne_zero hd, zmod_neg_one_ne_one hd,
              ite_true, ite_false]
            have hdet' : ((A - B) / dr) ^ 2 ≤ C * E := by
              rw [div_pow, div_le_iff₀ (by positivity)]
              nlinarith
            exact two_by_two_quad_nonneg hC hE hdet' (v p) (v (p.2, p.1))
          · by_cases hlm1 : p.1 - p.2 = -1
            · have h2 : p.2 - p.1 = 1 := by linear_combination -hlm1
              rw [hlm1, h2]
              simp only [w, zmod_one_ne_zero hd, zmod_neg_one_ne_zero hd, zmod_neg_one_ne_one hd,
                ite_true, ite_false]
              have hdet' : ((A - B) / dr) ^ 2 ≤ E * C := by
                rw [div_pow, div_le_iff₀ (by positivity)]
                nlinarith
              exact two_by_two_quad_nonneg hE hC hdet' (v p) (v (p.2, p.1))
            · have h2_0 : p.2 - p.1 ≠ 0 := by intro h; exact hl0 (by linear_combination -h)
              have h2_1 : p.2 - p.1 ≠ 1 := by intro h; exact hlm1 (by linear_combination -h)
              have h2_m1 : p.2 - p.1 ≠ -1 := by intro h; exact hl1 (by linear_combination -h)
              simp only [w, hl0, hl1, hlm1, h2_0, h2_1, h2_m1, ite_false]
              have hd4 : 4 ≤ d := by
                by_contra hlt
                have hd3 : d = 3 := by omega
                subst hd3
                have hx : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = -1 := by decide
                rcases hx (p.1 - p.2) with h | h | h
                · exact hl0 h
                · exact hl1 h
                · exact hlm1 h
              have hDabs := hD hd4
              have hD_nonneg : 0 ≤ D := by
                have : 0 ≤ dr * D := le_trans (abs_nonneg _) hDabs
                nlinarith
              have hdet' : ((A - B) / dr) ^ 2 ≤ D * D := by
                rw [div_pow, div_le_iff₀ (by positivity)]
                have hsq : (A - B) ^ 2 ≤ (dr * D) ^ 2 := by
                  rw [← sq_abs]
                  exact sq_le_sq' (by linarith [abs_nonneg (A - B)]) hDabs
                nlinarith
              exact two_by_two_quad_nonneg hD_nonneg hD_nonneg hdet' (v p) (v (p.2, p.1))
      have hsum_nonneg : 0 ≤ ∑ p : ZMod d × ZMod d,
          (w (p.1 - p.2) * Complex.normSq (v p) +
           w (p.2 - p.1) * Complex.normSq (v (p.2, p.1)) +
           2 * ((A - B) / dr) * (star (v p) * v (p.2, p.1)).re) :=
        Finset.sum_nonneg fun p _ => hterm_nonneg p
      linarith

/-! ### Section 4: Exact evaluation of `I_m(ρ[d])` on the magic simplex -/

/-- Computational basis on `ZMod d`. -/
def compBasis (d : ℕ) : ZMod d → ZMod d → ℂ := fun i j => if i = j then 1 else 0

/-- Shifted computational basis `|i - 1⟩` on Bob (outcome relabeling, §3 p. 4). -/
def shiftedCompBasis (d : ℕ) : ZMod d → ZMod d → ℂ := fun i j => if j = i - 1 then 1 else 0

/-- Exact correlation in the shifted computational basis: `C_{comp, shifted}(ρ[d]) = d · C`. -/
theorem mubCorrelation_comp_shifted (d : ℕ) [NeZero d] (hd : 3 ≤ d) (A B C D E : ℝ) :
    mubCorrelation (compBasis d) (shiftedCompBasis d) (simplexWeightState d A B C D E) =
      (d : ℝ) * C := by
  have h10 : (1 : ZMod d) ≠ 0 := zmod_one_ne_zero hd
  unfold mubCorrelation
  have hterm : ∀ i : ZMod d,
      (star (fun p : ZMod d × ZMod d => compBasis d i p.1 * shiftedCompBasis d i p.2) ⬝ᵥ
        (simplexWeightState d A B C D E *ᵥ
          fun p : ZMod d × ZMod d => compBasis d i p.1 * shiftedCompBasis d i p.2)).re = C := by
    intro i
    have hvec : (fun p : ZMod d × ZMod d => compBasis d i p.1 * shiftedCompBasis d i p.2) =
        fun p => if p = (i, i - 1) then 1 else 0 := by
      ext ⟨a, b⟩
      simp only [compBasis, shiftedCompBasis]
      by_cases h1 : i = a
      · by_cases h2 : b = i - 1
        · subst h1 h2; simp
        · subst h1; simp [h2]
      · have : (a, b) ≠ (i, i - 1) := fun h => h1 (congrArg Prod.fst h).symm
        simp [h1, this]
    rw [hvec]
    have hval : star (fun p : ZMod d × ZMod d => if p = (i, i - 1) then (1 : ℂ) else 0) ⬝ᵥ
        (simplexWeightState d A B C D E *ᵥ
          fun p : ZMod d × ZMod d => if p = (i, i - 1) then (1 : ℂ) else 0) =
        simplexWeightState d A B C D E (i, i - 1) (i, i - 1) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      rw [Finset.sum_eq_single (i, i - 1)]
      · simp only [ite_true, star_one, one_mul]
        rw [Finset.sum_eq_single (i, i - 1)]
        · simp
        · intro q _ hq; simp [hq]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro p _ hp; simp [hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hval, simplexWeightState_eq_bell_add_diag d hd A B C D E]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, ite_true,
      bellProj, bellState, sub_zero]
    have hne : i - 1 ≠ i := by intro h; exact h10 (by linear_combination -h)
    have hdiff : i - (i - 1) = 1 := by ring
    simp [hne, hdiff, h10]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

/-- Exact correlation in any orthonormal basis `U` mutually unbiased to the computational basis
paired with its conjugate `U*`: `C_{U, U*}(ρ[d]) = (1 + (d - 1)(A - B)) / d` (when `Tr ρ[d] = 1`). -/
theorem mubCorrelation_unbiased_conj (d : ℕ) [NeZero d] (hd : 3 ≤ d)
    (A B C D E : ℝ)
    (htr : A + ((d : ℝ) - 1) * B + (d : ℝ) * C + (d : ℝ) * ((d : ℝ) - 3) * D + (d : ℝ) * E = 1)
    {U : ZMod d → ZMod d → ℂ} (hU_on : IsOrthonormalBasis U)
    (hU_unbiased : ∀ i j : ZMod d, Complex.normSq (U i j) = (d : ℝ)⁻¹) :
    mubCorrelation U (fun i j => star (U i j)) (simplexWeightState d A B C D E) =
      (1 + ((d : ℝ) - 1) * (A - B)) / (d : ℝ) := by
  set dr : ℝ := (d : ℝ)
  have hdr_pos : 0 < dr := Nat.cast_pos.mpr (by omega)
  let w : ZMod d → ℝ := fun l =>
    if l = 0 then B else if l = 1 then C else if l = -1 then E else D
  have htr_diag : ∑ p : ZMod d × ZMod d, w (p.1 - p.2) = 1 - (A - B) := by
    have htrC := simplexWeightState_trace d hd A B C D E
    rw [simplexWeightState_eq_bell_add_diag d hd A B C D E, Matrix.trace_add,
      Matrix.trace_smul, bellProj_trace, smul_eq_mul, mul_one, Matrix.trace_diagonal] at htrC
    have hsum : (∑ p : ZMod d × ZMod d, (w (p.1 - p.2) : ℂ)) = ((1 - (A - B) : ℝ) : ℂ) := by
      have h1 : ((A - B : ℝ) : ℂ) + ∑ p : ZMod d × ZMod d, (w (p.1 - p.2) : ℂ) = 1 := by
        have htr1 : ((A + ((d : ℝ) - 1) * B + (d : ℝ) * C +
            (d : ℝ) * ((d : ℝ) - 3) * D + (d : ℝ) * E : ℝ) : ℂ) = 1 := by
          rw [htr]; simp
        simpa [w, htr1] using htrC
      push_cast at h1 ⊢
      linear_combination h1
    exact Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using hsum)
  -- For each i, compute ⟨U_i ⊗ U_i* | ρ | U_i ⊗ U_i*⟩
  have hterm : ∀ i : ZMod d,
      (star (fun p : ZMod d × ZMod d => U i p.1 * star (U i p.2)) ⬝ᵥ
        (simplexWeightState d A B C D E *ᵥ
          fun p : ZMod d × ZMod d => U i p.1 * star (U i p.2))).re =
      (A - B) / dr + (1 - (A - B)) / dr ^ 2 := by
    intro i
    rw [simplexWeightState_eq_bell_add_diag d hd A B C D E, Matrix.add_mulVec,
      Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, Complex.add_re]
    -- Part 1: bellProj d 0 0 gives 1/d
    have hbell : star (fun p : ZMod d × ZMod d => U i p.1 * star (U i p.2)) ⬝ᵥ
        (bellProj d 0 0 *ᵥ fun p : ZMod d × ZMod d => U i p.1 * star (U i p.2)) =
        (dr : ℂ)⁻¹ := by
      have hfac : star (fun p : ZMod d × ZMod d => U i p.1 * star (U i p.2)) ⬝ᵥ
          (bellProj d 0 0 *ᵥ fun p : ZMod d × ZMod d => U i p.1 * star (U i p.2)) =
          (star (fun p : ZMod d × ZMod d => U i p.1 * star (U i p.2)) ⬝ᵥ bellState d 0 0) *
          (star (bellState d 0 0) ⬝ᵥ fun p : ZMod d × ZMod d => U i p.1 * star (U i p.2)) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, bellProj, Finset.sum_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        ring
      rw [hfac]
      have hinner1 : star (fun p : ZMod d × ZMod d => U i p.1 * star (U i p.2)) ⬝ᵥ
          bellState d 0 0 = 1 / (Real.sqrt d : ℂ) := by
        simp only [dotProduct, Pi.star_apply, bellState, sub_zero, zero_mul,
          AddChar.map_zero_eq_one, mul_one, Fintype.sum_prod_type]
        calc
          ∑ a : ZMod d, ∑ b : ZMod d,
              star (U i a * star (U i b)) * (if b = a then 1 / (Real.sqrt d : ℂ) else 0)
            = ∑ a : ZMod d, (star (U i a) * U i a) * (1 / (Real.sqrt d : ℂ)) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.sum_eq_single a]
                · simp only [ite_true, star_mul, star_star, mul_comm (U i a)]
                · intro b _ hb; simp [hb]
                · intro h; exact absurd (Finset.mem_univ _) h
          _ = (∑ a : ZMod d, star (U i a) * U i a) * (1 / (Real.sqrt d : ℂ)) :=
                (Finset.sum_mul _ _ _).symm
          _ = 1 / (Real.sqrt d : ℂ) := by
                have := hU_on i i
                simp only [ite_true] at this
                rw [this, one_mul]
      have hinner2 : star (bellState d 0 0) ⬝ᵥ
          (fun p : ZMod d × ZMod d => U i p.1 * star (U i p.2)) =
          star (1 / (Real.sqrt d : ℂ)) := by
        have h := congrArg star hinner1
        simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star] at h ⊢
        exact h
      rw [hinner1, hinner2, inv_sqrt_mul_star]
      simp [dr]
    -- Part 2: diagonal gives (1 - (A - B)) / d²
    have hdiag : (star (fun p : ZMod d × ZMod d => U i p.1 * star (U i p.2)) ⬝ᵥ
        (Matrix.diagonal (fun p : ZMod d × ZMod d => (w (p.1 - p.2) : ℂ)) *ᵥ
          fun p : ZMod d × ZMod d => U i p.1 * star (U i p.2))).re =
        (1 - (A - B)) / dr ^ 2 := by
      have hval : star (fun p : ZMod d × ZMod d => U i p.1 * star (U i p.2)) ⬝ᵥ
          (Matrix.diagonal (fun p : ZMod d × ZMod d => (w (p.1 - p.2) : ℂ)) *ᵥ
            fun p : ZMod d × ZMod d => U i p.1 * star (U i p.2)) =
          (((∑ p : ZMod d × ZMod d, w (p.1 - p.2) * (dr⁻¹ * dr⁻¹)) : ℝ) : ℂ) := by
        simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
        push_cast
        refine Finset.sum_congr rfl fun p _ => ?_
        have h1 : star (U i p.1 * star (U i p.2)) * ((w (p.1 - p.2) : ℂ) * (U i p.1 * star (U i p.2))) =
            (w (p.1 - p.2) : ℂ) * ((star (U i p.1) * U i p.1) * (star (U i p.2) * U i p.2)) := by
          simp only [star_mul, star_star]; ring
        rw [h1]
        have hn1 : star (U i p.1) * U i p.1 = (dr⁻¹ : ℂ) := by
          rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, hU_unbiased i p.1]
          simp [dr]
        have hn2 : star (U i p.2) * U i p.2 = (dr⁻¹ : ℂ) := by
          rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, hU_unbiased i p.2]
          simp [dr]
        rw [hn1, hn2]
      rw [hval, Complex.ofReal_re, ← Finset.sum_mul, htr_diag]
      field_simp [hdr_pos.ne']
    rw [hbell, hdiag]
    have hre1 : (((A - B : ℝ) : ℂ) * (dr : ℂ)⁻¹).re = (A - B) / dr := by
      rw [show ((A - B : ℝ) : ℂ) * (dr : ℂ)⁻¹ = (((A - B) / dr : ℝ) : ℂ) by
        push_cast; rw [div_eq_mul_inv], Complex.ofReal_re]
    rw [hre1]
  unfold mubCorrelation
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  change dr * ((A - B) / dr + (1 - (A - B)) / dr ^ 2) = (1 + (dr - 1) * (A - B)) / dr
  field_simp [hdr_pos.ne']
  ring

/-- Exact closed-form evaluation of `I_m(ρ[d])` for any `m`-MUB family (`m ≥ 1`) whose
0-th basis is the computational basis (shifted on Bob) and whose remaining `m - 1` bases
are conjugate-paired on Bob. -/
theorem mubIndex_simplexWeightState (d m : ℕ) [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    (A B C D E : ℝ)
    (htr : A + ((d : ℝ) - 1) * B + (d : ℝ) * C + (d : ℝ) * ((d : ℝ) - 3) * D + (d : ℝ) * E = 1)
    {U : Fin m → ZMod d → ZMod d → ℂ} (hU : IsMubFamily m U)
    (hU0 : U ⟨0, hm⟩ = compBasis d) :
    let V : Fin m → ZMod d → ZMod d → ℂ := fun s =>
      if s = ⟨0, hm⟩ then shiftedCompBasis d else fun i j => star (U s i j)
    mubIndex U V (simplexWeightState d A B C D E) =
      (d : ℝ) * C + ((m : ℝ) - 1) * (1 + ((d : ℝ) - 1) * (A - B)) / (d : ℝ) := by
  intro V
  have h0_mem : (⟨0, hm⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
  unfold mubIndex
  rw [← Finset.add_sum_erase _ _ h0_mem]
  have hfirst : mubCorrelation (U ⟨0, hm⟩) (V ⟨0, hm⟩) (simplexWeightState d A B C D E) =
      (d : ℝ) * C := by
    simp only [V, ite_true, hU0]
    exact mubCorrelation_comp_shifted d hd A B C D E
  have hrest : ∀ s ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m),
      mubCorrelation (U s) (V s) (simplexWeightState d A B C D E) =
      (1 + ((d : ℝ) - 1) * (A - B)) / (d : ℝ) := by
    intro s hs
    have hs0 : s ≠ ⟨0, hm⟩ := (Finset.mem_erase.mp hs).1
    simp only [V, hs0, ite_false]
    refine mubCorrelation_unbiased_conj d hd A B C D E htr (hU.1 s) fun i j => ?_
    have hmb := hU.2 ⟨0, hm⟩ s hs0.symm j i
    rw [hU0] at hmb
    have hsum : ∑ k : ZMod d, star (compBasis d j k) * U s i k = U s i j := by
      rw [Finset.sum_eq_single j]
      · simp [compBasis]
      · intro k _ hk; simp [compBasis, Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, ZMod.card] at hmb
    exact hmb
  rw [hfirst, Finset.sum_congr rfl hrest, Finset.sum_const,
    Finset.card_erase_of_mem h0_mem, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.cast_sub hm, Nat.cast_one]
  ring

/-- Complete-set MUB index `I_{d+1}(ρ[d])` expressed in Eq. (10)'s `(q₁, q₂, q₃, q)` parameters:
`I_{d+1}(ρ[d]) = 1 + (1 + q₁ - q₂ + (d - 1) q₃ - (d - 3) q) / d`.
This explains the exact denominators `d² - (d + 1)` and `(d + 1)(d - 1)` in Eq. (10), making
the entanglement boundary `I_{d+1} = 2` a slope-`+1` line `q₁ - q₂ = const` in Fig. 1. -/
theorem completeMubIndex_eq10_formula (d : ℕ) (hd : 3 ≤ d) (q1 q2 q3 q : ℝ) :
    let dr : ℝ := (d : ℝ)
    let E : ℝ := (1 - q1 / (dr ^ 2 - (dr + 1)) - q2 / (dr + 1) - q3 - (dr - 3) * q) / dr ^ 2
    let A : ℝ := E + q1 / (dr ^ 2 - (dr + 1))
    let B : ℝ := E + q2 / ((dr + 1) * (dr - 1))
    let C : ℝ := E + q3 / dr
    dr * C + dr * (1 + (dr - 1) * (A - B)) / dr =
      1 + (1 + q1 - q2 + (dr - 1) * q3 - (dr - 3) * q) / dr := by
  intro dr E A B C
  have hdr_pos : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_ne : dr ≠ 0 := by simp only [dr]; linarith
  have h1_ne : dr ^ 2 - (dr + 1) ≠ 0 := by simp only [dr]; nlinarith
  have h2_ne : dr + 1 ≠ 0 := by simp only [dr]; linarith
  have h3_ne : dr - 1 ≠ 0 := by simp only [dr]; linarith
  simp only [A, B, C, E]
  field_simp [hd_ne, h1_ne, h2_ne, h3_ne]
  ring

/-! ### Section 5: Universal Eq. (11) exact minimum, `d = 2` non-existence, and `m ≤ d - 1` threshold -/

/-- **Universal Eq. (11) lower bound**: for EVERY dimension `d ≥ 3` and EVERY PSD,
unit-trace, PPT state `ρ[d]` in Eq. (10),
`2 - I_{d+1}(ρ[d]) ≥ -1 / (d + 2√d)`. -/
theorem eq11_lower_bound (d : ℕ) [NeZero d] (hd : 3 ≤ d) (A B C D E : ℝ)
    (hpsd : (simplexWeightState d A B C D E).PosSemidef)
    (htr : Matrix.trace (simplexWeightState d A B C D E) = 1)
    (hppt : (partialTransposeA (simplexWeightState d A B C D E)).PosSemidef) :
    -(1 / ((d : ℝ) + 2 * Real.sqrt (d : ℝ))) ≤
      2 - ((d : ℝ) * C + (d : ℝ) * (1 + ((d : ℝ) - 1) * (A - B)) / (d : ℝ)) := by
  have hdr3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  set dr : ℝ := (d : ℝ)
  have hdr_pos : 0 < dr := by linarith
  have hs_pos : 0 < Real.sqrt dr := Real.sqrt_pos.mpr hdr_pos
  have hs_sq : (Real.sqrt dr) ^ 2 = dr := Real.sq_sqrt hdr_pos.le
  rcases (simplexWeightState_posSemidef_iff d hd A B C D E).mp hpsd with
    ⟨hA, hB, hC, hD_pos, hE⟩
  rcases (partialTransposeA_simplexWeightState_posSemidef_iff d hd A B C D E).mp hppt with
    ⟨_, _, _, hdet, hD_ppt⟩
  have htr_real : A + (dr - 1) * B + dr * C + dr * (dr - 3) * D + dr * E = 1 := by
    rw [simplexWeightState_trace d hd] at htr
    exact Complex.ofReal_injective htr
  set x : ℝ := A - B
  set c : ℝ := dr * C
  set e : ℝ := dr * E
  have hc_nn : 0 ≤ c := by positivity
  have he_nn : 0 ≤ e := by positivity
  have hI : dr * C + dr * (1 + (dr - 1) * (A - B)) / dr = 1 + (dr - 1) * x + c := by
    field_simp [hdr_pos.ne']
    ring
  rw [hI]
  by_cases hx : x ≤ 0
  · -- If x ≤ 0 then c ≤ 1 so 2 - (1 + (d-1)x + c) ≥ 0 > -1/(d + 2√d)
    have hDterm : 0 ≤ dr * (dr - 3) * D := by
      by_cases hd4 : 4 ≤ d
      · have hD0 := hD_pos hd4
        have : (0 : ℝ) ≤ dr - 3 := by linarith
        positivity
      · have hd3 : d = 3 := by omega
        have : dr = 3 := by simp [dr, hd3]
        rw [this]; norm_num
    have hc_le1 : c ≤ 1 := by
      have : 0 ≤ A + (dr - 1) * B + dr * (dr - 3) * D + dr * E := by
        have : 0 ≤ dr - 1 := by linarith
        nlinarith
      linarith
    have hneg : -(1 / (dr + 2 * Real.sqrt dr)) ≤ 0 := by
      have : 0 < dr + 2 * Real.sqrt dr := by positivity
      linarith [div_pos one_pos this]
    nlinarith
  · push Not at hx
    -- Key normalization + PPT inequality: (d - 2) x + c + e ≤ 1
    have hnorm : (dr - 2) * x + c + e ≤ 1 := by
      have hDbound : (dr - 3) * x ≤ dr * (dr - 3) * D := by
        by_cases hd4 : 4 ≤ d
        · have h1 : x ≤ dr * D := le_trans (le_abs_self x) (hD_ppt hd4)
          have h2 : 0 ≤ dr - 3 := by linarith
          nlinarith
        · have hd3 : d = 3 := by omega
          have : dr = 3 := by simp [dr, hd3]
          rw [this]; norm_num
      have : A + (dr - 1) * B = x + dr * B := by simp only [x]; ring
      nlinarith
    -- AM-GM: c + (√d + 1)² e ≥ 2 (√d + 1) x
    have hamgm : 2 * (Real.sqrt dr + 1) * x ≤ c + (Real.sqrt dr + 1) ^ 2 * e := by
      have hsq := sq_nonneg (Real.sqrt c - (Real.sqrt dr + 1) * Real.sqrt e)
      have hc' : (Real.sqrt c) ^ 2 = c := Real.sq_sqrt hc_nn
      have he' : (Real.sqrt e) ^ 2 = e := Real.sq_sqrt he_nn
      have hxce : x ≤ Real.sqrt c * Real.sqrt e := by
        rw [← Real.sqrt_mul hc_nn]
        exact le_trans (le_abs_self x) (Real.abs_le_sqrt hdet)
      nlinarith
    have hprod : (dr + 2 * Real.sqrt dr) * (x - e) ≤ 1 := by
      have hexp : (Real.sqrt dr + 1) ^ 2 = dr + 2 * Real.sqrt dr + 1 := by nlinarith
      nlinarith
    have hden_pos : 0 < dr + 2 * Real.sqrt dr := by positivity
    have hxe : x - e ≤ 1 / (dr + 2 * Real.sqrt dr) := by
      rw [le_div_iff₀ hden_pos]
      linarith
    linarith

/-- **Universal Eq. (11) exact attainment**: for EVERY dimension `d ≥ 3`, there exists a
valid PSD, unit-trace, PPT state `eq10State d q1 q2 q3 q` achieving the exact minimum
`2 - I_{d+1}(ρ[d]) = -1 / (d + 2√d)`. -/
theorem eq11_attained (d : ℕ) [NeZero d] (hd : 3 ≤ d) :
    ∃ (q1 q2 q3 q : ℝ),
      (eq10State d q1 q2 q3 q).PosSemidef ∧
      Matrix.trace (eq10State d q1 q2 q3 q) = 1 ∧
      (partialTransposeA (eq10State d q1 q2 q3 q)).PosSemidef ∧
      2 - (1 + (1 + q1 - q2 + ((d : ℝ) - 1) * q3 - ((d : ℝ) - 3) * q) / (d : ℝ)) =
        -(1 / ((d : ℝ) + 2 * Real.sqrt (d : ℝ))) := by
  have hdr3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let dr : ℝ := (d : ℝ)
  let s : ℝ := Real.sqrt dr
  have hdr_pos : 0 < dr := by simp only [dr]; linarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdr_pos
  have hs_sq : s ^ 2 = dr := Real.sq_sqrt hdr_pos.le
  let denom : ℝ := s * (dr + 2 * s)
  have hdenom_pos : 0 < denom := by positivity
  let x : ℝ := (s + 1) / denom
  let A : ℝ := x
  let B : ℝ := 0
  let C : ℝ := (s + 1) ^ 2 / (dr * denom)
  let D : ℝ := x / dr
  let E : ℝ := 1 / (dr * denom)
  let q1 : ℝ := (A - E) * (dr ^ 2 - (dr + 1))
  let q2 : ℝ := (B - E) * ((dr + 1) * (dr - 1))
  let q3 : ℝ := (C - E) * dr
  let q : ℝ := (D - E) * dr
  have h1_ne : dr ^ 2 - (dr + 1) ≠ 0 := by simp only [dr]; nlinarith
  have h2_ne : dr + 1 ≠ 0 := by simp only [dr]; linarith
  have h3_ne : dr - 1 ≠ 0 := by simp only [dr]; linarith
  have htr : A + (dr - 1) * B + dr * C + dr * (dr - 3) * D + dr * E = 1 := by
    have hnum : (s + 1) + (s + 1) ^ 2 + (dr - 3) * (s + 1) + 1 = denom := by
      simp only [denom]
      nlinarith [hs_sq]
    simp only [A, B, C, D, E, x]
    field_simp [hdr_pos.ne', hdenom_pos.ne']
    nlinarith [hnum]
  have hE_eq : (1 - q1 / (dr ^ 2 - (dr + 1)) - q2 / (dr + 1) - q3 - (dr - 3) * q) / dr ^ 2 = E := by
    simp only [q1, q2, q3, q]
    field_simp [hdr_pos.ne', h1_ne, h2_ne, h3_ne]
    nlinarith [htr]
  have hA_eq : E + q1 / (dr ^ 2 - (dr + 1)) = A := by
    simp only [q1]; field_simp [h1_ne]; ring
  have hB_eq : E + q2 / ((dr + 1) * (dr - 1)) = B := by
    simp only [q2]; field_simp [h2_ne, h3_ne]; ring
  have hC_eq : E + q3 / dr = C := by
    simp only [q3]; field_simp [hdr_pos.ne']; ring
  have hD_eq : E + q / dr = D := by
    simp only [q]; field_simp [hdr_pos.ne']; ring
  have hstate : eq10State d q1 q2 q3 q = simplexWeightState d A B C D E := by
    have h := eq10State_eq_simplexWeightState d hd q1 q2 q3 q
    dsimp only at h
    change eq10State d q1 q2 q3 q = simplexWeightState d
      (((1 - q1 / (dr ^ 2 - (dr + 1)) - q2 / (dr + 1) - q3 - (dr - 3) * q) / dr ^ 2) + q1 / (dr ^ 2 - (dr + 1)))
      (((1 - q1 / (dr ^ 2 - (dr + 1)) - q2 / (dr + 1) - q3 - (dr - 3) * q) / dr ^ 2) + q2 / ((dr + 1) * (dr - 1)))
      (((1 - q1 / (dr ^ 2 - (dr + 1)) - q2 / (dr + 1) - q3 - (dr - 3) * q) / dr ^ 2) + q3 / dr)
      (((1 - q1 / (dr ^ 2 - (dr + 1)) - q2 / (dr + 1) - q3 - (dr - 3) * q) / dr ^ 2) + q / dr)
      ((1 - q1 / (dr ^ 2 - (dr + 1)) - q2 / (dr + 1) - q3 - (dr - 3) * q) / dr ^ 2) at h
    rw [h, hE_eq, hA_eq, hB_eq, hC_eq, hD_eq]
  have hx_nn : 0 ≤ x := by positivity
  have hC_nn : 0 ≤ C := by positivity
  have hD_nn : 0 ≤ D := by positivity
  have hE_nn : 0 ≤ E := by positivity
  refine ⟨q1, q2, q3, q, ?_, ?_, ?_, ?_⟩
  · rw [hstate, simplexWeightState_posSemidef_iff d hd]
    exact ⟨hx_nn, le_refl 0, hC_nn, fun _ => hD_nn, hE_nn⟩
  · exact eq10State_trace d hd q1 q2 q3 q
  · rw [hstate, partialTransposeA_simplexWeightState_posSemidef_iff d hd]
    refine ⟨by simp only [A, B]; linarith, hC_nn, hE_nn, ?_, ?_⟩
    · have : (A - B) ^ 2 = (dr * C) * (dr * E) := by
        simp only [A, B, C, E, x]
        field_simp [hdr_pos.ne', hdenom_pos.ne']
        ring
      exact le_of_eq this
    · intro _
      have : A - B = dr * D := by
        simp only [A, B, D, x]
        field_simp [hdr_pos.ne']
        ring
      rw [this, abs_of_nonneg (mul_nonneg hdr_pos.le hD_nn)]
  · have hform := completeMubIndex_eq10_formula d hd q1 q2 q3 q
    dsimp only at hform
    change dr * (((1 - q1 / (dr ^ 2 - (dr + 1)) - q2 / (dr + 1) - q3 - (dr - 3) * q) / dr ^ 2) + q3 / dr) +
      dr * (1 + (dr - 1) *
        ((((1 - q1 / (dr ^ 2 - (dr + 1)) - q2 / (dr + 1) - q3 - (dr - 3) * q) / dr ^ 2) + q1 / (dr ^ 2 - (dr + 1))) -
         (((1 - q1 / (dr ^ 2 - (dr + 1)) - q2 / (dr + 1) - q3 - (dr - 3) * q) / dr ^ 2) + q2 / ((dr + 1) * (dr - 1))))) / dr =
      1 + (1 + q1 - q2 + (dr - 1) * q3 - (dr - 3) * q) / dr at hform
    rw [hE_eq, hA_eq, hB_eq, hC_eq] at hform
    change 2 - (1 + (1 + q1 - q2 + (dr - 1) * q3 - (dr - 3) * q) / dr) = -(1 / (dr + 2 * s))
    rw [← hform]
    have h1 : 2 - (dr * C + dr * (1 + (dr - 1) * (A - B)) / dr) =
        1 - (dr - 1) * x - dr * C := by
      simp only [A, B]; field_simp [hdr_pos.ne']; ring
    rw [h1]
    have h2 : 1 - (dr - 1) * x - dr * C = dr * E - x := by
      have : dr * (dr - 3) * D = (dr - 3) * x := by
        simp only [D]; field_simp [hdr_pos.ne']
      have : A + (dr - 1) * B = x := by simp [A, B]
      linarith
    rw [h2]
    simp only [E, x, denom]
    field_simp [hdr_pos.ne', hs_pos.ne', (show dr + 2 * s ≠ 0 by positivity)]
    ring

/-- Verification of all six reported numerical values in Eq. (11) (`d = 3, 4, 5, 7, 8, 9`):
`-0.1547..., -0.125 (exact), -0.1056..., -0.0814..., -0.0732..., -1/15 = -0.0667... (exact)`. -/
theorem eq11_numeric_values :
    (-(155 / 1000 : ℝ) < -(1 / (3 + 2 * Real.sqrt 3)) ∧ -(1 / (3 + 2 * Real.sqrt 3)) < -(154 / 1000)) ∧
    -(1 / (4 + 2 * Real.sqrt 4)) = -(1 / 8 : ℝ) ∧
    (-(106 / 1000 : ℝ) < -(1 / (5 + 2 * Real.sqrt 5)) ∧ -(1 / (5 + 2 * Real.sqrt 5)) < -(105 / 1000)) ∧
    (-(82 / 1000 : ℝ) < -(1 / (7 + 2 * Real.sqrt 7)) ∧ -(1 / (7 + 2 * Real.sqrt 7)) < -(81 / 1000)) ∧
    (-(74 / 1000 : ℝ) < -(1 / (8 + 2 * Real.sqrt 8)) ∧ -(1 / (8 + 2 * Real.sqrt 8)) < -(73 / 1000)) ∧
    -(1 / (9 + 2 * Real.sqrt 9)) = -(1 / 15 : ℝ) := by
  have hs3_lo : (1732 / 1000 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3_hi : Real.sqrt 3 < (1733 / 1000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs5_lo : (2236 / 1000 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs5_hi : Real.sqrt 5 < (2237 / 1000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs7_lo : (2645 / 1000 : ℝ) < Real.sqrt 7 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs7_hi : Real.sqrt 7 < (2646 / 1000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs8_lo : (2828 / 1000 : ℝ) < Real.sqrt 8 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs8_hi : Real.sqrt 8 < (2829 / 1000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [neg_lt_neg_iff, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  · rw [neg_lt_neg_iff, div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  · rw [hs4]; norm_num
  · rw [neg_lt_neg_iff, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  · rw [neg_lt_neg_iff, div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  · rw [neg_lt_neg_iff, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  · rw [neg_lt_neg_iff, div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  · rw [neg_lt_neg_iff, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  · rw [neg_lt_neg_iff, div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  · rw [hs9]; norm_num

/-- **No bound entanglement in `d = 2`** (§4, Fig. 1(a)): in two-qubit Bell-diagonal states
`ρ = ∑ c_{k,l} P_{k,l}`, positivity and PPT imply `I_3 ≤ 2` under both shifted and unshifted
computational pairings. -/
theorem no_bound_entanglement_d2 (A B C : ℝ)
    (_hA : 0 ≤ A) (hB : 0 ≤ B) (_hC : 0 ≤ C) (htr : A + B + 2 * C = 1)
    (hppt : A ≤ 1 / 2) :
    2 * C + (1 + (A - B)) ≤ 2 ∧ (A + B) + (1 + (A - B)) ≤ 2 := by
  constructor <;> linarith

/-- **Sharp sub-threshold non-detection (`m ≤ d - 1`)**: for EVERY dimension `d ≥ 3`, EVERY
number of MUBs `1 ≤ m ≤ d - 1`, and EVERY PSD, unit-trace, PPT state `ρ[d]` in Eq. (10),
`I_m(ρ[d]) ≤ 1 + (m - 1) / d` (zero bound entanglement detected, both with and without the
shifted computational basis). -/
theorem no_detection_le_d_sub_one (d m : ℕ) [NeZero d] (hd : 3 ≤ d) (hm1 : 1 ≤ m) (hmd : m ≤ d - 1)
    (A B C D E : ℝ)
    (hpsd : (simplexWeightState d A B C D E).PosSemidef)
    (htr : Matrix.trace (simplexWeightState d A B C D E) = 1)
    (hppt : (partialTransposeA (simplexWeightState d A B C D E)).PosSemidef) :
    (d : ℝ) * C + ((m : ℝ) - 1) * (1 + ((d : ℝ) - 1) * (A - B)) / (d : ℝ) ≤
      1 + ((m : ℝ) - 1) / (d : ℝ) ∧
    (m : ℝ) * (1 + ((d : ℝ) - 1) * (A - B)) / (d : ℝ) ≤
      1 + ((m : ℝ) - 1) / (d : ℝ) := by
  have hdr3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hmr1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hmrd' : (m : ℝ) + 1 ≤ (d : ℝ) := by
    have : m + 1 ≤ d := by omega
    exact_mod_cast this
  set dr : ℝ := (d : ℝ)
  set mr : ℝ := (m : ℝ)
  have hdr_pos : 0 < dr := by linarith
  have hmrd : mr ≤ dr - 1 := by linarith
  rcases (simplexWeightState_posSemidef_iff d hd A B C D E).mp hpsd with
    ⟨hA, hB, hC, hD_pos, hE⟩
  rcases (partialTransposeA_simplexWeightState_posSemidef_iff d hd A B C D E).mp hppt with
    ⟨_, _, _, hdet, hD_ppt⟩
  have htr_real : A + (dr - 1) * B + dr * C + dr * (dr - 3) * D + dr * E = 1 := by
    rw [simplexWeightState_trace d hd] at htr
    exact Complex.ofReal_injective htr
  set x : ℝ := A - B
  set c : ℝ := dr * C
  set e : ℝ := dr * E
  have hc_nn : 0 ≤ c := by positivity
  have he_nn : 0 ≤ e := by positivity
  have hDterm : 0 ≤ dr * (dr - 3) * D := by
    by_cases hd4 : 4 ≤ d
    · have hD0 := hD_pos hd4
      have : 0 ≤ dr - 3 := by linarith
      positivity
    · have hd3 : d = 3 := by omega
      have : dr = 3 := by simp [dr, hd3]
      rw [this]; norm_num
  have hc_le1 : c ≤ 1 := by
    have : 0 ≤ dr - 1 := by linarith
    nlinarith
  -- Also x ≤ 1/d whenever x ≥ 0 (from AM-GM c + e ≥ 2x and (d-2)x + c + e ≤ 1)
  have hx_le : dr * x ≤ 1 := by
    by_cases hx : x ≤ 0
    · nlinarith
    · push Not at hx
      have hDbound : (dr - 3) * x ≤ dr * (dr - 3) * D := by
        by_cases hd4 : 4 ≤ d
        · have h1 : x ≤ dr * D := le_trans (le_abs_self x) (hD_ppt hd4)
          have : 0 ≤ dr - 3 := by linarith
          nlinarith
        · have hd3 : d = 3 := by omega
          have : dr = 3 := by simp [dr, hd3]
          rw [this]; norm_num
      have hnorm : (dr - 2) * x + c + e ≤ 1 := by
        have : A + (dr - 1) * B = x + dr * B := by simp only [x]; ring
        nlinarith
      have hce : 2 * x ≤ c + e := by
        have hsq := sq_nonneg (Real.sqrt c - Real.sqrt e)
        have hc' : (Real.sqrt c) ^ 2 = c := Real.sq_sqrt hc_nn
        have he' : (Real.sqrt e) ^ 2 = e := Real.sq_sqrt he_nn
        have hxce : x ≤ Real.sqrt c * Real.sqrt e := by
          rw [← Real.sqrt_mul hc_nn]
          exact le_trans (le_abs_self x) (Real.abs_le_sqrt hdet)
        nlinarith
      linarith
  constructor
  · -- Part 1: with shifted computational basis
    have hdiff : c + (mr - 1) * (1 + (dr - 1) * x) / dr - (1 + (mr - 1) / dr) =
        c - 1 + (mr - 1) * (dr - 1) * x / dr := by
      field_simp [hdr_pos.ne']
      ring
    suffices h : c - 1 + (mr - 1) * (dr - 1) * x / dr ≤ 0 by linarith
    by_cases hx : x ≤ 0
    · have : (mr - 1) * (dr - 1) * x / dr ≤ 0 := by
        have h1 : 0 ≤ (mr - 1) * (dr - 1) := by nlinarith
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1 hx) hdr_pos.le
      linarith
    · push Not at hx
      have hDbound : (dr - 3) * x ≤ dr * (dr - 3) * D := by
        by_cases hd4 : 4 ≤ d
        · have h1 : x ≤ dr * D := le_trans (le_abs_self x) (hD_ppt hd4)
          have : 0 ≤ dr - 3 := by linarith
          nlinarith
        · have hd3 : d = 3 := by omega
          have : dr = 3 := by simp [dr, hd3]
          rw [this]; norm_num
      have hnorm : c - 1 ≤ -(dr - 2) * x - e := by
        have : A + (dr - 1) * B = x + dr * B := by simp only [x]; ring
        nlinarith
      have hcoef : (mr - 1) * (dr - 1) / dr ≤ dr - 2 := by
        rw [div_le_iff₀ hdr_pos]
        nlinarith
      have hmul : (mr - 1) * (dr - 1) * x / dr ≤ (dr - 2) * x := by
        have : (mr - 1) * (dr - 1) * x / dr = ((mr - 1) * (dr - 1) / dr) * x := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right hcoef hx.le
      linarith
  · -- Part 2: without computational basis
    rw [div_le_iff₀ hdr_pos]
    have : (1 + (mr - 1) / dr) * dr = dr + mr - 1 := by field_simp [hdr_pos.ne']; ring
    rw [this]
    have hmx : mr * x ≤ 1 := by
      have h1 : mr * x ≤ dr * x ∨ x ≤ 0 := by
        by_cases hx : x ≤ 0
        · exact Or.inr hx
        · left; nlinarith
      rcases h1 with h | h
      · linarith
      · nlinarith
    nlinarith

/-- **Dimension `d = 6`, `m = 3` specialization** (§4): any three MUBs in `d = 6`
detect zero PPT-bound entanglement in the Eq. (10) magic-simplex family. -/
theorem no_detection_d6_m3 (A B C D E : ℝ)
    (hpsd : (simplexWeightState 6 A B C D E).PosSemidef)
    (htr : Matrix.trace (simplexWeightState 6 A B C D E) = 1)
    (hppt : (partialTransposeA (simplexWeightState 6 A B C D E)).PosSemidef) :
    (6 : ℝ) * C + 2 * (1 + 5 * (A - B)) / 6 ≤ 1 + 2 / 6 ∧
    3 * (1 + 5 * (A - B)) / 6 ≤ 1 + 2 / 6 := by
  have h := no_detection_le_d_sub_one 6 3 (by omega) (by omega) (by omega) A B C D E hpsd htr hppt
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-! ### Section 6: Confirmed Counterexample (`e001`) — `m = d` detects Eq. (10) PPT-bound entanglement -/

/-- Explicit 3-MUB family for Alice in dimension `d = 3`:
- `s = 0`: computational basis `|i⟩`,
- `s = 1`: Fourier basis `(1/√3) ∑_j ω^{ij} |j⟩`,
- `s = 2`: quadratic-phase Fourier basis `(1/√3) ∑_j ω^{ij + j²} |j⟩`. -/
noncomputable def qutritMubA : Fin 3 → ZMod 3 → ZMod 3 → ℂ := fun s i j =>
  match s with
  | ⟨0, _⟩ => compBasis 3 i j
  | ⟨1, _⟩ => (1 / (Real.sqrt 3 : ℂ)) * ZMod.stdAddChar (i * j)
  | ⟨2, _⟩ => (1 / (Real.sqrt 3 : ℂ)) * ZMod.stdAddChar (i * j + j * j)

/-- Explicit 3-MUB family for Bob in dimension `d = 3`:
shifted computational basis on `s = 0` and complex-conjugate bases on `s = 1, 2`. -/
noncomputable def qutritMubB : Fin 3 → ZMod 3 → ZMod 3 → ℂ := fun s =>
  if s = ⟨0, by omega⟩ then shiftedCompBasis 3 else fun i j => star (qutritMubA s i j)

private theorem qutrit_gauss_normSq (a : ZMod 3) :
    Complex.normSq (∑ j : ZMod 3, ZMod.stdAddChar (a * j + j * j)) = 3 := by
  -- Use |∑_j ω^{a j + j²}|² = ∑_{j, k} ω^{a(j-k) + j² - k²} = ∑_u ω^{a u + u²} ∑_k ω^{2 u k} = 3
  have h : (Complex.normSq (∑ j : ZMod 3, ZMod.stdAddChar (a * j + j * j)) : ℂ) = 3 := by
    rw [Complex.normSq_eq_conj_mul_self, starRingEnd_apply, star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, star_stdAddChar]
    calc
      ∑ k : ZMod 3, ∑ j : ZMod 3,
          ZMod.stdAddChar (-(a * k + k * k)) * ZMod.stdAddChar (a * j + j * j)
        = ∑ k : ZMod 3, ∑ u : ZMod 3,
            ZMod.stdAddChar (a * u + u * u) * ZMod.stdAddChar (k * (2 * u)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            refine Fintype.sum_equiv (Equiv.subRight k) _ _ fun j => ?_
            simp only [Equiv.subRight_apply]
            rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
            congr 1; ring
      _ = ∑ u : ZMod 3, ZMod.stdAddChar (a * u + u * u) *
            ∑ k : ZMod 3, ZMod.stdAddChar (k * (2 * u)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ u : ZMod 3, ZMod.stdAddChar (a * u + u * u) *
            (if (2 : ZMod 3) * u = 0 then (3 : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [AddChar.sum_mulShift (2 * u) (ZMod.isPrimitive_stdAddChar 3), ZMod.card]
            norm_cast
      _ = 3 := by
            rw [Finset.sum_eq_single (0 : ZMod 3)]
            · simp
            · intro u _ hu
              have h2u : (2 : ZMod 3) * u ≠ 0 := by
                fin_cases u <;> dsimp only at *
                · exact absurd rfl hu
                · decide
                · decide
              simp [h2u]
            · intro h; exact absurd (Finset.mem_univ _) h
  exact Complex.ofReal_injective (by simpa using h)

private theorem qutrit_gauss_neg_normSq (a : ZMod 3) :
    Complex.normSq (∑ j : ZMod 3, ZMod.stdAddChar (a * j - j * j)) = 3 := by
  have h : ∑ j : ZMod 3, ZMod.stdAddChar (a * j - j * j) =
      star (∑ j : ZMod 3, ZMod.stdAddChar ((-a) * j + j * j)) := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_stdAddChar]
    congr 1; ring
  rw [h, Complex.star_def, Complex.normSq_conj]
  exact qutrit_gauss_normSq (-a)

/-- `qutritMubA` is a valid family of 3 mutually unbiased bases in `ℂ³`. -/
theorem qutritMubA_isMubFamily : IsMubFamily 3 qutritMubA := by
  have hscale : (1 / (Real.sqrt 3 : ℂ)) * star (1 / (Real.sqrt 3 : ℂ)) = (3 : ℂ)⁻¹ := by
    simpa using inv_sqrt_mul_star 3
  have hnorm_scale : Complex.normSq (1 / (Real.sqrt 3 : ℂ)) = (3 : ℝ)⁻¹ := by
    apply Complex.ofReal_injective
    rw [Complex.normSq_eq_conj_mul_self, starRingEnd_apply, mul_comm, hscale]
    simp
  have hchar_orth : ∀ i j : ZMod 3,
      ∑ k : ZMod 3, star ((1 / (Real.sqrt 3 : ℂ)) * ZMod.stdAddChar (i * k)) *
        ((1 / (Real.sqrt 3 : ℂ)) * ZMod.stdAddChar (j * k)) =
      if i = j then 1 else 0 := by
    intro i j
    have hsum : ∑ k : ZMod 3, star ((1 / (Real.sqrt 3 : ℂ)) * ZMod.stdAddChar (i * k)) *
          ((1 / (Real.sqrt 3 : ℂ)) * ZMod.stdAddChar (j * k)) =
        (3 : ℂ)⁻¹ * ∑ k : ZMod 3, ZMod.stdAddChar (k * (j - i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [star_mul, star_stdAddChar]
      calc
        ZMod.stdAddChar (-(i * k)) * star (1 / (Real.sqrt 3 : ℂ)) *
            (1 / (Real.sqrt 3 : ℂ) * ZMod.stdAddChar (j * k))
          = ((1 / (Real.sqrt 3 : ℂ)) * star (1 / (Real.sqrt 3 : ℂ))) *
              (ZMod.stdAddChar (-(i * k)) * ZMod.stdAddChar (j * k)) := by ring
        _ = (3 : ℂ)⁻¹ * ZMod.stdAddChar (k * (j - i)) := by
              rw [hscale, ← AddChar.map_add_eq_mul]; congr 2; ring
    rw [hsum, AddChar.sum_mulShift (j - i) (ZMod.isPrimitive_stdAddChar 3), ZMod.card]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : j - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
      simp [hij, hne]
  constructor
  · intro s
    fin_cases s
    · intro i j
      simp only [qutritMubA, compBasis]
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j <;> simp [hij, eq_comm]
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · exact hchar_orth
    · intro i j
      have hphase : ∀ k : ZMod 3,
          star ((1 / (Real.sqrt 3 : ℂ)) * ZMod.stdAddChar (i * k + k * k)) *
            ((1 / (Real.sqrt 3 : ℂ)) * ZMod.stdAddChar (j * k + k * k)) =
          star ((1 / (Real.sqrt 3 : ℂ)) * ZMod.stdAddChar (i * k)) *
            ((1 / (Real.sqrt 3 : ℂ)) * ZMod.stdAddChar (j * k)) := by
        intro k
        simp only [star_mul, star_stdAddChar]
        calc
          ZMod.stdAddChar (-(i * k + k * k)) * star (1 / (Real.sqrt 3 : ℂ)) *
              (1 / (Real.sqrt 3 : ℂ) * ZMod.stdAddChar (j * k + k * k))
            = (star (1 / (Real.sqrt 3 : ℂ)) * (1 / (Real.sqrt 3 : ℂ))) *
                (ZMod.stdAddChar (-(i * k + k * k)) * ZMod.stdAddChar (j * k + k * k)) := by ring
          _ = (star (1 / (Real.sqrt 3 : ℂ)) * (1 / (Real.sqrt 3 : ℂ))) *
                (ZMod.stdAddChar (-(i * k)) * ZMod.stdAddChar (j * k)) := by
                rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 2; ring
          _ = _ := by ring
      simpa only [qutritMubA, hphase] using hchar_orth i j
  · intro s t hst i j
    rw [ZMod.card]
    have hcomp_inner : ∀ (u : ZMod 3 → ℂ) (a : ZMod 3),
        ∑ k : ZMod 3, star (compBasis 3 a k) * u k = u a := by
      intro u a
      rw [Finset.sum_eq_single a]
      · simp [compBasis]
      · intro k _ hk; simp [compBasis, Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcomp_inner' : ∀ (u : ZMod 3 → ℂ) (a : ZMod 3),
        ∑ k : ZMod 3, star (u k) * compBasis 3 a k = star (u a) := by
      intro u a
      rw [Finset.sum_eq_single a]
      · simp [compBasis]
      · intro k _ hk; simp [compBasis, Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hchar_norm : ∀ a : ZMod 3, Complex.normSq (ZMod.stdAddChar a) = 1 := by
      intro a
      rw [Complex.normSq_eq_norm_sq, ZMod.stdAddChar_apply, Circle.norm_coe]
      norm_num
    fin_cases s <;> fin_cases t
    · exact absurd rfl hst
    · simp only [qutritMubA, hcomp_inner, map_mul, hnorm_scale, hchar_norm, mul_one]; norm_num
    · simp only [qutritMubA, hcomp_inner, map_mul, hnorm_scale, hchar_norm, mul_one]; norm_num
    · simp only [qutritMubA]
      rw [hcomp_inner', Complex.star_def, Complex.normSq_conj, map_mul, hnorm_scale, hchar_norm,
        mul_one]
      norm_num
    · exact absurd rfl hst
    · -- s = 1, t = 2: (1/3) * ∑_k ω^{(j - i)k + k²}
      have hsum : ∑ k : ZMod 3,
          star ((1 / (Real.sqrt 3 : ℂ)) * ZMod.stdAddChar (i * k)) *
            ((1 / (Real.sqrt 3 : ℂ)) * ZMod.stdAddChar (j * k + k * k)) =
          (3 : ℂ)⁻¹ * ∑ k : ZMod 3, ZMod.stdAddChar ((j - i) * k + k * k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [star_mul, star_stdAddChar]
        calc
          ZMod.stdAddChar (-(i * k)) * star (1 / (Real.sqrt 3 : ℂ)) *
              (1 / (Real.sqrt 3 : ℂ) * ZMod.stdAddChar (j * k + k * k))
            = ((1 / (Real.sqrt 3 : ℂ)) * star (1 / (Real.sqrt 3 : ℂ))) *
                (ZMod.stdAddChar (-(i * k)) * ZMod.stdAddChar (j * k + k * k)) := by ring
          _ = (3 : ℂ)⁻¹ * ZMod.stdAddChar ((j - i) * k + k * k) := by
                rw [hscale, ← AddChar.map_add_eq_mul]; congr 2; ring
      change Complex.normSq (∑ k : ZMod 3,
          star ((1 / (Real.sqrt 3 : ℂ)) * ZMod.stdAddChar (i * k)) *
            ((1 / (Real.sqrt 3 : ℂ)) * ZMod.stdAddChar (j * k + k * k))) = _
      rw [hsum, map_mul, qutrit_gauss_normSq (j - i)]
      have : Complex.normSq ((3 : ℂ)⁻¹) = (9 : ℝ)⁻¹ := by
        rw [show (3 : ℂ)⁻¹ = ((3⁻¹ : ℝ) : ℂ) by simp, Complex.normSq_ofReal]; norm_num
      rw [this]; norm_num
    · simp only [qutritMubA]
      rw [hcomp_inner', Complex.star_def, Complex.normSq_conj, map_mul, hnorm_scale, hchar_norm,
        mul_one]
      norm_num
    · -- s = 2, t = 1: (1/3) * ∑_k ω^{(j - i)k - k²}
      have hsum : ∑ k : ZMod 3,
          star ((1 / (Real.sqrt 3 : ℂ)) * ZMod.stdAddChar (i * k + k * k)) *
            ((1 / (Real.sqrt 3 : ℂ)) * ZMod.stdAddChar (j * k)) =
          (3 : ℂ)⁻¹ * ∑ k : ZMod 3, ZMod.stdAddChar ((j - i) * k - k * k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [star_mul, star_stdAddChar]
        calc
          ZMod.stdAddChar (-(i * k + k * k)) * star (1 / (Real.sqrt 3 : ℂ)) *
              (1 / (Real.sqrt 3 : ℂ) * ZMod.stdAddChar (j * k))
            = ((1 / (Real.sqrt 3 : ℂ)) * star (1 / (Real.sqrt 3 : ℂ))) *
                (ZMod.stdAddChar (-(i * k + k * k)) * ZMod.stdAddChar (j * k)) := by ring
          _ = (3 : ℂ)⁻¹ * ZMod.stdAddChar ((j - i) * k - k * k) := by
                rw [hscale, ← AddChar.map_add_eq_mul]; congr 2; ring
      change Complex.normSq (∑ k : ZMod 3,
          star ((1 / (Real.sqrt 3 : ℂ)) * ZMod.stdAddChar (i * k + k * k)) *
            ((1 / (Real.sqrt 3 : ℂ)) * ZMod.stdAddChar (j * k))) = _
      rw [hsum, map_mul, qutrit_gauss_neg_normSq (j - i)]
      have : Complex.normSq ((3 : ℂ)⁻¹) = (9 : ℝ)⁻¹ := by
        rw [show (3 : ℂ)⁻¹ = ((3⁻¹ : ℝ) : ℂ) by simp, Complex.normSq_ofReal]; norm_num
      rw [this]; norm_num
    · exact absurd rfl hst

/-- `qutritMubB` is also a valid family of 3 mutually unbiased bases in `ℂ³`. -/
theorem qutritMubB_isMubFamily : IsMubFamily 3 qutritMubB := by
  have hA := qutritMubA_isMubFamily
  have hshifted_eq : ∀ i j : ZMod 3, shiftedCompBasis 3 i j = star (compBasis 3 (i - 1) j) := by
    intro i j
    simp only [shiftedCompBasis, compBasis]
    by_cases h : j = i - 1
    · simp [h]
    · have h' : i - 1 ≠ j := fun heq => h heq.symm
      simp [h, h']
  constructor
  · intro s i j
    by_cases hs : s = ⟨0, by omega⟩
    · subst hs
      simp only [qutritMubB, ite_true, hshifted_eq, star_star]
      have h1 := congrArg star (hA.1 ⟨0, by omega⟩ (i - 1) (j - 1))
      simp only [qutritMubA, star_sum, star_mul, star_star] at h1
      have h2 : ∑ k : ZMod 3, compBasis 3 (i - 1) k * star (compBasis 3 (j - 1) k) =
          if i = j then 1 else 0 := by
        have : (i - 1 = j - 1) ↔ (i = j) := sub_left_inj
        simpa only [mul_comm, this, apply_ite star, star_one, star_zero] using h1
      exact h2
    · simp only [qutritMubB, hs, ite_false, star_star]
      have h1 := congrArg star (hA.1 s i j)
      simp only [star_sum, star_mul, star_star] at h1
      simpa only [mul_comm, apply_ite star, star_one, star_zero] using h1
  · intro s t hst i j
    have hconj : ∀ (f g : ZMod 3 → ℂ),
        Complex.normSq (∑ k : ZMod 3, star (star (f k)) * star (g k)) =
        Complex.normSq (∑ k : ZMod 3, star (f k) * g k) := by
      intro f g
      have : ∑ k : ZMod 3, star (star (f k)) * star (g k) =
          star (∑ k : ZMod 3, star (f k) * g k) := by
        simp [star_sum, star_mul, mul_comm]
      rw [this, Complex.star_def, Complex.normSq_conj]
    by_cases hs : s = ⟨0, by omega⟩
    · subst hs
      have ht : t ≠ ⟨0, by omega⟩ := hst.symm
      simp only [qutritMubB, ite_true, ht, ite_false, hshifted_eq]
      rw [hconj (compBasis 3 (i - 1)) (qutritMubA t j)]
      exact hA.2 ⟨0, by omega⟩ t hst (i - 1) j
    · by_cases ht : t = ⟨0, by omega⟩
      · subst ht
        simp only [qutritMubB, hs, ite_true, ite_false, hshifted_eq]
        rw [hconj (qutritMubA s i) (compBasis 3 (j - 1))]
        exact hA.2 s ⟨0, by omega⟩ hst i (j - 1)
      · simp only [qutritMubB, hs, ht, ite_false]
        rw [hconj (qutritMubA s i) (qutritMubA t j)]
        exact hA.2 s t hst i j

/-- Explicit rational Eq. (10) qutrit counterexample state (`d = 3`):
`q₁ = 85/129`, `q₂ = -8/129`, `q₃ = 35/43`, `q = 0`
(spectral weights `A = 6/43`, `B = 0`, `C = 12/43`, `E = 1/129`). -/
noncomputable def qutritCounterexampleState :
    Matrix (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) ℂ :=
  eq10State 3 (85 / 129) (-8 / 129) (35 / 43) 0

private theorem qutritCounterexampleState_eq_simplex :
    qutritCounterexampleState =
      simplexWeightState 3 (6 / 43) 0 (12 / 43) (1 / 129) (1 / 129) := by
  unfold qutritCounterexampleState
  rw [eq10State_eq_simplexWeightState 3 (by omega)]
  norm_num

/-- **Confirmed Counterexample (`e001`)**: in dimension `d = 3`, the explicit Eq. (10) state
`qutritCounterexampleState` is PSD, unit-trace, and PPT, yet ONLY `m = 3 < 4 = d + 1` MUBs
(`qutritMubA`, `qutritMubB`) achieve `I_3 = 218/129 > 5/3 = 1 + (3 - 1)/3`, proving it is
PPT-bound entangled and directly refuting the §4 claim that complete `m = d + 1` MUBs are
required to detect Eq. (10) PPT-bound entanglement. -/
theorem counterexample_qutrit_m3 :
    qutritCounterexampleState.PosSemidef ∧
    Matrix.trace qutritCounterexampleState = 1 ∧
    (partialTransposeA qutritCounterexampleState).PosSemidef ∧
    mubIndex qutritMubA qutritMubB qutritCounterexampleState = 218 / 129 ∧
    1 + ((3 : ℝ) - 1) / 3 < mubIndex qutritMubA qutritMubB qutritCounterexampleState ∧
    ¬ IsSeparable qutritCounterexampleState := by
  have hstate := qutritCounterexampleState_eq_simplex
  have hpsd : qutritCounterexampleState.PosSemidef := by
    rw [hstate, simplexWeightState_posSemidef_iff 3 (by omega)]
    norm_num
  have htr : Matrix.trace qutritCounterexampleState = 1 :=
    eq10State_trace 3 (by omega) (85 / 129) (-8 / 129) (35 / 43) 0
  have hppt : (partialTransposeA qutritCounterexampleState).PosSemidef := by
    rw [hstate, partialTransposeA_simplexWeightState_posSemidef_iff 3 (by omega)]
    norm_num
  have hI3 : mubIndex qutritMubA qutritMubB qutritCounterexampleState = 218 / 129 := by
    rw [hstate]
    have htr' : (6 / 43 : ℝ) + ((3 : ℕ) - 1) * 0 + (3 : ℕ) * (12 / 43) +
        (3 : ℕ) * ((3 : ℕ) - 3) * (1 / 129) + (3 : ℕ) * (1 / 129) = 1 := by norm_num
    have h := mubIndex_simplexWeightState 3 3 (by omega) (by omega)
      (6 / 43) 0 (12 / 43) (1 / 129) (1 / 129) htr' qutritMubA_isMubFamily rfl
    dsimp only at h
    change mubIndex qutritMubA
      (fun s => if s = ⟨0, by omega⟩ then shiftedCompBasis 3 else fun i j => star (qutritMubA s i j))
      (simplexWeightState 3 (6 / 43) 0 (12 / 43) (1 / 129) (1 / 129)) = _
    rw [h]
    norm_num
  have hviol : 1 + ((3 : ℝ) - 1) / 3 < mubIndex qutritMubA qutritMubB qutritCounterexampleState := by
    rw [hI3]; norm_num
  have hnotsep : ¬ IsSeparable qutritCounterexampleState := by
    intro hsep
    have hle := mubIndex_le_of_separable qutritMubA_isMubFamily qutritMubB_isMubFamily hsep
    rw [ZMod.card] at hle
    norm_num at hle
    linarith
  exact ⟨hpsd, htr, hppt, hI3, hviol, hnotsep⟩

/-- **Universal `m = d` counterexample for every dimension `d ≥ 3`**: in every dimension
`d ≥ 3`, there exist explicit Eq. (10) parameters `(q₁, q₂, q₃, q)` giving a PSD,
unit-trace, PPT state whose `m = d` MUB correlation sum strictly exceeds the separability
bound `1 + (d - 1) / d` by `1 / (6 d²)`. -/
theorem counterexample_m_eq_d_all_dims (d : ℕ) [NeZero d] (hd : 3 ≤ d) :
    ∃ (A B C D E : ℝ),
      (simplexWeightState d A B C D E).PosSemidef ∧
      Matrix.trace (simplexWeightState d A B C D E) = 1 ∧
      (partialTransposeA (simplexWeightState d A B C D E)).PosSemidef ∧
      (d : ℝ) * C + ((d : ℝ) - 1) * (1 + ((d : ℝ) - 1) * (A - B)) / (d : ℝ) =
        1 + ((d : ℝ) - 1) / (d : ℝ) + 1 / (6 * (d : ℝ) ^ 2) ∧
      1 + ((d : ℝ) - 1) / (d : ℝ) <
        (d : ℝ) * C + ((d : ℝ) - 1) * (1 + ((d : ℝ) - 1) * (A - B)) / (d : ℝ) := by
  have hdr3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let dr : ℝ := (d : ℝ)
  have hdr_pos : 0 < dr := by simp only [dr]; linarith
  let A : ℝ := 1 / (3 * dr)
  let B : ℝ := 0
  let E : ℝ := 1 / (6 * dr ^ 3)
  let D : ℝ := 1 / (3 * dr ^ 2)
  let C : ℝ := (4 * dr ^ 2 + 4 * dr - 1) / (6 * dr ^ 3)
  have hC_pos : 0 < C := by
    have hnum : 0 < 4 * dr ^ 2 + 4 * dr - 1 := by simp only [dr]; nlinarith
    positivity
  have hA_nn : 0 ≤ A := by positivity
  have hD_nn : 0 ≤ D := by positivity
  have hE_nn : 0 ≤ E := by positivity
  refine ⟨A, B, C, D, E, ?_, ?_, ?_, ?_, ?_⟩
  · rw [simplexWeightState_posSemidef_iff d hd]
    exact ⟨hA_nn, le_refl 0, hC_pos.le, fun _ => hD_nn, hE_nn⟩
  · rw [simplexWeightState_trace d hd]
    apply congrArg Complex.ofReal
    simp only [A, B, C, D, E]
    field_simp [hdr_pos.ne']
    ring
  · rw [partialTransposeA_simplexWeightState_posSemidef_iff d hd]
    refine ⟨by simp only [A, B]; linarith, hC_pos.le, hE_nn, ?_, ?_⟩
    · simp only [A, B, C, E]
      have hdiff : (dr * ((4 * dr ^ 2 + 4 * dr - 1) / (6 * dr ^ 3))) * (dr * (1 / (6 * dr ^ 3))) -
          (1 / (3 * dr) - 0) ^ 2 = (4 * dr - 1) / (36 * dr ^ 4) := by
        field_simp [hdr_pos.ne']
        ring
      have hpos : 0 < (4 * dr - 1) / (36 * dr ^ 4) := by
        have : 0 < 4 * dr - 1 := by simp only [dr]; linarith
        positivity
      linarith
    · intro _
      simp only [A, B, D]
      have : 1 / (3 * dr) - 0 = dr * (1 / (3 * dr ^ 2)) := by
        field_simp [hdr_pos.ne']
        ring
      rw [this, abs_of_nonneg (mul_nonneg hdr_pos.le hD_nn)]
  · simp only [A, B, C]
    field_simp [hdr_pos.ne']
    ring
  · have : 0 < 1 / (6 * dr ^ 2) := by positivity
    have heq : dr * C + (dr - 1) * (1 + (dr - 1) * (A - B)) / dr =
        1 + (dr - 1) / dr + 1 / (6 * dr ^ 2) := by
      simp only [A, B, C]
      field_simp [hdr_pos.ne']
      ring
    linarith

end QatlibQuantumEntanglement.Papers.MubBound13
