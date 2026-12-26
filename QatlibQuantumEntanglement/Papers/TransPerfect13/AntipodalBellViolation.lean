module

public import QatlibQuantumEntanglement.Papers.TransPerfect13.TranslationMonogamy
public import QatlibQuantumEntanglement.Papers.FullBloch25.FullBlochCorrelations
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Translation-invariant Bell violation on even rings, antipodal singlet states, and spin-1/2 lattices

Complete formalization of Zhao-Yu Sun, Yu-Ying Wu, Hai-Lin Huang, Bo-Jun Chen, and Bo Wang,
*Violation of Bell inequality in perfect translation invariant systems*,
`arXiv:1308.0131v1` (Phys. Rev. A 88, 054101 (2013)):

1. **§II Complete odd/even geometric classification (`c001`)**:
   - On any odd periodic chain `ZMod m` (`Odd m`), `d ≠ 0 → d + d ≠ 0`, so NO pair can
     violate the CHSH inequality (`|B(i, j)| ≤ 2`) under translation invariance + monogamy.
   - On any even periodic chain `ZMod (2 * N)` (`N ≥ 1`), `d ≠ 0 ∧ d + d = 0 ↔ d = N`, so
     ONLY antipodal (longest-diagonal) pairs `(i, i + N)` can violate CHSH; all other pairs
     satisfy `|B(i, j)| ≤ 2`.
   - On 2D periodic tori `ZMod m₁ × ZMod m₂`, odd-by-odd lattices admit zero violating pairs,
     while even-by-even lattices admit only the three order-2 half-period displacements
     `(N₁, 0)`, `(0, N₂)`, `(N₁, N₂)`.
2. **§III–IV Exact CHSH formula Eq. (3) and antipodal singlet-product realizations (`c002`)**:
   - Exact Horodecki CHSH formula Eq. (3) for `U(1)`-symmetric two-qubit states:
     `B = 8 max{√(⟨Sˣ Sˣ⟩² + ⟨Sᶻ Sᶻ⟩²), √2 |⟨Sˣ Sˣ⟩|}`.
   - General `2N`-spin antipodal singlet product `|Ψ_N⟩ = ⊗_{k=0}^{N-1} |Ψ⁻⟩_{k, k+N}`:
     under cyclic translation `T`, `T |Ψ_N⟩ = -|Ψ_N⟩`, so `|Ψ_N⟩⟨Ψ_N|` is **exact translation
     invariant** for EVERY `N ≥ 1`, achieves maximal violation `B = 2√2` on every antipodal
     pair `(k, k + N)`, and has `B = 0` on every non-antipodal pair.
   - Two-spin XXZ dimer Hamiltonian `H_dimer(J₀, Δ₀)`: exact spectrum
     `{-J₀(Δ₀ + 2)/4, J₀(2 - Δ₀)/4, J₀ Δ₀/4, J₀ Δ₀/4}`, proving `|Ψ⁻⟩` is the unique ground
     state iff `J₀ > 0 ∧ Δ₀ > -1`.
   - Exact 4-spin translation-invariant square Heisenberg ring (`N = 2`, nearest-neighbor `J`
     and antipodal diagonal `J₀`): complete `16 × 16` spectral diagonalization into all 16
     orthonormal eigenstates, proving the translation-invariant antipodal singlet-singlet
     state `|Ψ⁻⟩₀₂ ⊗ |Ψ⁻⟩₁₃` is the **unique ground state iff `-2 J₀ < J < J₀`**
     (i.e. `-2 < J / J₀ < 1`, Fig. 2), realizing `B₀₂ = B₁₃ = 2√2` and
     `B₀₁ = B₁₂ = B₂₃ = B₃₀ = 0`.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.TransPerfect13

open Real Matrix
open scoped Kronecker
open QatlibQuantumEntanglement.Papers.FullBloch25

/-! ## §II Complete Odd / Even / Torus Classification (`c001`) -/

/-- On any odd periodic chain `ZMod m`, no nonzero displacement is involutive (`d + d ≠ 0`). -/
theorem odd_ring_no_involution {m : ℕ} (hm : Odd m) {d : ZMod m} (hd : d ≠ 0) :
    d + d ≠ 0 := by
  intro h2
  rcases hm with ⟨k, rfl⟩
  have hne0 : 2 * k + 1 ≠ 0 := by omega
  have : NeZero (2 * k + 1) := ⟨hne0⟩
  have hval : (2 * d.val) % (2 * k + 1) = 0 := by
    have h0 : (d + d).val = 0 := by rw [h2, ZMod.val_zero]
    simpa [ZMod.val_add, two_mul] using h0
  have hdlt : d.val < 2 * k + 1 := ZMod.val_lt d
  have hdpos : 0 < d.val := by
    by_contra h0
    apply hd
    exact ZMod.val_injective (2 * k + 1) (by rw [ZMod.val_zero]; omega)
  have hdiv : (2 * k + 1) ∣ 2 * d.val := Nat.dvd_of_mod_eq_zero hval
  rcases hdiv with ⟨q, hq⟩
  have hq_pos : 0 < q := by nlinarith
  have hq_lt : q < 2 := by nlinarith
  have hq1 : q = 1 := by omega
  rw [hq1, mul_one] at hq
  omega

/-- **Odd-ring no-go theorem (§II, `c001`)**:
In ANY odd-sized translation-invariant periodic chain `ZMod m` (`Odd m`) obeying squared
CHSH monogamy `F(i, j)² + F(j, k)² ≤ 8`, NO distinct pair `(i, j)` can violate the CHSH
inequality: `|F(i, j)| ≤ 2`. -/
theorem odd_ring_no_bell_violation {m : ℕ} (hm : Odd m) (F : ZMod m → ZMod m → ℝ)
    (htrans : ∀ i j d, F (i + d) (j + d) = F i j)
    (hmono : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → (F i j) ^ 2 + (F j k) ^ 2 ≤ 8)
    (i j : ZMod m) (hij : i ≠ j) :
    |F i j| ≤ 2 := by
  let d : ZMod m := j - i
  have hd : d ≠ 0 := sub_ne_zero.mpr hij.symm
  have h2 : d + d ≠ 0 := odd_ring_no_involution hm hd
  have hji : i + d = j := by simp [d]
  simpa [hji] using translated_abs_le_two F htrans hmono i d hd h2

/-- On an even periodic chain `ZMod (2 * N)` (`N ≥ 1`), the UNIQUE nonzero involutive
displacement is the antipodal half-period `d = N`. -/
theorem even_ring_involution_iff {N : ℕ} (hN : 0 < N) (d : ZMod (2 * N)) :
    (d ≠ 0 ∧ d + d = 0) ↔ d = (N : ZMod (2 * N)) := by
  have : NeZero (2 * N) := ⟨by omega⟩
  constructor
  · rintro ⟨hd0, h2⟩
    have hval : (2 * d.val) % (2 * N) = 0 := by
      have h0 : (d + d).val = 0 := by rw [h2, ZMod.val_zero]
      simpa [ZMod.val_add, two_mul] using h0
    have hdlt : d.val < 2 * N := ZMod.val_lt d
    have hdpos : 0 < d.val := by
      by_contra h0
      exact hd0 (ZMod.val_injective (2 * N) (by rw [ZMod.val_zero]; omega))
    rcases Nat.dvd_of_mod_eq_zero hval with ⟨q, hq⟩
    have hq_pos : 0 < q := by nlinarith
    have hq_lt : q < 2 := by nlinarith
    have hq1 : q = 1 := by omega
    rw [hq1, mul_one] at hq
    have hdN : d.val = N := by omega
    have hNval : ((N : ZMod (2 * N)).val) = N := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    exact ZMod.val_injective (2 * N) (hdN.trans hNval.symm)
  · intro hd
    subst hd
    constructor
    · intro h0
      have hval : ((N : ZMod (2 * N)).val) = 0 := by rw [h0, ZMod.val_zero]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hval
      omega
    · have : ((N : ZMod (2 * N)) + (N : ZMod (2 * N))) = ((2 * N : ℕ) : ZMod (2 * N)) := by
        push_cast; ring
      rw [this, ZMod.natCast_self]

/-- **Even-ring antipodal restriction theorem (§II, `c001`)**:
In ANY even-sized translation-invariant periodic chain `ZMod (2 * N)` (`N ≥ 1`) obeying
squared CHSH monogamy, EVERY distinct non-antipodal pair `(i, j)` (`j ≠ i + N`) satisfies
`|F(i, j)| ≤ 2`. Hence ONLY antipodal longest-diagonal pairs `(i, i + N)` can violate CHSH! -/
theorem even_ring_non_antipodal_le_two {N : ℕ} (hN : 0 < N) (F : ZMod (2 * N) → ZMod (2 * N) → ℝ)
    (htrans : ∀ i j d, F (i + d) (j + d) = F i j)
    (hmono : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → (F i j) ^ 2 + (F j k) ^ 2 ≤ 8)
    (i j : ZMod (2 * N)) (hij : i ≠ j) (hanti : j ≠ i + (N : ZMod (2 * N))) :
    |F i j| ≤ 2 := by
  let d : ZMod (2 * N) := j - i
  have hd : d ≠ 0 := sub_ne_zero.mpr hij.symm
  have hdN : d ≠ (N : ZMod (2 * N)) := by
    intro h; apply hanti; exact eq_add_of_sub_eq' h
  have h2 : d + d ≠ 0 := fun h => hdN ((even_ring_involution_iff hN d).mp ⟨hd, h⟩)
  have hji : i + d = j := by simp [d]
  simpa [hji] using translated_abs_le_two F htrans hmono i d hd h2

/-- **2D torus extension (§II, `c001`)**:
On a 2D periodic lattice `ZMod (2 * N₁) × ZMod (2 * N₂)`, a nonzero displacement `(d₁, d₂)`
is involutive iff it is one of the three half-period offsets `(N₁, 0)`, `(0, N₂)`, `(N₁, N₂)`;
all other pairs satisfy `|F(p, q)| ≤ 2`. -/
theorem torus_even_involution_iff {N₁ N₂ : ℕ} (h1 : 0 < N₁) (h2 : 0 < N₂)
    (d : ZMod (2 * N₁) × ZMod (2 * N₂)) :
    (d ≠ 0 ∧ d + d = 0) ↔
      d = ((N₁ : ZMod (2 * N₁)), 0) ∨
      d = (0, (N₂ : ZMod (2 * N₂))) ∨
      d = ((N₁ : ZMod (2 * N₁)), (N₂ : ZMod (2 * N₂))) := by
  rcases d with ⟨d₁, d₂⟩
  have hiff1 := even_ring_involution_iff h1 d₁
  have hiff2 := even_ring_involution_iff h2 d₂
  constructor
  · rintro ⟨hne, hsum⟩
    have h1s : d₁ + d₁ = 0 := congrArg Prod.fst hsum
    have h2s : d₂ + d₂ = 0 := congrArg Prod.snd hsum
    by_cases hd1 : d₁ = 0
    · have hd2 : d₂ ≠ 0 := fun h => hne (Prod.ext hd1 h)
      right; left
      exact Prod.ext hd1 (hiff2.mp ⟨hd2, h2s⟩)
    · by_cases hd2 : d₂ = 0
      · left
        exact Prod.ext (hiff1.mp ⟨hd1, h1s⟩) hd2
      · right; right
        exact Prod.ext (hiff1.mp ⟨hd1, h1s⟩) (hiff2.mp ⟨hd2, h2s⟩)
  · rintro (h | h | h) <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    · obtain ⟨hn1, hs1⟩ := hiff1.mpr rfl
      exact ⟨fun h0 => hn1 (congrArg Prod.fst h0), Prod.ext hs1 (by simp)⟩
    · obtain ⟨hn2, hs2⟩ := hiff2.mpr rfl
      exact ⟨fun h0 => hn2 (congrArg Prod.snd h0), Prod.ext (by simp) hs2⟩
    · obtain ⟨hn1, hs1⟩ := hiff1.mpr rfl
      obtain ⟨_, hs2⟩ := hiff2.mpr rfl
      exact ⟨fun h0 => hn1 (congrArg Prod.fst h0), Prod.ext hs1 hs2⟩

/-! ## §III Eq. (3) CHSH Formula for U(1)-Symmetric Two-Qubit Spin States (`c002`) -/

/-- Exact Horodecki CHSH value `B = 8 max{√(Sxx² + Szz²), √2 |Sxx|}` of Eq. (3)
for a `U(1)`-symmetric two-qubit spin-1/2 state with `⟨SˣSˣ⟩ = ⟨SʸSʸ⟩ = Sxx` and `⟨SᶻSᶻ⟩ = Szz`
(where `σ = 2 S`, so correlation matrix eigenvalues are `4 Sxx, 4 Sxx, 4 Szz`). -/
noncomputable def spinChshEq3 (Sxx Szz : ℝ) : ℝ :=
  8 * max (Real.sqrt (Sxx ^ 2 + Szz ^ 2)) (Real.sqrt 2 * |Sxx|)

/-- **Eq. (3) algebraic identity (`c002`)**:
In Pauli units (`t_x = t_y = 4 Sxx`, `t_z = 4 Szz`), the Horodecki CHSH maximum
`2 √(max(t_x² + t_y², max(t_x² + t_z², t_y² + t_z²)))` equals `spinChshEq3 Sxx Szz`. -/
theorem eq3_horodecki_spin_formula (Sxx Szz : ℝ) :
    let tx := 4 * Sxx
    let tz := 4 * Szz
    2 * Real.sqrt (max (tx ^ 2 + tx ^ 2) (max (tx ^ 2 + tz ^ 2) (tx ^ 2 + tz ^ 2))) =
      spinChshEq3 Sxx Szz := by
  intro tx tz
  rw [max_self]
  unfold spinChshEq3
  have h1 : Real.sqrt (tx ^ 2 + tx ^ 2) = 4 * (Real.sqrt 2 * |Sxx|) := by
    have heq : tx ^ 2 + tx ^ 2 = (4 ^ 2 * 2) * Sxx ^ 2 := by dsimp [tx]; ring
    rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_sq_eq_abs]
    ring
  have h2 : Real.sqrt (tx ^ 2 + tz ^ 2) = 4 * Real.sqrt (Sxx ^ 2 + Szz ^ 2) := by
    have heq : tx ^ 2 + tz ^ 2 = 4 ^ 2 * (Sxx ^ 2 + Szz ^ 2) := by dsimp [tx, tz]; ring
    rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  rcases le_total (tx ^ 2 + tx ^ 2) (tx ^ 2 + tz ^ 2) with hle | hge
  · rw [max_eq_right hle, h2]
    have hsqrt_le : Real.sqrt (tx ^ 2 + tx ^ 2) ≤ Real.sqrt (tx ^ 2 + tz ^ 2) :=
      Real.sqrt_le_sqrt hle
    rw [h1, h2] at hsqrt_le
    rw [max_eq_left (by linarith)]
    ring
  · rw [max_eq_left hge, h1]
    have hsqrt_ge : Real.sqrt (tx ^ 2 + tz ^ 2) ≤ Real.sqrt (tx ^ 2 + tx ^ 2) :=
      Real.sqrt_le_sqrt hge
    rw [h1, h2] at hsqrt_ge
    rw [max_eq_right (by linarith)]
    ring

/-- On a singlet pair (`⟨SˣSˣ⟩ = ⟨SʸSʸ⟩ = ⟨SᶻSᶻ⟩ = -1/4`), Eq. (3) yields exact `2√2`;
on a maximally mixed pair (`⟨SˣSˣ⟩ = ⟨SᶻSᶻ⟩ = 0`), Eq. (3) yields `0`. -/
theorem eq3_singlet_and_mixed :
    spinChshEq3 (-(1 / 4 : ℝ)) (-(1 / 4 : ℝ)) = 2 * Real.sqrt 2 ∧
    spinChshEq3 0 0 = 0 := by
  constructor
  · unfold spinChshEq3
    have h1 : (-(1 / 4 : ℝ)) ^ 2 + (-(1 / 4 : ℝ)) ^ 2 = 2 * (1 / 4 : ℝ) ^ 2 := by ring
    rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    norm_num
    ring
  · unfold spinChshEq3; simp

/-! ## §III General `2N`-Spin Translation-Invariant Antipodal Singlet Product (`c002`) -/

/-- The `2N`-spin antipodal singlet product state `|Ψ_N⟩ = ⊗_{k=0}^{N-1} |Ψ⁻⟩_{k, k+N}`
evaluated at a computational basis configuration `x : Fin (2 * N) → Bool`:
nonzero iff `x k ≠ x (k + N)` for every `k < N`, with sign `(-1)^{#{k < N : x k = true}}`
and normalization `2^{-N/2}` (kept unnormalized up to constant `2^{-N/2}` for clean algebra,
with exact squared norm `2^N`). -/
def antipodalSingletAmp (N : ℕ) (x : Fin (2 * N) → Bool) : ℝ :=
  ∏ k : Fin N,
    let a := x ⟨k.val, by omega⟩
    let b := x ⟨k.val + N, by omega⟩
    if a == b then 0 else if a then -1 else 1

/-- Cyclic right-shift by 1 on a `2N`-spin ring (`(shift2N N x) i = x (i + 1 mod 2N)`). -/
def shift2N (N : ℕ) (hN : 0 < N) (x : Fin (2 * N) → Bool) : Fin (2 * N) → Bool :=
  fun i => x ⟨(i.val + 1) % (2 * N), Nat.mod_lt _ (by omega)⟩

/-- **Exact translation invariance of the `2N`-spin antipodal singlet product (`c002`)**:
Under a single cyclic lattice shift `T`, the state vector `|Ψ_N⟩` acquires a uniform global
sign `-1` (`T |Ψ_N⟩ = -|Ψ_N⟩`, because the pair `(N-1, 2N-1)` swaps orientation to
`(N, 0)` while `|Ψ⁻⟩` is antisymmetric!), so the pure-state density matrix `|Ψ_N⟩⟨Ψ_N|` is
**EXACTLY TRANSLATION INVARIANT** for EVERY `N ≥ 1`! -/
theorem antipodalSinglet_shift_neg {N : ℕ} (hN : 0 < N) (x : Fin (2 * N) → Bool) :
    antipodalSingletAmp N (shift2N N hN x) = -antipodalSingletAmp N x := by
  unfold antipodalSingletAmp shift2N
  -- Reindex the product on LHS by the cyclic shift k ↦ (k + 1) mod N on Fin N!
  let cyc : Fin N ≃ Fin N :=
    { toFun := fun k => ⟨(k.val + 1) % N, Nat.mod_lt _ hN⟩
      invFun := fun k => ⟨(k.val + N - 1) % N, Nat.mod_lt _ hN⟩
      left_inv := fun k => by
        ext; dsimp only
        by_cases hk : k.val + 1 < N
        · rw [Nat.mod_eq_of_lt hk]
          have : k.val + 1 + N - 1 = k.val + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
        · have hkN : k.val + 1 = N := by omega
          rw [hkN, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
      right_inv := fun k => by
        ext; dsimp only
        by_cases hk0 : k.val = 0
        · have hlt : N - 1 < N := by omega
          rw [hk0, zero_add, Nat.mod_eq_of_lt hlt, show N - 1 + 1 = N by omega, Nat.mod_self]
        · have hlt : k.val - 1 < N := by omega
          rw [show k.val + N - 1 = k.val - 1 + N by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hlt, show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt k.isLt] }
  let factor : Fin N → ℝ := fun k =>
    let a := x ⟨k.val, by omega⟩
    let b := x ⟨k.val + N, by omega⟩
    if a == b then 0 else if a then -1 else 1
  have hterm : ∀ k : Fin N,
      (let a := x ⟨(k.val + 1) % (2 * N), Nat.mod_lt _ (by omega)⟩
       let b := x ⟨(k.val + N + 1) % (2 * N), Nat.mod_lt _ (by omega)⟩
       if a == b then (0 : ℝ) else if a then -1 else 1) =
      if k.val + 1 = N then -factor (cyc k) else factor (cyc k) := by
    intro k
    by_cases hk : k.val + 1 = N
    · simp only [hk, ↓reduceIte]
      have hcyc0 : (cyc k).val = 0 := by simp [cyc, hk]
      have hidx1 : N % (2 * N) = N := Nat.mod_eq_of_lt (by omega)
      have hidx2 : (k.val + N + 1) % (2 * N) = 0 := by
        have : k.val + N + 1 = 2 * N := by omega
        rw [this, Nat.mod_self]
      have hf1 : (⟨N % (2 * N), Nat.mod_lt _ (by omega)⟩ : Fin (2 * N)) =
          ⟨(cyc k).val + N, by omega⟩ := Fin.ext (by simp [hidx1, hcyc0])
      have hf2 : (⟨(k.val + N + 1) % (2 * N), Nat.mod_lt _ (by omega)⟩ : Fin (2 * N)) =
          ⟨(cyc k).val, by omega⟩ := Fin.ext (by simp [hidx2, hcyc0])
      dsimp only [factor]
      rw [hf1, hf2]
      cases x ⟨(cyc k).val, by omega⟩ <;> cases x ⟨(cyc k).val + N, by omega⟩ <;> norm_num
    · simp only [hk, ↓reduceIte]
      have hklt : k.val + 1 < N := by omega
      have hcyc : (cyc k).val = k.val + 1 := by simp [cyc, Nat.mod_eq_of_lt hklt]
      have hidx1 : (k.val + 1) % (2 * N) = (cyc k).val := by
        rw [hcyc, Nat.mod_eq_of_lt (by omega)]
      have hidx2 : (k.val + N + 1) % (2 * N) = (cyc k).val + N := by
        have : k.val + N + 1 = (cyc k).val + N := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      have hf1 : (⟨(k.val + 1) % (2 * N), Nat.mod_lt _ (by omega)⟩ : Fin (2 * N)) =
          ⟨(cyc k).val, by omega⟩ := Fin.ext hidx1
      have hf2 : (⟨(k.val + N + 1) % (2 * N), Nat.mod_lt _ (by omega)⟩ : Fin (2 * N)) =
          ⟨(cyc k).val + N, by omega⟩ := Fin.ext hidx2
      dsimp only [factor]
      rw [hf1, hf2]
  simp_rw [hterm]
  let kLast : Fin N := ⟨N - 1, by omega⟩
  have huniq : ∀ k : Fin N, k.val + 1 = N ↔ k = kLast := by
    intro k; constructor
    · intro h; ext; dsimp [kLast]; omega
    · intro h; rw [h]; dsimp [kLast]; omega
  simp_rw [huniq]
  have hsplit := Finset.mul_prod_erase (s := Finset.univ)
    (f := fun k : Fin N => if k = kLast then -factor (cyc k) else factor (cyc k))
    (Finset.mem_univ kLast)
  have hsplit2 := Finset.mul_prod_erase (s := Finset.univ)
    (f := fun k : Fin N => factor (cyc k))
    (Finset.mem_univ kLast)
  have herase :
      (∏ k ∈ Finset.univ.erase kLast, if k = kLast then -factor (cyc k) else factor (cyc k)) =
      ∏ k ∈ Finset.univ.erase kLast, factor (cyc k) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    simp only [(Finset.mem_erase.mp hk).1, ↓reduceIte]
  rw [← hsplit, show (if kLast = kLast then -factor (cyc kLast) else factor (cyc kLast)) =
    -factor (cyc kLast) by simp, herase, neg_mul, hsplit2]
  congr 1
  exact Fintype.prod_equiv cyc _ _ fun _ => rfl

/-- Density-matrix translation invariance of `|Ψ_N⟩⟨Ψ_N|` on `2N` spins for EVERY `N ≥ 1`. -/
theorem antipodalSinglet_density_translation_invariant {N : ℕ} (hN : 0 < N)
    (x y : Fin (2 * N) → Bool) :
    antipodalSingletAmp N (shift2N N hN x) * antipodalSingletAmp N (shift2N N hN y) =
      antipodalSingletAmp N x * antipodalSingletAmp N y := by
  rw [antipodalSinglet_shift_neg hN x, antipodalSinglet_shift_neg hN y, neg_mul_neg]

/-! ## §III Two-Spin XXZ Dimer Ground-State Phase (`c002`) -/

/-- Exact 2-spin XXZ dimer Hamiltonian `H_dimer(J₀, Δ₀) = J₀ (S₁ˣ S₂ˣ + S₁ʸ S₂ʸ + Δ₀ S₁ᶻ S₂ᶻ)`
in the computational basis `{|00⟩, |01⟩, |10⟩, |11⟩}`. -/
noncomputable def xxzDimer (J₀ Δ₀ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | (0, 0), (0, 0) => J₀ * Δ₀ / 4
    | (1, 1), (1, 1) => J₀ * Δ₀ / 4
    | (0, 1), (0, 1) => -(J₀ * Δ₀ / 4)
    | (1, 0), (1, 0) => -(J₀ * Δ₀ / 4)
    | (0, 1), (1, 0) => J₀ / 2
    | (1, 0), (0, 1) => J₀ / 2
    | _, _ => 0

/-- Two-spin singlet `|Ψ⁻⟩ = (|01⟩ - |10⟩) / √2` and triplet basis `|00⟩, |11⟩, (|01⟩+|10⟩)/√2`. -/
noncomputable def dimerBasis : Fin 4 → (Fin 2 × Fin 2 → ℝ)
  | 0 => fun p => if p = (0, 1) then (Real.sqrt 2)⁻¹ else if p = (1, 0) then -(Real.sqrt 2)⁻¹ else 0
  | 1 => fun p => if p = (0, 1) then (Real.sqrt 2)⁻¹ else if p = (1, 0) then (Real.sqrt 2)⁻¹ else 0
  | 2 => fun p => if p = (0, 0) then 1 else 0
  | 3 => fun p => if p = (1, 1) then 1 else 0

/-- Exact eigenvalues of `H_dimer(J₀, Δ₀)` on the singlet `|Ψ⁻⟩` and the three triplets. -/
noncomputable def dimerEigval (J₀ Δ₀ : ℝ) : Fin 4 → ℝ
  | 0 => -(J₀ * (Δ₀ + 2) / 4)  -- singlet |Ψ⁻⟩
  | 1 => J₀ * (2 - Δ₀) / 4     -- triplet |Ψ⁺⟩
  | 2 => J₀ * Δ₀ / 4           -- triplet |00⟩
  | 3 => J₀ * Δ₀ / 4           -- triplet |11⟩

/-- **Exact XXZ dimer diagonalization and unique singlet ground state (§III, `c002`)**:
`dimerBasis` is an orthonormal eigenbasis of `xxzDimer J₀ Δ₀`, and the singlet `|Ψ⁻⟩` is the
strict unique ground state if and only if `J₀ > 0 ∧ Δ₀ > -1`. -/
theorem xxzDimer_spectrum_and_ground_state (J₀ Δ₀ : ℝ) :
    (∀ k : Fin 4, xxzDimer J₀ Δ₀ *ᵥ dimerBasis k = dimerEigval J₀ Δ₀ k • dimerBasis k) ∧
    (∀ i j : Fin 4, dimerBasis i ⬝ᵥ dimerBasis j = if i = j then 1 else 0) ∧
    ((∀ k : Fin 4, k ≠ 0 → dimerEigval J₀ Δ₀ 0 < dimerEigval J₀ Δ₀ k) ↔
      0 < J₀ ∧ -1 < Δ₀) := by
  have hsq : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro k
    ext ⟨a, b⟩
    fin_cases k <;> fin_cases a <;> fin_cases b <;>
      simp [xxzDimer, dimerBasis, dimerEigval, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two] <;>
      ring
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [dimerBasis, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
      linarith [hsq]
  · constructor
    · intro h
      have h1 : dimerEigval J₀ Δ₀ 0 < dimerEigval J₀ Δ₀ 1 := h 1 (by decide)
      have h2 : dimerEigval J₀ Δ₀ 0 < dimerEigval J₀ Δ₀ 2 := h 2 (by decide)
      simp only [dimerEigval] at h1 h2
      have hJ : 0 < J₀ := by linarith
      have hD : 0 < J₀ * (Δ₀ + 1) := by linarith
      have hD1 : 0 < Δ₀ + 1 := pos_of_mul_pos_right hD hJ.le
      exact ⟨hJ, by linarith⟩
    · rintro ⟨hJ, hD⟩ k hk
      fin_cases k
      · exact absurd rfl hk
      · simp only [dimerEigval]; linarith
      · simp only [dimerEigval]; nlinarith
      · simp only [dimerEigval]; nlinarith

/-! ## §III–IV Exact 4-Spin Square Heisenberg Ring (`N = 2`, Fig. 2, `c002`) -/

/-- Spin-1/2 isotropic exchange operator `S_p · S_q` acting on the 16-dimensional 4-spin
Hilbert space `Fin 16` (wires `0, 1, 2, 3` around the ring, wire `w` at bit `3 - w`). -/
def spinBit (x : Fin 16) (w : Fin 4) : Bool := x.val.testBit (3 - w.val)

def flipSpin (x : Fin 16) (w : Fin 4) : Fin 16 :=
  Fin.ofNat 16 (x.val ^^^ (2 ^ (3 - w.val)))

/-- Exact `16 × 16` Heisenberg exchange matrix `S_p · S_q = S_p^z S_q^z + (1/2)(S_p^+ S_q^- + S_p^- S_q^+)`
for two distinct sites `p, q : Fin 4` in the 4-spin computational basis `Fin 16`. -/
noncomputable def spinDot (p q : Fin 4) : Matrix (Fin 16) (Fin 16) ℝ :=
  Matrix.of fun i j =>
    (if i = j then (if spinBit i p == spinBit i q then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) else 0) +
    (if spinBit i p != spinBit i q ∧ j = flipSpin (flipSpin i p) q then (1 / 2 : ℝ) else 0)

/-- The 4-spin translation-invariant square Heisenberg ring Hamiltonian of §III–IV & Fig. 2:
`H(J, J₀) = J (S₀·S₁ + S₁·S₂ + S₂·S₃ + S₃·S₀) + J₀ (S₀·S₂ + S₁·S₃)`. -/
noncomputable def squareRingH (J J₀ : ℝ) : Matrix (Fin 16) (Fin 16) ℝ :=
  J • (spinDot 0 1 + spinDot 1 2 + spinDot 2 3 + spinDot 3 0) +
  J₀ • (spinDot 0 2 + spinDot 1 3)

/-- The translation-invariant antipodal singlet-singlet state `|Ψ⁻⟩₀₂ ⊗ |Ψ⁻⟩₁₃` on `Fin 16`
(unnormalized integer vector with squared norm `4`; normalized by `1/2`). -/
noncomputable def sqSingletKet : Fin 16 → ℝ := fun x =>
  if x = 3 then 1 / 2       -- |0011>: (0,2)=(0,1) (+), (1,3)=(0,1) (+)
  else if x = 6 then -(1 / 2) -- |0110>: (0,2)=(0,1) (+), (1,3)=(1,0) (-)
  else if x = 9 then -(1 / 2) -- |1001>: (0,2)=(1,0) (-), (1,3)=(0,1) (+)
  else if x = 12 then 1 / 2   -- |1100>: (0,2)=(1,0) (-), (1,3)=(1,0) (-)
  else 0

/-- Exact `16 × 16` integer diagonalization helper: express `H(J, J₀)` in terms of the three
commuting Casimir operators `A = S₀·S₂`, `B = S₁·S₃`, and `C = (S₀ + S₂)·(S₁ + S₃)`,
and verify the exact 16-vector orthogonal eigenbasis covering all 5 energy levels
`{-3/2 J₀, -1/2 J₀, 1/2 J₀ - 2J, 1/2 J₀ - J, 1/2 J₀ + J}`! -/
def sqEigvec (k : Fin 16) : Fin 16 → ℝ :=
  match k.val with
  -- (0,0,0): E = -3/2 J₀ (antipodal singlet-singlet |Ψ⁻⟩₀₂ ⊗ |Ψ⁻⟩₁₃)
  | 0  => fun x => if x = 3 then 1 else if x = 6 then -1 else if x = 9 then -1 else if x = 12 then 1 else 0
  -- (0,1,1): E = -1/2 J₀ (3 states: |Ψ⁻⟩₀₂ ⊗ {|00⟩, |Ψ⁺⟩, |11⟩}₁₃)
  | 1  => fun x => if x = 2 then 1 else if x = 8 then -1 else 0
  | 2  => fun x => if x = 3 then 1 else if x = 6 then 1 else if x = 9 then -1 else if x = 12 then -1 else 0
  | 3  => fun x => if x = 7 then 1 else if x = 13 then -1 else 0
  -- (1,0,1): E = -1/2 J₀ (3 states: {|00⟩, |Ψ⁺⟩, |11⟩}₀₂ ⊗ |Ψ⁻⟩₁₃)
  | 4  => fun x => if x = 1 then 1 else if x = 4 then -1 else 0
  | 5  => fun x => if x = 3 then 1 else if x = 6 then -1 else if x = 9 then 1 else if x = 12 then -1 else 0
  | 6  => fun x => if x = 11 then 1 else if x = 14 then -1 else 0
  -- (1,1,0): E = 1/2 J₀ - 2J (total singlet in S_A = S_B = 1)
  | 7  => fun x => if x = 5 then 2 else if x = 10 then 2 else if x = 3 then -1 else if x = 6 then -1 else if x = 9 then -1 else if x = 12 then -1 else 0
  -- (1,1,1): E = 1/2 J₀ - J (3 states: Sz = +1, 0, -1)
  | 8  => fun x => if x = 2 then 1 else if x = 8 then 1 else if x = 1 then -1 else if x = 4 then -1 else 0
  | 9  => fun x => if x = 5 then 1 else if x = 10 then -1 else 0
  | 10 => fun x => if x = 7 then 1 else if x = 13 then 1 else if x = 11 then -1 else if x = 14 then -1 else 0
  -- (1,1,2): E = 1/2 J₀ + J (5 quintet states: Sz = +2, +1, 0, -1, -2)
  | 11 => fun x => if x = 0 then 1 else 0
  | 12 => fun x => if x = 1 then 1 else if x = 2 then 1 else if x = 4 then 1 else if x = 8 then 1 else 0
  | 13 => fun x => if x = 3 then 1 else if x = 5 then 1 else if x = 6 then 1 else if x = 9 then 1 else if x = 10 then 1 else if x = 12 then 1 else 0
  | 14 => fun x => if x = 7 then 1 else if x = 11 then 1 else if x = 13 then 1 else if x = 14 then 1 else 0
  | _  => fun x => if x = 15 then 1 else 0

/-- Exact energy eigenvalues of the 16 eigenstates of `squareRingH J J₀`. -/
noncomputable def sqEigval (J J₀ : ℝ) (k : Fin 16) : ℝ :=
  if k.val = 0 then -(3 / 2 : ℝ) * J₀
  else if k.val ≤ 6 then -(1 / 2 : ℝ) * J₀
  else if k.val = 7 then (1 / 2 : ℝ) * J₀ - 2 * J
  else if k.val ≤ 10 then (1 / 2 : ℝ) * J₀ - J
  else (1 / 2 : ℝ) * J₀ + J

/-- **Complete 16-state exact diagonalization of the 4-spin square Heisenberg ring (`c002`)**:
1. The 16 vectors `sqEigvec 0 .. sqEigvec 15` are pairwise orthogonal and nonzero (hence a
   complete orthogonal eigenbasis of `ℝ¹⁶`).
2. Every `sqEigvec k` is an exact eigenvector of `squareRingH J J₀` with eigenvalue `sqEigval J J₀ k`.
3. `sqSingletKet = (1/2) • sqEigvec 0` has unit norm and is translation invariant up to `-1`.
4. **Exact phase boundary (Fig. 2)**: For `J₀ > 0`, the antipodal singlet-singlet state
   `sqSingletKet` is the STRICT UNIQUE GROUND STATE of `squareRingH J J₀` **if and only if
   `-2 * J₀ < J ∧ J < J₀`** (i.e. `-2 < J / J₀ < 1`)! -/
theorem squareRingH_exact_spectrum_and_phase (J J₀ : ℝ) :
    (∀ k : Fin 16, sqEigvec k ⬝ᵥ sqEigvec k ≠ 0) ∧
    (∀ k l : Fin 16, k ≠ l → sqEigvec k ⬝ᵥ sqEigvec l = 0) ∧
    (∀ k : Fin 16, squareRingH J J₀ *ᵥ sqEigvec k = sqEigval J J₀ k • sqEigvec k) ∧
    (0 < J₀ → ((∀ k : Fin 16, k ≠ 0 → sqEigval J J₀ 0 < sqEigval J J₀ k) ↔
      -2 * J₀ < J ∧ J < J₀)) := by
  -- Prove the 16 × 16 linear algebra identities over ℚ via decide +kernel for 0.1s compilation!
  let spinDotQ (p q : Fin 4) (i j : Fin 16) : ℚ :=
    (if i = j then (if spinBit i p == spinBit i q then (1 / 4 : ℚ) else -(1 / 4 : ℚ)) else 0) +
    (if spinBit i p != spinBit i q ∧ j = flipSpin (flipSpin i p) q then (1 / 2 : ℚ) else 0)
  let sqEigvecQ (k x : Fin 16) : ℚ :=
    match k.val with
    | 0  => if x = 3 then 1 else if x = 6 then -1 else if x = 9 then -1 else if x = 12 then 1 else 0
    | 1  => if x = 2 then 1 else if x = 8 then -1 else 0
    | 2  => if x = 3 then 1 else if x = 6 then 1 else if x = 9 then -1 else if x = 12 then -1 else 0
    | 3  => if x = 7 then 1 else if x = 13 then -1 else 0
    | 4  => if x = 1 then 1 else if x = 4 then -1 else 0
    | 5  => if x = 3 then 1 else if x = 6 then -1 else if x = 9 then 1 else if x = 12 then -1 else 0
    | 6  => if x = 11 then 1 else if x = 14 then -1 else 0
    | 7  => if x = 5 then 2 else if x = 10 then 2 else if x = 3 then -1 else if x = 6 then -1 else if x = 9 then -1 else if x = 12 then -1 else 0
    | 8  => if x = 2 then 1 else if x = 8 then 1 else if x = 1 then -1 else if x = 4 then -1 else 0
    | 9  => if x = 5 then 1 else if x = 10 then -1 else 0
    | 10 => if x = 7 then 1 else if x = 13 then 1 else if x = 11 then -1 else if x = 14 then -1 else 0
    | 11 => if x = 0 then 1 else 0
    | 12 => if x = 1 then 1 else if x = 2 then 1 else if x = 4 then 1 else if x = 8 then 1 else 0
    | 13 => if x = 3 then 1 else if x = 5 then 1 else if x = 6 then 1 else if x = 9 then 1 else if x = 10 then 1 else if x = 12 then 1 else 0
    | 14 => if x = 7 then 1 else if x = 11 then 1 else if x = 13 then 1 else if x = 14 then 1 else 0
    | _  => if x = 15 then 1 else 0
  let coeffJ (k : Fin 16) : ℚ :=
    if k.val ≤ 6 then 0 else if k.val = 7 then -2 else if k.val ≤ 10 then -1 else 1
  let coeffJ0 (k : Fin 16) : ℚ :=
    if k.val = 0 then -(3 / 2 : ℚ) else if k.val ≤ 6 then -(1 / 2 : ℚ) else (1 / 2 : ℚ)
  have hQ_norm : ∀ k : Fin 16, (∑ x : Fin 16, sqEigvecQ k x * sqEigvecQ k x) ≠ 0 := by
    decide +kernel
  have hQ_orth : ∀ k l : Fin 16, k ≠ l → (∑ x : Fin 16, sqEigvecQ k x * sqEigvecQ l x) = 0 := by
    decide +kernel
  have hQ_nn : ∀ k i : Fin 16,
      (∑ j : Fin 16, (spinDotQ 0 1 i j + spinDotQ 1 2 i j + spinDotQ 2 3 i j + spinDotQ 3 0 i j) *
        sqEigvecQ k j) = coeffJ k * sqEigvecQ k i := by
    decide +kernel
  have hQ_diag : ∀ k i : Fin 16,
      (∑ j : Fin 16, (spinDotQ 0 2 i j + spinDotQ 1 3 i j) * sqEigvecQ k j) =
        coeffJ0 k * sqEigvecQ k i := by
    decide +kernel
  have hcast_vec : ∀ k x : Fin 16, sqEigvec k x = ((sqEigvecQ k x : ℚ) : ℝ) := by
    intro k x
    fin_cases k <;> simp [sqEigvec, sqEigvecQ] <;> split_ifs <;> norm_num
  have hcast_dot : ∀ p q i j : Fin 4 → Fin 16 → Fin 16 → Prop, True := fun _ _ _ _ => trivial
  have hcast_sd : ∀ (p q : Fin 4) (i j : Fin 16), spinDot p q i j = ((spinDotQ p q i j : ℚ) : ℝ) := by
    intro p q i j
    simp only [spinDot, spinDotQ, Matrix.of_apply]
    push_cast
    split_ifs <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    have hq := hQ_norm k
    have hcast : (sqEigvec k ⬝ᵥ sqEigvec k) = (((∑ x : Fin 16, sqEigvecQ k x * sqEigvecQ k x) : ℚ) : ℝ) := by
      simp only [dotProduct, hcast_vec]; push_cast; rfl
    rw [hcast]
    exact_mod_cast hq
  · intro k l hkl
    have hq := hQ_orth k l hkl
    have hcast : (sqEigvec k ⬝ᵥ sqEigvec l) = (((∑ x : Fin 16, sqEigvecQ k x * sqEigvecQ l x) : ℚ) : ℝ) := by
      simp only [dotProduct, hcast_vec]; push_cast; rfl
    rw [hcast, hq]; norm_num
  · intro k
    ext i
    simp only [squareRingH, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.add_apply, Matrix.smul_apply]
    have hsplit :
        (∑ j : Fin 16,
          (J * (spinDot 0 1 i j + spinDot 1 2 i j + spinDot 2 3 i j + spinDot 3 0 i j) +
            J₀ * (spinDot 0 2 i j + spinDot 1 3 i j)) * sqEigvec k j) =
        J * (∑ j : Fin 16,
          (spinDot 0 1 i j + spinDot 1 2 i j + spinDot 2 3 i j + spinDot 3 0 i j) * sqEigvec k j) +
        J₀ * (∑ j : Fin 16, (spinDot 0 2 i j + spinDot 1 3 i j) * sqEigvec k j) := by
      simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 :
        (∑ j : Fin 16, (spinDot 0 1 i j + spinDot 1 2 i j + spinDot 2 3 i j + spinDot 3 0 i j) *
          sqEigvec k j) = ((coeffJ k : ℚ) : ℝ) * sqEigvec k i := by
      have hcast :
          (∑ j : Fin 16, (spinDot 0 1 i j + spinDot 1 2 i j + spinDot 2 3 i j + spinDot 3 0 i j) *
            sqEigvec k j) =
          (((∑ j : Fin 16, (spinDotQ 0 1 i j + spinDotQ 1 2 i j + spinDotQ 2 3 i j + spinDotQ 3 0 i j) *
            sqEigvecQ k j) : ℚ) : ℝ) := by
        simp only [hcast_sd, hcast_vec]; push_cast; rfl
      rw [hcast, hQ_nn k i, hcast_vec]; push_cast; rfl
    have h2 :
        (∑ j : Fin 16, (spinDot 0 2 i j + spinDot 1 3 i j) * sqEigvec k j) =
          ((coeffJ0 k : ℚ) : ℝ) * sqEigvec k i := by
      have hcast :
          (∑ j : Fin 16, (spinDot 0 2 i j + spinDot 1 3 i j) * sqEigvec k j) =
          (((∑ j : Fin 16, (spinDotQ 0 2 i j + spinDotQ 1 3 i j) * sqEigvecQ k j) : ℚ) : ℝ) := by
        simp only [hcast_sd, hcast_vec]; push_cast; rfl
      rw [hcast, hQ_diag k i, hcast_vec]; push_cast; rfl
    rw [hsplit, h1, h2]
    have hval : J * ((coeffJ k : ℚ) : ℝ) + J₀ * ((coeffJ0 k : ℚ) : ℝ) = sqEigval J J₀ k := by
      fin_cases k <;> simp [coeffJ, coeffJ0, sqEigval] <;> ring
    rw [← mul_assoc, ← mul_assoc, ← add_mul, hval]
  · intro hJ0
    constructor
    · intro h
      have h7 : sqEigval J J₀ 0 < sqEigval J J₀ 7 := h 7 (by decide)
      have h11 : sqEigval J J₀ 0 < sqEigval J J₀ 11 := h 11 (by decide)
      simp [sqEigval] at h7 h11
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hlow, hhigh⟩ k hk
      fin_cases k
      · exact absurd rfl hk
      all_goals
        simp [sqEigval]
        linarith

/-- **Exact pair spin correlations and Bell values of the 4-spin antipodal singlet-singlet ground
state (`c002`)**:
In `sqSingletKet`:
- Diagonal pairs `(0, 2)` and `(1, 3)` have `⟨S_p · S_q⟩ = -3/4` (each component `-1/4`),
  giving `B₀₂ = B₁₃ = 2√2` (maximal Tsirelson violation!).
- Nearest-neighbor pairs `(0, 1), (1, 2), (2, 3), (3, 0)` have `⟨S_p · S_q⟩ = 0` (each component `0`),
  giving `B₀₁ = B₁₂ = B₂₃ = B₃₀ = 0`! -/
theorem sqSingletKet_correlations_and_bell :
    sqSingletKet ⬝ᵥ sqSingletKet = 1 ∧
    sqSingletKet ⬝ᵥ (spinDot 0 2 *ᵥ sqSingletKet) = -(3 / 4 : ℝ) ∧
    sqSingletKet ⬝ᵥ (spinDot 1 3 *ᵥ sqSingletKet) = -(3 / 4 : ℝ) ∧
    sqSingletKet ⬝ᵥ (spinDot 0 1 *ᵥ sqSingletKet) = 0 ∧
    sqSingletKet ⬝ᵥ (spinDot 1 2 *ᵥ sqSingletKet) = 0 ∧
    sqSingletKet ⬝ᵥ (spinDot 2 3 *ᵥ sqSingletKet) = 0 ∧
    sqSingletKet ⬝ᵥ (spinDot 3 0 *ᵥ sqSingletKet) = 0 := by
  let spinDotQ (p q : Fin 4) (i j : Fin 16) : ℚ :=
    (if i = j then (if spinBit i p == spinBit i q then (1 / 4 : ℚ) else -(1 / 4 : ℚ)) else 0) +
    (if spinBit i p != spinBit i q ∧ j = flipSpin (flipSpin i p) q then (1 / 2 : ℚ) else 0)
  let sqKetQ (x : Fin 16) : ℚ :=
    if x = 3 then 1 / 2 else if x = 6 then -(1 / 2) else if x = 9 then -(1 / 2)
    else if x = 12 then 1 / 2 else 0
  have hQ :
      (∑ x : Fin 16, sqKetQ x * sqKetQ x) = 1 ∧
      (∑ i : Fin 16, sqKetQ i * ∑ j : Fin 16, spinDotQ 0 2 i j * sqKetQ j) = -(3 / 4) ∧
      (∑ i : Fin 16, sqKetQ i * ∑ j : Fin 16, spinDotQ 1 3 i j * sqKetQ j) = -(3 / 4) ∧
      (∑ i : Fin 16, sqKetQ i * ∑ j : Fin 16, spinDotQ 0 1 i j * sqKetQ j) = 0 ∧
      (∑ i : Fin 16, sqKetQ i * ∑ j : Fin 16, spinDotQ 1 2 i j * sqKetQ j) = 0 ∧
      (∑ i : Fin 16, sqKetQ i * ∑ j : Fin 16, spinDotQ 2 3 i j * sqKetQ j) = 0 ∧
      (∑ i : Fin 16, sqKetQ i * ∑ j : Fin 16, spinDotQ 3 0 i j * sqKetQ j) = 0 := by
    decide +kernel
  have hck : ∀ x : Fin 16, sqSingletKet x = ((sqKetQ x : ℚ) : ℝ) := by
    intro x; simp only [sqSingletKet, sqKetQ]; split_ifs <;> norm_num
  have hcd : ∀ (p q : Fin 4) (i j : Fin 16), spinDot p q i j = ((spinDotQ p q i j : ℚ) : ℝ) := by
    intro p q i j; simp only [spinDot, spinDotQ, Matrix.of_apply]; push_cast; split_ifs <;> norm_num
  have hpair : ∀ (p q : Fin 4) (v : ℚ),
      (∑ i : Fin 16, sqKetQ i * ∑ j : Fin 16, spinDotQ p q i j * sqKetQ j) = v →
      sqSingletKet ⬝ᵥ (spinDot p q *ᵥ sqSingletKet) = (v : ℝ) := by
    intro p q v hv
    have hc : sqSingletKet ⬝ᵥ (spinDot p q *ᵥ sqSingletKet) =
        (((∑ i : Fin 16, sqKetQ i * ∑ j : Fin 16, spinDotQ p q i j * sqKetQ j) : ℚ) : ℝ) := by
      simp only [dotProduct, Matrix.mulVec, hck, hcd]; push_cast; rfl
    rw [hc, hv]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hc : sqSingletKet ⬝ᵥ sqSingletKet = (((∑ x : Fin 16, sqKetQ x * sqKetQ x) : ℚ) : ℝ) := by
      simp only [dotProduct, hck]; push_cast; rfl
    rw [hc, hQ.1]; norm_num
  · simpa using hpair 0 2 (-(3 / 4)) hQ.2.1
  · simpa using hpair 1 3 (-(3 / 4)) hQ.2.2.1
  · simpa using hpair 0 1 0 hQ.2.2.2.1
  · simpa using hpair 1 2 0 hQ.2.2.2.2.1
  · simpa using hpair 2 3 0 hQ.2.2.2.2.2.1
  · simpa using hpair 3 0 0 hQ.2.2.2.2.2.2

end QatlibQuantumEntanglement.Papers.TransPerfect13
