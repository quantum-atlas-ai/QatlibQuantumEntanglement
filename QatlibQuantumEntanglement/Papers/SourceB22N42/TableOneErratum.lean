module

public import Mathlib.Order.CompleteLattice.Defs
public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Defs
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Confirmed Table I Separability Bound Erratum for Rodríguez-Blanco et al. (2020)

arXiv:2010.02941v1, Appendix B, pp. 20–21, Eq. (B2) and Table I.
-/

@[expose] public section

open Qatlib.Foundations.PureStateMath

namespace QatlibQuantumEntanglement.Papers.SourceB22N42.TableOneErratum

/-- The common magnitude of the eight computational-basis amplitudes in Eq. (44). -/
noncomputable def outputScale : ℂ := (Real.sqrt 2 / 4 : ℝ)

/-- Eq. (44) on labels `(f, s, 1, 2, 3, 4) = (0, 1, 2, 3, 4, 5)`. -/
noncomputable def outputAmplitude (x : Fin 6 → Bool) : ℂ :=
  if x 1 && x 2 && x 3 && x 4 && x 5 then outputScale
  else if !(x 1) && !(x 2) && !(x 3) && !(x 4) && !(x 5) then outputScale
  else if !(x 1) && !(x 2) && x 3 && x 4 && x 5 then
    if x 0 then -outputScale else outputScale
  else if x 1 && x 2 && !(x 3) && !(x 4) && !(x 5) then
    if x 0 then outputScale else -outputScale
  else 0

/-- The zero-based position of a left-party qubit in increasing label order. -/
def leftRank (B : Finset (Fin 6)) (q : Fin 6) : ℕ :=
  (B.filter fun r => r < q).card

/-- The zero-based position of a right-party qubit in increasing label order. -/
def rightRank (B : Finset (Fin 6)) (q : Fin 6) : ℕ :=
  ((Finset.univ \ B).filter fun r => r < q).card

/-- The `r`-th binary digit of a natural-number party index. -/
def bitAt (n r : ℕ) : Bool := n / 2 ^ r % 2 = 1

/-- Eq. (44) reordered for the bipartition `B | Bᶜ`, without padding either party. -/
noncomputable def reorderedState (B : Finset (Fin 6)) :
    QState (Fin (2 ^ B.card) × Fin (2 ^ (Finset.univ \ B).card)) :=
  fun p => outputAmplitude fun q =>
    if q ∈ B then bitAt (p.1 : ℕ) (leftRank B q)
    else bitAt (p.2 : ℕ) (rightRank B q)

/-- The test operator `L = |ψ⟩⟨ψ|` from Eq. (45). -/
noncomputable def testProjector {I : Type*} (ψ : QState I) : Matrix I I ℂ :=
  Matrix.of fun i j => ψ i * starRingEnd ℂ (ψ j)

/-- The exact separability supremum in Eq. (B3), with the test operator from Eq. (45). -/
noncomputable def separabilityBound (B : Finset (Fin 6)) : ℝ :=
  sSup {r : ℝ | ∃ σ : Matrix
      (Fin (2 ^ B.card) × Fin (2 ^ (Finset.univ \ B).card))
      (Fin (2 ^ B.card) × Fin (2 ^ (Finset.univ \ B).card)) ℂ,
      Qatlib.Foundations.PPTMatrix.OperatorCones.IsSeparable σ ∧ Matrix.trace σ = 1 ∧
        r = (Matrix.trace (testProjector (reorderedState B) * σ)).re}

/-- Table I: each row is a left-party subset and its printed separability value. -/
noncomputable def tableRows : List (Finset (Fin 6) × ℝ) :=
  [ ({0}, 1 / 2),
    ({1}, 1 / 2),
    ({2}, 1 / 2),
    ({3}, 1 / 2),
    ({4}, 1 / 2),
    ({5}, 1 / 2),
    ({0, 1}, 1 / 4),
    ({0, 2}, 1 / 4),
    ({0, 3}, 1 / 4),
    ({0, 4}, 1 / 4),
    ({0, 5}, 1 / 4),
    ({1, 2}, 1 / 4),
    ({1, 3}, 1 / 4),
    ({1, 4}, 1 / 2),
    ({1, 5}, 1 / 2),
    ({2, 3}, 1 / 2),
    ({2, 4}, 1 / 4),
    ({2, 5}, 1 / 4),
    ({3, 4}, 1 / 4),
    ({3, 5}, 1 / 4),
    ({4, 5}, 1 / 2),
    ({0, 1, 2}, 1 / 4),
    ({0, 1, 3}, 1 / 4),
    ({0, 1, 4}, 1 / 4),
    ({0, 1, 5}, 1 / 4),
    ({0, 2, 3}, 1 / 2),
    ({0, 2, 4}, 1 / 4),
    ({0, 2, 5}, 1 / 4),
    ({0, 3, 4}, 1 / 4),
    ({0, 3, 5}, 1 / 4),
    ({0, 4, 5}, 1 / 4) ]

/-- The literal row-by-row assertion of Table I, retaining the original assignments. -/
def Candidate : Prop := ∀ row ∈ tableRows, separabilityBound row.1 = row.2

end QatlibQuantumEntanglement.Papers.SourceB22N42.TableOneErratum

end

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Papers.SourceB22N42.TableOneErratum
open scoped Kronecker ComplexOrder

private theorem product_projector {κ n : Type*} [Fintype κ] [Fintype n]
    [DecidableEq κ] [DecidableEq n] (a : κ → ℂ) (b : n → ℂ) :
    pureState (fun x : κ × n => a x.1 * b x.2) = pureState a ⊗ₖ pureState b := by
  ext x y
  simp only [pureState, Matrix.vecMulVec_apply, Matrix.kroneckerMap_apply, Pi.star_apply]
  rw [star_mul]
  ring

private theorem trace_mul_pure {I : Type*} [Fintype I] (a b : I → ℂ) :
    (pureState a * pureState b).trace =
      (star a ⬝ᵥ b) * star (star a ⬝ᵥ b) := by
  simp only [pureState, Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec,
    dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm a (star b), star_dotProduct (v := b) (w := a)]

private theorem trace_pureState {I : Type*} [Fintype I] (a : I → ℂ) :
    (pureState a).trace = star a ⬝ᵥ a := by
  rw [pureState, Matrix.trace_vecMulVec, dotProduct_comm]

/-- The four-term normalized right factor of the counterexample. -/
noncomputable def rightVec (j : Fin 16) : ℂ :=
  ((if j ∈ ({0, 1, 14, 15} : Finset (Fin 16)) then
    if j = 15 then (-1 : ℝ) / 2 else (1 : ℝ) / 2
  else (0 : ℝ) : ℝ) : ℂ)

private theorem rightVec_normalized : star rightVec ⬝ᵥ rightVec = 1 := by
  change (∑ j, starRingEnd ℂ (rightVec j) * rightVec j) = 1
  have hzero (j : Fin 16) (hj : j ∉ ({0, 1, 14, 15} : Finset (Fin 16))) :
      starRingEnd ℂ (rightVec j) * rightVec j = 0 := by
    simp [rightVec, hj]
  rw [← Finset.sum_subset (s₁ := {0, 1, 14, 15}) (s₂ := Finset.univ) (by simp)
    (fun j _ hj => hzero j hj)]
  norm_num [rightVec, Complex.conj_ofReal]

private theorem leftVec_normalized : star (Ket (0 : Fin 4)) ⬝ᵥ Ket (0 : Fin 4) = 1 := by
  simp [Ket, dotProduct]

noncomputable def counterTarget : QState (Fin 4 × Fin 16) := fun p =>
  outputAmplitude fun q =>
    if q ∈ ({1, 2} : Finset (Fin 6)) then bitAt (p.1 : ℕ) (leftRank {1, 2} q)
    else bitAt (p.2 : ℕ) (rightRank {1, 2} q)

private theorem counterTarget_eq : counterTarget = reorderedState ({1, 2} : Finset (Fin 6)) := by
  rfl

noncomputable def counterVec : QState (Fin 4 × Fin 16) := fun p => Ket (0 : Fin 4) p.1 * rightVec p.2

private theorem counter_overlap : star counterVec ⬝ᵥ counterTarget = 2 * outputScale := by
  let support : Finset (Fin 4 × Fin 16) := {(0, 0), (0, 1), (0, 14), (0, 15)}
  have hzero (p : Fin 4 × Fin 16) (hp : p ∉ support) :
      starRingEnd ℂ (counterVec p) * counterTarget p = 0 := by
    by_cases h0 : p.1 = 0
    · have hr : p.2 ∉ ({0, 1, 14, 15} : Finset (Fin 16)) := by
        intro hmem
        apply hp
        have hp' : p = (0, p.2) := Prod.ext h0 rfl
        rw [hp']
        simpa only [support, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and]
          using hmem
      simp [counterVec, rightVec, hr]
    · simp [counterVec, Ket, h0]
  change (∑ p, starRingEnd ℂ (counterVec p) * counterTarget p) = _
  rw [← Finset.sum_subset (s₁ := support) (s₂ := Finset.univ) (by simp)
    (fun p _ hp => hzero p hp)]
  have ht0 : counterTarget (0, 0) = outputScale := by
    have hx : (fun q : Fin 6 =>
        if q ∈ ({1, 2} : Finset (Fin 6)) then bitAt ((0 : Fin 4) : ℕ) (leftRank {1, 2} q)
        else bitAt ((0 : Fin 16) : ℕ) (rightRank {1, 2} q)) = (fun _ => false) := by
      funext q
      fin_cases q <;> decide
    simp only [counterTarget, hx]
    norm_num [outputAmplitude]
  have ht1 : counterTarget (0, 1) = outputScale := by
    have hx : (fun q : Fin 6 =>
        if q ∈ ({1, 2} : Finset (Fin 6)) then bitAt ((0 : Fin 4) : ℕ) (leftRank {1, 2} q)
        else bitAt ((1 : Fin 16) : ℕ) (rightRank {1, 2} q)) =
        (fun q : Fin 6 => decide (q = 0)) := by
      funext q
      fin_cases q <;> decide
    simp only [counterTarget, hx]
    norm_num [outputAmplitude]
  have ht14 : counterTarget (0, 14) = outputScale := by
    have hx : (fun q : Fin 6 =>
        if q ∈ ({1, 2} : Finset (Fin 6)) then bitAt ((0 : Fin 4) : ℕ) (leftRank {1, 2} q)
        else bitAt ((14 : Fin 16) : ℕ) (rightRank {1, 2} q)) =
        (fun q => q ∈ ({3, 4, 5} : Finset (Fin 6))) := by
      funext q
      fin_cases q <;> decide
    simp only [counterTarget, hx]
    norm_num [outputAmplitude]
  have ht15 : counterTarget (0, 15) = -outputScale := by
    have hx : (fun q : Fin 6 =>
        if q ∈ ({1, 2} : Finset (Fin 6)) then bitAt ((0 : Fin 4) : ℕ) (leftRank {1, 2} q)
        else bitAt ((15 : Fin 16) : ℕ) (rightRank {1, 2} q)) =
        (fun q : Fin 6 => q ∈ ({0, 3, 4, 5} : Finset (Fin 6))) := by
      funext q
      fin_cases q <;> decide
    simp only [counterTarget, hx]
    norm_num [outputAmplitude]
  have hstar2 : starRingEnd ℂ (2 : ℂ) = 2 := Complex.conj_ofReal 2
  norm_num [support, counterVec, rightVec, Ket, Complex.conj_ofReal, hstar2,
    ht0, ht1, ht14, ht15]
  ring

private theorem overlap_squared : (2 * outputScale) * starRingEnd ℂ (2 * outputScale) = (1 / 2 : ℂ) := by
  have h : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hreal : starRingEnd ℂ (2 * outputScale) = 2 * outputScale := by
    have hc : (2 * outputScale : ℂ) = ((2 * (Real.sqrt 2 / 4) : ℝ) : ℂ) := by
      unfold outputScale
      push_cast
      ring
    rw [hc]
    exact Complex.conj_ofReal _
  have hs : outputScale * outputScale = 1 / 8 := by
    unfold outputScale
    push_cast
    rw [← pow_two, div_pow, ← Complex.ofReal_pow, h]
    norm_num
  rw [hreal]
  calc
    2 * outputScale * (2 * outputScale) = 4 * (outputScale * outputScale) := by ring
    _ = 1 / 2 := by rw [hs]; norm_num

/-- A normalized separable pure product state giving expectation `1/2` on the selected row. -/
noncomputable def counterWitness : Matrix (Fin 4 × Fin 16) (Fin 4 × Fin 16) ℂ :=
  pureState counterVec

private theorem counterWitness_separable : IsSeparable counterWitness := by
  refine ⟨1, fun _ => pureState (Ket (0 : Fin 4)), fun _ => pureState rightVec,
    fun _ => Matrix.posSemidef_vecMulVec_self_star _,
    fun _ => Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  unfold counterWitness counterVec
  rw [product_projector]
  simp

private theorem counterWitness_trace : counterWitness.trace = 1 := by
  unfold counterWitness counterVec
  rw [product_projector, Matrix.trace_kronecker, trace_pureState, trace_pureState,
    leftVec_normalized, rightVec_normalized, mul_one]

private theorem counterWitness_expectation :
    (testProjector counterTarget * counterWitness).trace.re = 1 / 2 := by
  unfold counterWitness
  rw [Matrix.trace_mul_comm]
  change (pureState counterVec * pureState counterTarget).trace.re = 1 / 2
  rw [trace_mul_pure, counter_overlap]
  change ((2 * outputScale) * starRingEnd ℂ (2 * outputScale)).re = 1 / 2
  rw [overlap_squared]
  norm_num

/-- Confirmed counterexample erratum e001 (Appendix B, p. 21, Table I): refutes Table I's listed separability bound 1/4 for bipartition (s, 1 | f, 2, 3, 4) of Eq. (44)/(B2) by constructing an explicit separable state achieving fidelity 1/2 > 1/4. -/
public theorem QatlibQuantumEntanglement.Papers.SourceB22N42.table1_separability_bounds_refutation :
    ¬ QatlibQuantumEntanglement.Papers.SourceB22N42.TableOneErratum.Candidate := by
  intro h
  have hrow : separabilityBound ({1, 2} : Finset (Fin 6)) = 1 / 4 :=
    h ({1, 2}, 1 / 4) (by simp [tableRows])
  have hmem4 : (1 / 2 : ℝ) ∈ {r : ℝ | ∃ σ : Matrix (Fin 4 × Fin 16) (Fin 4 × Fin 16) ℂ,
      IsSeparable σ ∧ Matrix.trace σ = 1 ∧
        r = (Matrix.trace (testProjector counterTarget * σ)).re} :=
    ⟨counterWitness, counterWitness_separable, counterWitness_trace,
      counterWitness_expectation.symm⟩
  let S : Set ℝ := {r : ℝ | ∃ σ : Matrix
      (Fin (2 ^ ({1, 2} : Finset (Fin 6)).card) × Fin (2 ^ (Finset.univ \ ({1, 2} : Finset (Fin 6))).card))
      (Fin (2 ^ ({1, 2} : Finset (Fin 6)).card) × Fin (2 ^ (Finset.univ \ ({1, 2} : Finset (Fin 6))).card)) ℂ,
      IsSeparable σ ∧ Matrix.trace σ = 1 ∧
        r = (Matrix.trace (testProjector (reorderedState {1, 2}) * σ)).re}
  have hmem : (1 / 2 : ℝ) ∈ S := by
    dsimp [S]
    simp only [← counterTarget_eq]
    exact hmem4
  have hrow' : sSup S = 1 / 4 := hrow
  have hbdd : BddAbove S := by
    by_contra hb
    have hz : sSup S = 0 := Real.sSup_of_not_bddAbove hb
    rw [hrow'] at hz
    norm_num at hz
  have hle : (1 / 2 : ℝ) ≤ sSup S := le_csSup hbdd hmem
  change (1 / 2 : ℝ) ≤ separabilityBound ({1, 2} : Finset (Fin 6)) at hle
  rw [hrow] at hle
  linarith
