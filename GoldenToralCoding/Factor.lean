/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import GoldenToralCoding.Coding
public import GoldenToralCoding.FundamentalDomain
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# The torus automorphism is a factor of the golden mean shift

The map `toralPoint` is continuous for the product topology on sequences (`continuous_toralPoint`),
and every point of the torus is the point of a sequence without two adjacent ones
(`surjOn_toralPoint_goldenMeanShift`). Together with `toralPoint_shift` this says that the Fibonacci
automorphism is a topological factor of the golden mean shift.

For the second statement consider the two closed rectangles `[0, φ⁻¹] × [-1, φ]` and
`[φ⁻¹, 1] × [-1, φ⁻¹]`. From every point of their union one can go forward and backward by the rule
`z ↦ F z - (b, 0)` without leaving the union, with a digit `b` chosen by an inequality.
-/

@[expose] public section

noncomputable section

open Function Real Set SymbolicDynamics.FullShift
open scoped goldenRatio

namespace GoldenToralCoding

/-! ### Continuity -/

/-- The digit with index `i`, seen as a real number, depends continuously on the sequence. -/
theorem continuous_digit (i : ℤ) : Continuous fun d : ℤ → Bool ↦ ((d i).toNat : ℝ) :=
  (continuous_of_discreteTopology (f := fun b : Bool ↦ (b.toNat : ℝ))).comp (continuous_apply i)

/-- The unstable coordinate depends continuously on the sequence. -/
theorem continuous_future : Continuous future := by
  refine continuous_tsum (fun n ↦ (continuous_digit n).mul continuous_const)
    summable_inv_goldenRatio_pow fun n d ↦ ?_
  have h := pow_nonneg inv_goldenRatio_pos.le (n + 1)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (toNat_nonneg _) h)]
  refine (mul_le_of_le_one_left h (toNat_le_one _)).trans ?_
  exact pow_le_pow_of_le_one inv_goldenRatio_pos.le inv_goldenRatio_lt_one.le n.le_succ

/-- The stable coordinate depends continuously on the sequence. -/
theorem continuous_past : Continuous past :=
  continuous_tsum (fun n ↦ (continuous_digit (-1 - n)).mul continuous_const)
    summable_inv_goldenRatio_pow fun n d ↦ abs_past_term_le d n

/-- The point of the torus depends continuously on the sequence. -/
theorem continuous_toralPoint : Continuous toralPoint := by
  have h : Continuous lift := by
    unfold lift ofCoordinates
    have := continuous_future
    have := continuous_past
    fun_prop
  have h' : Continuous fun z : ℝ × ℝ ↦ (((z.1 : ℝ) : UnitAddCircle), ((z.2 : ℝ) : UnitAddCircle)) :=
    ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_fst).prodMk
      ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd)
  exact h'.comp h

/-- The golden mean shift is closed in the space of all sequences. -/
theorem isClosed_goldenMeanShift : IsClosed goldenMeanShift := by
  have h : goldenMeanShift = ⋂ i : ℤ, {d : ℤ → Bool | d i = true → d (i + 1) = false} := by
    ext d
    simp [goldenMeanShift]
  rw [h]
  refine isClosed_iInter fun i ↦ ?_
  have h' : Continuous fun d : ℤ → Bool ↦ (d i, d (i + 1)) :=
    (continuous_apply i).prodMk (continuous_apply (i + 1))
  exact (isClosed_discrete {p : Bool × Bool | p.1 = true → p.2 = false}).preimage h'

/-- The golden mean shift as a subshift in the sense of Mathlib. -/
def goldenMeanSubshift : SymbolicDynamics.FullShift.Subshift Bool ℤ where
  carrier := goldenMeanShift
  isClosed := isClosed_goldenMeanShift
  mapsTo k _ hd := shift_mem_goldenMeanShift hd k

/-! ### Surjectivity -/

/-- The union of the two closed rectangles `[0, φ⁻¹] × [-1, φ]` and `[φ⁻¹, 1] × [-1, φ⁻¹]`. -/
def closedDomain : Set (ℝ × ℝ) :=
  {z | unstable z ∈ Icc 0 1 ∧ stable z ∈ Icc (-1) φ ∧ (unstable z ≤ φ⁻¹ ∨ stable z ≤ φ⁻¹)}

/-- The half-open domain is contained in the closed one. -/
theorem domain_subset_closedDomain : domain ⊆ closedDomain := fun z hz ↦ by
  obtain ⟨hu, hs⟩ := bounds_of_mem_domain hz
  refine ⟨Ico_subset_Icc_self hu, Ico_subset_Icc_self hs, ?_⟩
  exact hz.imp (fun h ↦ h.1.2.le) fun h ↦ h.2.2.le

/-- The digit chosen for a step forward. -/
def forwardDigit (z : ℝ × ℝ) : Bool := decide (φ⁻¹ < unstable z)

/-- A step forward. -/
def forwardStep (z : ℝ × ℝ) : ℝ × ℝ := fibMap z - (((forwardDigit z).toNat : ℝ), 0)

/-- The digit chosen for a step backward. -/
def backwardDigit (z : ℝ × ℝ) : Bool := decide (φ⁻¹ < stable z)

/-- A step backward. -/
def backwardStep (z : ℝ × ℝ) : ℝ × ℝ := fibMap.symm (z + (((backwardDigit z).toNat : ℝ), 0))

/-- A step forward multiplies the unstable coordinate by `φ` and subtracts the digit. -/
theorem unstable_forwardStep (z : ℝ × ℝ) :
    unstable (forwardStep z) = φ * unstable z - (forwardDigit z).toNat := by
  rw [forwardStep, map_sub, unstable_fibMap, unstable_horizontal]

/-- The stable coordinate after a step forward. -/
theorem stable_forwardStep (z : ℝ × ℝ) :
    stable (forwardStep z) = (forwardDigit z).toNat - φ⁻¹ * stable z := by
  rw [forwardStep, map_sub, stable_fibMap, stable_horizontal]
  ring

/-- A step backward is undone by a step forward with the chosen digit. -/
theorem fibMap_backwardStep (z : ℝ × ℝ) :
    fibMap (backwardStep z) = z + (((backwardDigit z).toNat : ℝ), 0) :=
  fibMap.apply_symm_apply _

/-- The unstable coordinate after a step backward. -/
theorem unstable_backwardStep (z : ℝ × ℝ) :
    unstable (backwardStep z) = φ⁻¹ * (unstable z + (backwardDigit z).toNat) := by
  have h := congrArg unstable (fibMap_backwardStep z)
  rw [unstable_fibMap, map_add, unstable_horizontal] at h
  rw [← h, ← mul_assoc, inv_mul_cancel₀ goldenRatio_ne_zero, one_mul]

/-- The stable coordinate after a step backward. -/
theorem stable_backwardStep (z : ℝ × ℝ) :
    stable (backwardStep z) = φ * ((backwardDigit z).toNat - stable z) := by
  have h := congrArg stable (fibMap_backwardStep z)
  rw [stable_fibMap, map_add, stable_horizontal] at h
  linear_combination -φ * h - stable (backwardStep z) * goldenRatio_mul_inv

/-- A step forward does not leave the closed domain. -/
theorem forwardStep_mem_closedDomain {z : ℝ × ℝ} (hz : z ∈ closedDomain) :
    forwardStep z ∈ closedDomain := by
  obtain ⟨⟨u0, u1⟩, ⟨s0, s1⟩, h⟩ := hz
  have g := goldenRatio_pos
  have q := inv_goldenRatio_pos
  have q1 := inv_goldenRatio_lt_one
  have e := inv_goldenRatio_eq_sub_one
  have m := goldenRatio_mul_inv
  have m' : φ⁻¹ * φ = 1 := by rw [mul_comm, m]
  have mm := inv_goldenRatio_mul_self
  have a₁ := mul_le_mul_of_nonneg_left s0 q.le
  rw [closedDomain, mem_ofPred_eq, unstable_forwardStep, stable_forwardStep]
  rcases le_or_gt (unstable z) φ⁻¹ with h' | h'
  · rw [forwardDigit, decide_eq_false (not_lt.2 h'), Bool.toNat_false, Nat.cast_zero]
    have a₂ := mul_le_mul_of_nonneg_left h' g.le
    have a₃ := mul_le_mul_of_nonneg_left s1 q.le
    have a₄ := mul_nonneg g.le u0
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, Or.inr (by linarith)⟩
  · rw [forwardDigit, decide_eq_true h', Bool.toNat_true, Nat.cast_one]
    have a₂ := mul_le_mul_of_nonneg_left h'.le g.le
    have a₃ := mul_le_mul_of_nonneg_left (h.resolve_left (not_le.2 h')) q.le
    have a₄ := mul_le_mul_of_nonneg_left u1 g.le
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, Or.inl (by linarith)⟩

/-- A step backward does not leave the closed domain. -/
theorem backwardStep_mem_closedDomain {z : ℝ × ℝ} (hz : z ∈ closedDomain) :
    backwardStep z ∈ closedDomain := by
  obtain ⟨⟨u0, u1⟩, ⟨s0, s1⟩, h⟩ := hz
  have g := goldenRatio_pos
  have q := inv_goldenRatio_pos
  have q1 := inv_goldenRatio_lt_one
  have e := inv_goldenRatio_eq_sub_one
  have m := goldenRatio_mul_inv
  have mm := inv_goldenRatio_mul_self
  have sq := goldenRatio_sq
  have a₁ := mul_le_mul_of_nonneg_left u1 q.le
  have a₂ := mul_nonneg q.le u0
  rw [closedDomain, mem_ofPred_eq, unstable_backwardStep, stable_backwardStep]
  rcases le_or_gt (stable z) φ⁻¹ with h' | h'
  · rw [backwardDigit, decide_eq_false (not_lt.2 h'), Bool.toNat_false, Nat.cast_zero]
    have a₃ := mul_le_mul_of_nonneg_left h' g.le
    have a₄ := mul_le_mul_of_nonneg_left s0 g.le
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, Or.inl (by linarith)⟩
  · rw [backwardDigit, decide_eq_true h', Bool.toNat_true, Nat.cast_one]
    have a₃ := mul_le_mul_of_nonneg_left h'.le g.le
    have a₄ := mul_le_mul_of_nonneg_left s1 g.le
    have a₅ := mul_le_mul_of_nonneg_left (h.resolve_right (not_le.2 h')) q.le
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, Or.inr (by linarith)⟩

/-- After a step forward with digit one the next digit is zero. -/
theorem forwardDigit_forwardStep {z : ℝ × ℝ} (hz : z ∈ closedDomain) (h : forwardDigit z = true) :
    forwardDigit (forwardStep z) = false := by
  rw [forwardDigit, unstable_forwardStep, h, Bool.toNat_true, Nat.cast_one]
  have := mul_le_mul_of_nonneg_left hz.1.2 goldenRatio_pos.le
  exact decide_eq_false (not_lt.2 (by linarith [inv_goldenRatio_eq_sub_one]))

/-- If the step backward from `z` has digit one, then the following step backward has digit zero. -/
theorem backwardDigit_backwardStep {z : ℝ × ℝ} (h : backwardDigit z = true) :
    backwardDigit (backwardStep z) = false := by
  rw [backwardDigit, stable_backwardStep, h, Bool.toNat_true, Nat.cast_one]
  have := mul_le_mul_of_nonneg_left (of_decide_eq_true h).le goldenRatio_pos.le
  exact decide_eq_false (not_lt.2 (by
    linarith [inv_goldenRatio_eq_sub_one, goldenRatio_mul_inv]))

/-- The two-sided orbit of a point of the closed domain under steps forward and backward. -/
def stepOrbit (z : ℝ × ℝ) : ℤ → ℝ × ℝ
  | Int.ofNat n => forwardStep^[n] z
  | Int.negSucc n => backwardStep^[n + 1] z

/-- The digits of the two-sided orbit. -/
def stepDigits (z : ℝ × ℝ) : ℤ → Bool
  | Int.ofNat n => forwardDigit (forwardStep^[n] z)
  | Int.negSucc n => backwardDigit (backwardStep^[n] z)

/-- All points of the two-sided orbit belong to the closed domain. -/
theorem stepOrbit_mem {z : ℝ × ℝ} (hz : z ∈ closedDomain) (i : ℤ) :
    stepOrbit z i ∈ closedDomain := by
  cases i with
  | ofNat n => exact MapsTo.iterate (fun _ ↦ forwardStep_mem_closedDomain) n hz
  | negSucc n => exact MapsTo.iterate (fun _ ↦ backwardStep_mem_closedDomain) (n + 1) hz

/-- The recursion satisfied by the two-sided orbit. -/
theorem stepOrbit_add_one (z : ℝ × ℝ) (i : ℤ) :
    stepOrbit z (i + 1) = fibMap (stepOrbit z i) - (((stepDigits z i).toNat : ℝ), 0) := by
  cases i with
  | ofNat n => exact iterate_succ_apply' forwardStep n z
  | negSucc n =>
    have h : stepOrbit z (Int.negSucc n + 1) = backwardStep^[n] z := by cases n <;> rfl
    have h' : stepOrbit z (Int.negSucc n) = backwardStep (backwardStep^[n] z) :=
      iterate_succ_apply' backwardStep n z
    rw [h, h', fibMap_backwardStep]
    exact (add_sub_cancel_right _ _).symm

/-- The digits of the two-sided orbit have no two adjacent ones. -/
theorem stepDigits_mem_goldenMeanShift {z : ℝ × ℝ} (hz : z ∈ closedDomain) :
    stepDigits z ∈ goldenMeanShift := fun i hi ↦ by
  cases i with
  | ofNat n =>
    change forwardDigit (forwardStep^[n + 1] z) = false
    rw [iterate_succ_apply']
    exact forwardDigit_forwardStep (MapsTo.iterate (fun _ ↦ forwardStep_mem_closedDomain) n hz) hi
  | negSucc n =>
    cases n with
    | zero =>
      have h : φ⁻¹ < stable z := of_decide_eq_true hi
      exact decide_eq_false (not_lt.2 (hz.2.2.resolve_right (not_le.2 h)))
    | succ n =>
      change backwardDigit (backwardStep^[n] z) = false
      change backwardDigit (backwardStep^[n + 1] z) = true at hi
      rw [iterate_succ_apply'] at hi
      cases h : backwardDigit (backwardStep^[n] z) with
      | false => rfl
      | true => rw [backwardDigit_backwardStep h] at hi; exact absurd hi (by simp)

/-- Every point of the torus is the point of a sequence without two adjacent ones. -/
theorem surjOn_toralPoint_goldenMeanShift : SurjOn toralPoint goldenMeanShift univ := fun x _ ↦ by
  have hz := domain_subset_closedDomain (domainLift_mem x)
  have g := one_lt_goldenRatio
  refine ⟨stepDigits (domainLift x), stepDigits_mem_goldenMeanShift hz, ?_⟩
  have h := eq_lift_of_bounded (C := φ) (z := stepOrbit (domainLift x)) (fun i ↦ ?_) (fun i ↦ ?_)
    (stepOrbit_add_one _) 0
  · rw [shift_zero] at h
    rw [toralPoint, ← h]
    exact proj_domainLift x
  · obtain ⟨⟨u0, u1⟩, -⟩ := stepOrbit_mem hz i
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · obtain ⟨-, ⟨s0, s1⟩, -⟩ := stepOrbit_mem hz i
    exact abs_le.2 ⟨by linarith, by linarith⟩

end GoldenToralCoding
