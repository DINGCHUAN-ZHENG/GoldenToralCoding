/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import GoldenToralCoding.Basic
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Dynamics.SymbolicDynamics.Basic

/-!
# The point of the torus with a given golden mean code

The golden mean shift is the set of all sequences `d : ℤ → Bool` without two adjacent ones. For any
sequence `d` the series

* `future d = ∑ n ≥ 0, d n φ⁻¹ ^ (n + 1)` and
* `past d = ∑ n ≥ 0, d (-1 - n) (-φ⁻¹) ^ n`

converge. They are the unstable and the stable coordinate of a vector `lift d` of the plane, and
`toralPoint d` is its projection to the torus.

The vectors of the shifted sequences satisfy `lift (shift 1 d) = F (lift d) - (d 0, 0)`
(`lift_shift`), so the shift corresponds to the automorphism `F` (`toralPoint_shift`). They are the
only bounded solution of this recursion (`eq_lift_of_bounded`).

If `d` has no two adjacent ones, then `lift d` lies in one of two closed rectangles in the
eigen-coordinates: `[0, φ⁻¹] × [-1, φ]` if `d 0 = 0`, and `[φ⁻¹, 1] × [-1, φ⁻¹]` if `d 0 = 1`.
-/

@[expose] public section

noncomputable section

open Function Real Filter SymbolicDynamics.FullShift
open scoped goldenRatio Topology

namespace GoldenToralCoding

/-! ### Sequences without two adjacent ones -/

/-- The golden mean shift: the two-sided sequences of zeros and ones without two adjacent ones. -/
def goldenMeanShift : Set (ℤ → Bool) := {d | ∀ i, d i = true → d (i + 1) = false}

/-- The golden mean shift is invariant under all shifts. -/
theorem shift_mem_goldenMeanShift {d : ℤ → Bool} (hd : d ∈ goldenMeanShift) (k : ℤ) :
    shift k d ∈ goldenMeanShift := fun i hi ↦ by
  rw [shift_apply, ← add_assoc]
  exact hd _ hi

/-- A sequence is `k`-periodic if and only if it is fixed by the shift by `k`. -/
theorem shift_eq_self_iff {d : ℤ → Bool} {k : ℤ} : shift k d = d ↔ Periodic d k := by
  simp only [funext_iff, shift_apply, Periodic, add_comm]

/-! ### The two series -/

/-- The expansion `∑ n ≥ 0, d n φ⁻¹ ^ (n + 1)` given by the digits with nonnegative index. -/
def future (d : ℤ → Bool) : ℝ := ∑' n : ℕ, ((d n).toNat : ℝ) * φ⁻¹ ^ (n + 1)

/-- The expansion `∑ n ≥ 0, d (-1 - n) (-φ⁻¹) ^ n` given by the digits with negative index. -/
def past (d : ℤ → Bool) : ℝ := ∑' n : ℕ, ((d (-1 - n)).toNat : ℝ) * (-φ⁻¹) ^ n

/-- A digit, seen as a real number, is nonnegative. -/
theorem toNat_nonneg (b : Bool) : (0 : ℝ) ≤ b.toNat := Nat.cast_nonneg _

/-- A digit, seen as a real number, is at most one. -/
theorem toNat_le_one (b : Bool) : (b.toNat : ℝ) ≤ 1 := by exact_mod_cast b.toNat_le

/-- The geometric series of `φ⁻¹` converges. -/
theorem summable_inv_goldenRatio_pow : Summable fun n : ℕ ↦ φ⁻¹ ^ n :=
  summable_geometric_of_lt_one inv_goldenRatio_pos.le inv_goldenRatio_lt_one

/-- The series defining `future` converges for every sequence. -/
theorem summable_future (d : ℤ → Bool) :
    Summable fun n : ℕ ↦ ((d n).toNat : ℝ) * φ⁻¹ ^ (n + 1) := by
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
    ((summable_nat_add_iff 1).2 summable_inv_goldenRatio_pow)
  · exact mul_nonneg (toNat_nonneg _) (pow_nonneg inv_goldenRatio_pos.le _)
  · exact mul_le_of_le_one_left (pow_nonneg inv_goldenRatio_pos.le _) (toNat_le_one _)

/-- The terms of the series defining `past` are bounded by a geometric series. -/
theorem abs_past_term_le (d : ℤ → Bool) (n : ℕ) :
    |((d (-1 - n)).toNat : ℝ) * (-φ⁻¹) ^ n| ≤ φ⁻¹ ^ n := by
  rw [abs_mul, abs_pow, abs_neg, abs_of_pos inv_goldenRatio_pos, abs_of_nonneg (toNat_nonneg _)]
  exact mul_le_of_le_one_left (pow_nonneg inv_goldenRatio_pos.le _) (toNat_le_one _)

/-- The series defining `past` converges for every sequence. -/
theorem summable_past (d : ℤ → Bool) :
    Summable fun n : ℕ ↦ ((d (-1 - n)).toNat : ℝ) * (-φ⁻¹) ^ n :=
  Summable.of_norm_bounded summable_inv_goldenRatio_pow (abs_past_term_le d)

/-- The value of `future` is nonnegative. -/
theorem future_nonneg (d : ℤ → Bool) : 0 ≤ future d :=
  tsum_nonneg fun _ ↦ mul_nonneg (toNat_nonneg _) (pow_nonneg inv_goldenRatio_pos.le _)

/-- The value of `future` is positive if some digit with nonnegative index is one. -/
theorem future_pos {d : ℤ → Bool} {n : ℕ} (h : d n = true) : 0 < future d :=
  (summable_future d).tsum_pos
    (fun _ ↦ mul_nonneg (toNat_nonneg _) (pow_nonneg inv_goldenRatio_pos.le _)) n
    (by rw [h, Bool.toNat_true, Nat.cast_one, one_mul]; exact pow_pos inv_goldenRatio_pos _)

/-- A bound for `future` which does not depend on the sequence. It is improved below for sequences
without adjacent ones. -/
theorem abs_future_le (d : ℤ → Bool) : |future d| ≤ ∑' n : ℕ, φ⁻¹ ^ n := by
  rw [abs_of_nonneg (future_nonneg d)]
  refine (summable_future d).tsum_le_tsum (fun n ↦ ?_) summable_inv_goldenRatio_pow
  refine (mul_le_of_le_one_left (pow_nonneg inv_goldenRatio_pos.le _) (toNat_le_one _)).trans ?_
  exact pow_le_pow_of_le_one inv_goldenRatio_pos.le inv_goldenRatio_lt_one.le n.le_succ

/-- A bound for `past` which does not depend on the sequence. -/
theorem abs_past_le (d : ℤ → Bool) : |past d| ≤ ∑' n : ℕ, φ⁻¹ ^ n := by
  rw [← Real.norm_eq_abs]
  exact tsum_of_norm_bounded summable_inv_goldenRatio_pow.hasSum (abs_past_term_le d)

/-- Splitting off the first digit of `future`. -/
theorem future_eq (d : ℤ → Bool) :
    future d = φ⁻¹ * ((d 0).toNat + future (shift 1 d)) := by
  rw [future, (summable_future d).tsum_eq_zero_add, future, mul_add, ← tsum_mul_left]
  congr 1
  · simp [mul_comm]
  · refine tsum_congr fun n ↦ ?_
    rw [shift_apply, show ((n + 1 : ℕ) : ℤ) = 1 + n by push_cast; ring]
    ring

/-- The effect of the shift on `future`. -/
theorem future_shift (d : ℤ → Bool) : future (shift 1 d) = φ * future d - (d 0).toNat := by
  rw [future_eq d, ← mul_assoc, goldenRatio_mul_inv]
  ring

/-- The effect of the shift on `past`. -/
theorem past_shift (d : ℤ → Bool) : past (shift 1 d) = (d 0).toNat - φ⁻¹ * past d := by
  rw [past, (summable_past _).tsum_eq_zero_add, past, sub_eq_add_neg (_ : ℝ) (φ⁻¹ * _), ← neg_mul,
    ← tsum_mul_left]
  congr 1
  · simp
  · refine tsum_congr fun n ↦ ?_
    rw [shift_apply, show (1 + (-1 - ((n + 1 : ℕ) : ℤ))) = -1 - n by push_cast; ring]
    ring

/-! ### The lift and the point of the torus -/

/-- The vector of the plane with unstable coordinate `future d` and stable coordinate `past d`. -/
def lift (d : ℤ → Bool) : ℝ × ℝ := ofCoordinates (future d) (past d)

/-- The point of the torus with code `d`. -/
def toralPoint (d : ℤ → Bool) : Torus := proj (lift d)

/-- The lift in Cartesian coordinates. -/
theorem lift_eq (d : ℤ → Bool) : lift d =
    (future d - φ⁻¹ * ((future d + past d) / √5), (future d + past d) / √5) := rfl

/-- The unstable coordinate of `lift d` is `future d`. -/
@[simp] theorem unstable_lift (d : ℤ → Bool) : unstable (lift d) = future d :=
  unstable_ofCoordinates _ _

/-- The stable coordinate of `lift d` is `past d`. -/
@[simp] theorem stable_lift (d : ℤ → Bool) : stable (lift d) = past d :=
  stable_ofCoordinates _ _

/-- The lift of the shifted sequence: apply the automorphism and subtract the digit. -/
theorem lift_shift (d : ℤ → Bool) :
    lift (shift 1 d) = fibMap (lift d) - (((d 0).toNat : ℝ), 0) := by
  apply ext_coordinates
  · rw [unstable_lift, future_shift, map_sub, unstable_fibMap, unstable_lift, unstable_horizontal]
  · rw [stable_lift, past_shift, map_sub, stable_fibMap, stable_lift, stable_horizontal]
    ring

/-- A digit, seen as a vector, projects to the origin. -/
theorem proj_digit (b : Bool) : proj ((b.toNat : ℝ), 0) = 0 := by
  simpa using proj_intCast b.toNat 0

/-- The shift corresponds to the Fibonacci automorphism. -/
theorem toralPoint_shift (d : ℤ → Bool) : toralPoint (shift 1 d) = fibMap (toralPoint d) := by
  rw [toralPoint, lift_shift, map_sub, proj_digit, sub_zero, proj_fibMap, toralPoint]

/-- The `k`-th power of the shift corresponds to the `k`-th iterate of the automorphism. -/
theorem toralPoint_shift_natCast (k : ℕ) (d : ℤ → Bool) :
    toralPoint (shift k d) = fibMap^[k] (toralPoint d) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ← ih, ← toralPoint_shift, ← shift_add, Nat.cast_succ]

/-- The point of a `k`-periodic sequence is fixed by the `k`-th iterate of the automorphism. -/
theorem isPeriodicPt_toralPoint {k : ℕ} {d : ℤ → Bool} (hd : Periodic d k) :
    IsPeriodicPt fibMap k (toralPoint d) := by
  rw [IsPeriodicPt, IsFixedPt, ← toralPoint_shift_natCast, shift_eq_self_iff.2 hd]

/-- The solution of a linear recursion of order one. -/
theorem eq_pow_mul_add_sum {a b : ℕ → ℝ} {c : ℝ} (h : ∀ n, a (n + 1) = c * a n + b n) (k : ℕ) :
    a k = c ^ k * a 0 + ∑ i ∈ Finset.range k, c ^ (k - 1 - i) * b i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : ∑ i ∈ Finset.range k, c ^ (k + 1 - 1 - i) * b i =
        c * ∑ i ∈ Finset.range k, c ^ (k - 1 - i) * b i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik := Finset.mem_range.1 hi
      rw [← mul_assoc, ← pow_succ', show k + 1 - 1 - i = k - 1 - i + 1 by omega]
    rw [h, ih, Finset.sum_range_succ, e, Nat.add_sub_cancel, Nat.sub_self, pow_zero]
    ring

/-- The unstable coordinate of the lift of a `k`-periodic sequence, as a finite sum. -/
theorem future_eq_div_of_periodic {k : ℕ} (hk : 0 < k) {d : ℤ → Bool} (hd : Periodic d k) :
    future d = (∑ i ∈ Finset.range k, φ ^ (k - 1 - i) * ((d i).toNat : ℝ)) / (φ ^ k - 1) := by
  have h := eq_pow_mul_add_sum (a := fun n ↦ future (shift n d)) (b := fun n ↦ -((d n).toNat : ℝ))
    (c := φ) (fun n ↦ ?_) k
  · simp only [Nat.cast_zero, shift_zero, shift_eq_self_iff.2 hd, mul_neg,
      Finset.sum_neg_distrib] at h
    rw [eq_div_iff (sub_ne_zero.2 (goldenRatio_pow_ne_one hk))]
    linear_combination -h
  · rw [Nat.cast_succ, shift_add, future_shift, shift_apply, add_zero, sub_eq_add_neg]

/-- The stable coordinate of the lift of a `k`-periodic sequence, as a finite sum. -/
theorem past_eq_div_of_periodic {k : ℕ} (hk : 0 < k) {d : ℤ → Bool} (hd : Periodic d k) :
    past d =
      (∑ i ∈ Finset.range k, (-φ⁻¹) ^ (k - 1 - i) * ((d i).toNat : ℝ)) / (1 - (-φ⁻¹) ^ k) := by
  have h := eq_pow_mul_add_sum (a := fun n ↦ past (shift n d)) (b := fun n ↦ ((d n).toNat : ℝ))
    (c := -φ⁻¹) (fun n ↦ ?_) k
  · simp only [Nat.cast_zero, shift_zero, shift_eq_self_iff.2 hd] at h
    rw [eq_div_iff (sub_ne_zero.2 (neg_inv_goldenRatio_pow_ne_one hk).symm)]
    linear_combination h
  · rw [Nat.cast_succ, shift_add, past_shift, shift_apply, add_zero]
    ring

/-! ### Bounds for sequences without adjacent ones -/

/-- A family of real numbers which is bounded above, and in which the positive part of each member
is at most `φ⁻¹` times the positive part of some member, has no positive member. -/
theorem nonpos_of_contraction {ι : Type*} {v : ι → ℝ} {C : ℝ} (hC : ∀ i, v i ≤ C)
    (h : ∀ i, ∃ j, v i ≤ φ⁻¹ * max (v j) 0) (i : ι) : v i ≤ 0 := by
  have key (n : ℕ) : ∀ i, v i ≤ φ⁻¹ ^ n * max C 0 := by
    induction n with
    | zero => exact fun i ↦ by simpa using Or.inl (hC i)
    | succ n ih =>
      intro i
      obtain ⟨j, hj⟩ := h i
      refine hj.trans ?_
      rw [pow_succ', mul_assoc]
      refine mul_le_mul_of_nonneg_left (max_le (ih j) ?_) inv_goldenRatio_pos.le
      exact mul_nonneg (pow_nonneg inv_goldenRatio_pos.le _) (le_max_right _ _)
  have lim : Tendsto (fun n : ℕ ↦ φ⁻¹ ^ n * max C 0) atTop (𝓝 (0 * max C 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one inv_goldenRatio_pos.le
      inv_goldenRatio_lt_one).mul_const _
  rw [zero_mul] at lim
  exact ge_of_tendsto' lim fun n ↦ key n i

/-- `future d ≤ 1` for a sequence without two adjacent ones. -/
theorem future_le_one {d : ℤ → Bool} (hd : d ∈ goldenMeanShift) : future d ≤ 1 := by
  have q0 := inv_goldenRatio_pos
  have q1 := inv_goldenRatio_lt_one
  have qq := inv_goldenRatio_mul_self
  have key := nonpos_of_contraction (v := fun d : goldenMeanShift ↦ future d.1 - 1)
    (fun d ↦ sub_le_sub_right ((le_abs_self _).trans (abs_future_le d.1)) 1) ?_ ⟨d, hd⟩
  · exact sub_nonpos.1 key
  rintro ⟨d, hd⟩
  cases h : d 0 with
  | false =>
    refine ⟨⟨shift 1 d, shift_mem_goldenMeanShift hd 1⟩, ?_⟩
    have e := future_eq d
    simp only [h, Bool.toNat_false, Nat.cast_zero, zero_add] at e
    have := mul_le_mul_of_nonneg_left (le_max_left (future (shift 1 d) - 1) 0) q0.le
    simp only
    linarith
  | true =>
    refine ⟨⟨shift 1 (shift 1 d), shift_mem_goldenMeanShift (shift_mem_goldenMeanShift hd 1) 1⟩, ?_⟩
    have h1 : shift 1 d 0 = false := by simpa using hd 0 h
    have e := future_eq d
    have e1 := future_eq (shift 1 d)
    simp only [h, h1, Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one,
      zero_add] at e e1
    set w := future (shift 1 (shift 1 d)) - 1 with hw
    have e2 : future d - 1 = φ⁻¹ * (φ⁻¹ * w) := by
      rw [e, e1]
      linear_combination qq
    have m0 : (0 : ℝ) ≤ max w 0 := le_max_right _ _
    simp only
    rw [e2]
    refine mul_le_mul_of_nonneg_left ?_ q0.le
    exact (mul_le_mul_of_nonneg_left (le_max_left w 0) q0.le).trans
      (mul_le_of_le_one_left m0 q1.le)

/-- If `d` has no adjacent ones and `d 0 = 0`, then `future d ≤ φ⁻¹`. -/
theorem future_le_of_eq_false {d : ℤ → Bool} (hd : d ∈ goldenMeanShift) (h : d 0 = false) :
    future d ≤ φ⁻¹ := by
  rw [future_eq, h, Bool.toNat_false, Nat.cast_zero, zero_add]
  exact mul_le_of_le_one_right inv_goldenRatio_pos.le
    (future_le_one (shift_mem_goldenMeanShift hd 1))

/-- If `d 0 = 1`, then `φ⁻¹ ≤ future d`. -/
theorem le_future_of_eq_true {d : ℤ → Bool} (h : d 0 = true) : φ⁻¹ ≤ future d := by
  rw [future_eq, h, Bool.toNat_true, Nat.cast_one]
  exact le_mul_of_one_le_right inv_goldenRatio_pos.le (le_add_of_nonneg_right (future_nonneg _))

/-- Every sequence is a shifted sequence. -/
theorem shift_one_shift_neg_one (d : ℤ → Bool) : shift 1 (shift (-1) d) = d := by
  rw [← shift_add]
  simp

/-- The recursion for `past`, in terms of the previous sequence. -/
theorem past_eq (d : ℤ → Bool) :
    past d = (d (-1)).toNat - φ⁻¹ * past (shift (-1) d) := by
  conv_lhs => rw [← shift_one_shift_neg_one d, past_shift]
  simp

/-- `-1 ≤ past d` and `past d ≤ φ` for every sequence. -/
theorem past_mem (d : ℤ → Bool) : -1 ≤ past d ∧ past d ≤ φ := by
  have q0 := inv_goldenRatio_pos
  have qe := inv_goldenRatio_eq_sub_one
  have qm := goldenRatio_mul_inv
  have key := nonpos_of_contraction (v := fun d : ℤ → Bool ↦ max (-1 - past d) (past d - φ))
    (C := ∑' n : ℕ, φ⁻¹ ^ n) (fun d ↦ ?_) ?_ d
  · obtain ⟨h₁, h₂⟩ := max_le_iff.1 key
    constructor <;> linarith
  · obtain ⟨h₁, h₂⟩ := abs_le.1 (abs_past_le d)
    have := one_lt_goldenRatio
    exact max_le (by linarith) (by linarith)
  · intro d
    refine ⟨shift (-1) d, ?_⟩
    set w := past (shift (-1) d) with hw
    have e := past_eq d
    have d0 := toNat_nonneg (d (-1))
    have d1 := toNat_le_one (d (-1))
    have h₁ : φ⁻¹ * (-1 - w) ≤ φ⁻¹ * max (max (-1 - w) (w - φ)) 0 :=
      mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_left _ _)) q0.le
    have h₂ : φ⁻¹ * (w - φ) ≤ φ⁻¹ * max (max (-1 - w) (w - φ)) 0 :=
      mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_left _ _)) q0.le
    refine max_le ?_ ?_
    · refine le_trans ?_ h₂
      rw [e, ← hw]
      linarith
    · refine le_trans ?_ h₁
      rw [e, ← hw]
      linarith

/-- If `d (-1) = 0`, then `past d ≤ φ⁻¹`. -/
theorem past_le_of_eq_false {d : ℤ → Bool} (h : d (-1) = false) : past d ≤ φ⁻¹ := by
  rw [past_eq, h, Bool.toNat_false, Nat.cast_zero]
  have := mul_le_mul_of_nonneg_left (past_mem (shift (-1) d)).1 inv_goldenRatio_pos.le
  linarith

/-- If `d 0 = 1` in a sequence without two adjacent ones, then `past d ≤ φ⁻¹`. -/
theorem past_le_of_eq_true {d : ℤ → Bool} (hd : d ∈ goldenMeanShift) (h : d 0 = true) :
    past d ≤ φ⁻¹ := by
  apply past_le_of_eq_false
  cases h' : d (-1) with
  | false => rfl
  | true => exact absurd (hd _ h') (by simp [h])

/-! ### Uniqueness of bounded solutions -/

/-- Every bounded two-sided solution of `z (i + 1) = F (z i) - (d i, 0)` in the plane is given by
the lifts of the shifted sequences. -/
theorem eq_lift_of_bounded {d : ℤ → Bool} {z : ℤ → ℝ × ℝ} {C : ℝ}
    (hu : ∀ i, |unstable (z i)| ≤ C) (hs : ∀ i, |stable (z i)| ≤ C)
    (hz : ∀ i, z (i + 1) = fibMap (z i) - (((d i).toNat : ℝ), 0)) (i : ℤ) :
    z i = lift (shift i d) := by
  have abs_eq_inv_mul {a b : ℝ} (h : a = φ⁻¹ * b) : |a| = φ⁻¹ * |b| := by
    rw [h, abs_mul, abs_of_pos inv_goldenRatio_pos]
  have shift_succ (i : ℤ) : shift (i + 1) d = shift 1 (shift i d) := by rw [shift_add]
  apply ext_coordinates
  · have key := nonpos_of_contraction (C := C + ∑' n : ℕ, φ⁻¹ ^ n)
      (v := fun i : ℤ ↦ |unstable (z i) - future (shift i d)|) ?_ ?_ i
    · rw [unstable_lift]
      exact sub_eq_zero.1 (abs_nonpos_iff.1 key)
    · exact fun i ↦ (abs_sub _ _).trans (add_le_add (hu i) (abs_future_le _))
    · intro i
      refine ⟨i + 1, ?_⟩
      rw [max_eq_left (abs_nonneg _)]
      refine (abs_eq_inv_mul ?_).le
      rw [hz, map_sub, unstable_fibMap, shift_succ, future_shift, unstable_horizontal, shift_apply,
        add_zero]
      linear_combination (future (shift i d) - unstable (z i)) * goldenRatio_mul_inv
  · have key := nonpos_of_contraction (C := C + ∑' n : ℕ, φ⁻¹ ^ n)
      (v := fun i : ℤ ↦ |stable (z i) - past (shift i d)|) ?_ ?_ i
    · rw [stable_lift]
      exact sub_eq_zero.1 (abs_nonpos_iff.1 key)
    · exact fun i ↦ (abs_sub _ _).trans (add_le_add (hs i) (abs_past_le _))
    · intro i
      refine ⟨i - 1, ?_⟩
      rw [max_eq_left (abs_nonneg _), ← abs_neg]
      refine (abs_eq_inv_mul ?_).le
      have h := hz (i - 1)
      have h' := shift_succ (i - 1)
      rw [sub_add_cancel] at h h'
      rw [h, map_sub, stable_fibMap, h', past_shift, stable_horizontal, shift_apply, add_zero]
      ring

end GoldenToralCoding
