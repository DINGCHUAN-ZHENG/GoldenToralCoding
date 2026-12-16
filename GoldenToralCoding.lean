/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import GoldenToralCoding.Counting
public import GoldenToralCoding.Factor
public import GoldenToralCoding.Order
public import GoldenToralCoding.Periodic

/-!
# Golden mean codes for the periodic points of the Fibonacci torus automorphism

Let `F (x, y) = (x + y, x)` on the torus `ℝ/ℤ × ℝ/ℤ` and let `0 < k`. The map `toralPoint` sends the
`k`-periodic sequences `d : ℤ → Bool` without two adjacent ones to the points fixed by `F^k`, and it
turns the shift into `F`.

* It is surjective (`surjOn_toralPoint`).
* It is injective except that the sequences of period two are all sent to the origin
  (`toralPoint_eq_toralPoint_iff`). The other sequences correspond bijectively to the points
  different from the origin (`bijOn_toralPoint`).
* For odd `k` the zero sequence is the only one which is sent to the origin, and the map is
  bijective (`bijOn_toralPoint_of_odd`). For even `k` there are three such sequences
  (`periodicCodes_fiber_zero_of_even`).
* There are `L k` sequences (`ncard_periodicCodes`), and `F^k` has `L k` fixed points for odd `k`
  and `L k - 2` fixed points for even `k` (`ncard_ptsOfPeriod_of_odd`, `ncard_ptsOfPeriod_of_even`),
  where `L k` is the Lucas number. In both cases this is `|det (A ^ k - 1)|` for
  `A = !![1, 1; 1, 0]` (`ncard_ptsOfPeriod_eq_natAbs_det`).
-/

@[expose] public section

noncomputable section

open Function Set Real SymbolicDynamics.FullShift
open scoped goldenRatio

namespace GoldenToralCoding

/-! ### The correspondence -/

/-- The `k`-periodic two-sided sequences of zeros and ones without two adjacent ones. -/
def periodicCodes (k : ℕ) : Set (ℤ → Bool) := {d ∈ goldenMeanShift | Periodic d k}

/-- A `k`-periodic sequence without two adjacent ones is sent to a point fixed by `F^k`. -/
theorem mapsTo_toralPoint (k : ℕ) :
    MapsTo toralPoint (periodicCodes k) (ptsOfPeriod fibMap k) :=
  fun _ hd ↦ isPeriodicPt_toralPoint hd.2

/-- The zero sequence is sent to the origin. -/
theorem toralPoint_zero : toralPoint (fun _ ↦ false) = 0 :=
  (toralPoint_eq_zero_iff (fun _ _ ↦ rfl)).2 fun _ ↦ rfl

/-- Every point fixed by `F^k`, `0 < k`, has a `k`-periodic code. -/
theorem surjOn_toralPoint {k : ℕ} (hk : 0 < k) :
    SurjOn toralPoint (periodicCodes k) (ptsOfPeriod fibMap k) := fun x hx ↦ by
  rcases eq_or_ne x 0 with rfl | h0
  · exact ⟨fun _ ↦ false, ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩, toralPoint_zero⟩
  · exact ⟨itinerary x, ⟨itinerary_mem_goldenMeanShift hk hx h0, periodic_itinerary hx⟩,
      toralPoint_itinerary hk hx h0⟩

/-- Two sequences without two adjacent ones, one of them periodic, are sent to the same point of the
torus if and only if they are equal or both have period two. -/
theorem toralPoint_eq_toralPoint_iff {k : ℕ} (hk : 0 < k) {d e : ℤ → Bool}
    (hd : d ∈ periodicCodes k) (he : e ∈ goldenMeanShift) :
    toralPoint d = toralPoint e ↔ d = e ∨ Periodic d 2 ∧ Periodic e 2 := by
  constructor
  · intro h
    rcases eq_or_ne (toralPoint d) 0 with h0 | h0
    · exact Or.inr ⟨(toralPoint_eq_zero_iff hd.1).1 h0, (toralPoint_eq_zero_iff he).1 (h ▸ h0)⟩
    · left
      have hx := mapsTo_toralPoint k hd
      rw [eq_itinerary_of_isPeriodicPt hk hd.1 hx h0,
        eq_itinerary_of_isPeriodicPt hk he (h ▸ hx) (h ▸ h0), h]
  · rintro (rfl | ⟨h₁, h₂⟩)
    · rfl
    · rw [(toralPoint_eq_zero_iff hd.1).2 h₁, (toralPoint_eq_zero_iff he).2 h₂]

/-- For `0 < k`, the `k`-periodic sequences without two adjacent ones which do not have period two
correspond bijectively to the points different from the origin which are fixed by `F^k`. -/
theorem bijOn_toralPoint {k : ℕ} (hk : 0 < k) :
    BijOn toralPoint {d ∈ periodicCodes k | ¬ Periodic d 2} (ptsOfPeriod fibMap k \ {0}) := by
  refine ⟨fun d hd ↦ ?_, fun d hd e he h ↦ ?_, fun x hx ↦ ?_⟩
  · exact ⟨mapsTo_toralPoint k hd.1, fun h ↦ hd.2 ((toralPoint_eq_zero_iff hd.1.1).1 h)⟩
  · exact ((toralPoint_eq_toralPoint_iff hk hd.1 he.1.1).1 h).resolve_right fun h' ↦ hd.2 h'.1
  · obtain ⟨d, hd, rfl⟩ := surjOn_toralPoint hk hx.1
    exact ⟨d, ⟨hd, fun h ↦ hx.2 ((toralPoint_eq_zero_iff hd.1).2 h)⟩, rfl⟩

/-- For even `k` exactly three `k`-periodic sequences without two adjacent ones are sent to the
origin: the zero sequence and the two alternating sequences. -/
theorem periodicCodes_fiber_zero_of_even {k : ℕ} (hk : Even k) :
    {d ∈ periodicCodes k | toralPoint d = 0} =
      {fun _ ↦ false, fun i ↦ decide (Even i), fun i ↦ decide (Odd i)} := by
  ext d
  rw [mem_insert_iff, mem_insert_iff, mem_singleton_iff, ← periodic_two_iff]
  constructor
  · rintro ⟨hd, h⟩
    exact ⟨hd.1, (toralPoint_eq_zero_iff hd.1).1 h⟩
  · rintro ⟨hd, h⟩
    refine ⟨⟨hd, ?_⟩, (toralPoint_eq_zero_iff hd).2 h⟩
    obtain ⟨m, rfl⟩ := hk.two_dvd
    simpa [mul_comm] using h.nat_mul m

/-- For odd `k` the zero sequence is the only `k`-periodic sequence without two adjacent ones which
is sent to the origin. -/
theorem periodicCodes_fiber_zero_of_odd {k : ℕ} (hk : Odd k) :
    {d ∈ periodicCodes k | toralPoint d = 0} = {fun _ ↦ false} := by
  ext d
  rw [mem_singleton_iff]
  constructor
  · rintro ⟨hd, h⟩
    have h₂ := (toralPoint_eq_zero_iff hd.1).1 h
    obtain ⟨m, rfl⟩ := hk
    have h₁ (i : ℤ) : d (i + 1) = d i := by
      have e₁ := hd.2 i
      have e₂ := h₂.nat_mul m (i + 1)
      rw [← e₁, ← e₂]
      congr 1
      push_cast
      ring
    funext i
    cases h : d i with
    | false => rfl
    | true => exact absurd (hd.1 i h) (by rw [h₁, h]; simp)
  · rintro rfl
    exact ⟨⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩, toralPoint_zero⟩

/-- For odd `k` the `k`-periodic sequences without two adjacent ones correspond bijectively to the
points fixed by `F^k`. -/
theorem bijOn_toralPoint_of_odd {k : ℕ} (hk : Odd k) :
    BijOn toralPoint (periodicCodes k) (ptsOfPeriod fibMap k) := by
  refine ⟨mapsTo_toralPoint k, fun d hd e he h ↦ ?_, surjOn_toralPoint hk.pos⟩
  rcases (toralPoint_eq_toralPoint_iff hk.pos hd he.1).1 h with h' | ⟨h₁, h₂⟩
  · exact h'
  · have hd' : d ∈ {d ∈ periodicCodes k | toralPoint d = 0} :=
      ⟨hd, (toralPoint_eq_zero_iff hd.1).2 h₁⟩
    have he' : e ∈ {d ∈ periodicCodes k | toralPoint d = 0} :=
      ⟨he, (toralPoint_eq_zero_iff he.1).2 h₂⟩
    rw [periodicCodes_fiber_zero_of_odd hk] at hd' he'
    exact hd'.trans he'.symm

/-- The arithmetic form of injectivity. Let `d` and `e` be sequences without two adjacent ones, let
`d` be periodic, and let a bounded sequence of integers satisfy
`x (i + 2) = x (i + 1) + x i - d i + e i`. Then `d = e`, or both sequences have period two. -/
theorem eq_or_periodic_two_of_carry {k : ℕ} (hk : 0 < k) {d e : ℤ → Bool} (hd : d ∈ periodicCodes k)
    (he : e ∈ goldenMeanShift) {x : ℤ → ℤ} {C : ℤ} (hC : ∀ i, |x i| ≤ C)
    (hx : ∀ i, x (i + 2) = x (i + 1) + x i - (d i).toNat + (e i).toNat) :
    d = e ∨ Periodic d 2 ∧ Periodic e 2 := by
  rw [← toralPoint_eq_toralPoint_iff hk hd he]
  -- The lifts of the shifts of `e`, translated by `(x (i + 1), x i)`, solve the recursion of `d`.
  let z : ℤ → ℝ × ℝ := fun i ↦ lift (shift i e) + ((x (i + 1) : ℝ), (x i : ℝ))
  have hC' (i : ℤ) : |(x i : ℝ)| ≤ C := by exact_mod_cast hC i
  have q0 := inv_goldenRatio_pos
  have g := one_lt_goldenRatio
  have q1 := inv_goldenRatio_lt_one
  have C0 : (0 : ℝ) ≤ C := (abs_nonneg _).trans (hC' 0)
  have mul_bound (i : ℤ) {c : ℝ} (h0 : 0 ≤ c) (h : c ≤ φ) : |c * (x i : ℝ)| ≤ φ * C := by
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_mul h (hC' i) (abs_nonneg _) goldenRatio_pos.le
  have hz := eq_lift_of_bounded (d := d) (z := z) (C := ∑' n : ℕ, φ⁻¹ ^ n + (φ * C + φ * C))
    (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) 0
  · simp only [z, shift_zero] at hz
    rw [toralPoint, toralPoint, ← hz, map_add, proj_intCast, add_zero]
  · rw [unstable_add_intCast, unstable_lift, add_assoc]
    refine (abs_add_le _ _).trans (add_le_add (abs_future_le _) ((abs_add_le _ _).trans ?_))
    exact add_le_add (by simpa using mul_bound (i + 1) zero_le_one g.le)
      (mul_bound i q0.le (q1.trans g).le)
  · rw [stable_add_intCast, stable_lift, add_sub_assoc]
    refine (abs_add_le _ _).trans (add_le_add (abs_past_le _) ((abs_sub _ _).trans ?_))
    exact add_le_add (mul_bound i goldenRatio_pos.le le_rfl)
      (by simpa using mul_bound (i + 1) zero_le_one g.le)
  · have hs : shift (i + 1) e = shift 1 (shift i e) := by rw [shift_add]
    have hr : (x (i + 1 + 1) : ℝ) = x (i + 1) + x i - (d i).toNat + (e i).toNat := by
      rw [show i + 1 + 1 = i + 2 by ring]
      exact_mod_cast hx i
    simp only [z]
    rw [hs, lift_shift, shift_apply, add_zero, map_add, hr,
      fibMap_apply ((x (i + 1) : ℝ), (x i : ℝ))]
    ext
    · simp only [Prod.fst_add, Prod.fst_sub]
      ring
    · simp only [Prod.snd_add, Prod.snd_sub, sub_zero]

/-- An example: the sequence with ones at the multiples of three is the code of `(1/2, 1/2)`. -/
theorem toralPoint_three :
    toralPoint (fun i ↦ decide (3 ∣ i)) =
      (((1 / 2 : ℝ) : UnitAddCircle), ((1 / 2 : ℝ) : UnitAddCircle)) := by
  have hp : Periodic (fun i : ℤ ↦ decide (3 ∣ i)) (3 : ℕ) := fun i ↦ by
    simp
  have hf := future_eq_div_of_periodic (k := 3) (by norm_num) hp
  have hs := past_eq_div_of_periodic (k := 3) (by norm_num) hp
  have q := inv_goldenRatio_pos
  have qq := inv_goldenRatio_mul_self
  have g := goldenRatio_pos
  have gg := goldenRatio_sq
  have m := goldenRatio_mul_inv
  have g3 : φ ^ 3 - 1 = 2 * φ := by linear_combination (φ + 1) * gg
  have q3 : 1 - (-φ⁻¹) ^ 3 = 2 * φ⁻¹ := by linear_combination (φ⁻¹ - 1) * qq
  have n1 : ¬ (3 : ℤ) ∣ 1 := by decide
  have n2 : ¬ (3 : ℤ) ∣ 2 := by decide
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, dvd_zero, n1, n2, decide_true, decide_false, Bool.toNat_true,
    Bool.toNat_false, g3, q3] at hf hs
  have hf' : future (fun i ↦ decide (3 ∣ i)) = φ / 2 := by
    rw [hf]
    field_simp
    ring
  have hs' : past (fun i ↦ decide (3 ∣ i)) = φ⁻¹ / 2 := by
    rw [hs, div_eq_div_iff (mul_pos two_pos q).ne' two_ne_zero]
    ring
  have h : lift (fun i ↦ decide (3 ∣ i)) = (1 / 2, 1 / 2) := by
    apply ext_coordinates
    · rw [unstable_lift, hf', unstable_apply, inv_goldenRatio_eq_sub_one]
      ring
    · rw [stable_lift, hs', stable_apply, inv_goldenRatio_eq_sub_one]
      ring
  rw [toralPoint, h, proj_apply]

/-! ### The numbers of codes and of fixed points -/

/-- The number of points fixed by `F^k`, `0 < k`, is `L k - 1 - (-1) ^ k`. -/
theorem ncard_ptsOfPeriod {k : ℕ} (hk : 0 < k) :
    ((ptsOfPeriod (fibMap : Torus → Torus) k).ncard : ℤ) = lucas k - 1 - (-1) ^ k := by
  rw [ncard_ptsOfPeriod_eq_natAbs_det hk, natAbs_det_add hk]

/-- For odd `k` the number of points fixed by `F^k` is the Lucas number `L k`. -/
theorem ncard_ptsOfPeriod_of_odd {k : ℕ} (hk : Odd k) :
    (ptsOfPeriod (fibMap : Torus → Torus) k).ncard = lucas k := by
  have h := ncard_ptsOfPeriod hk.pos
  rw [hk.neg_one_pow] at h
  omega

/-- For even `k > 0` the number of points fixed by `F^k` is `L k - 2`. -/
theorem ncard_ptsOfPeriod_of_even {k : ℕ} (hk : 0 < k) (h : Even k) :
    (ptsOfPeriod (fibMap : Torus → Torus) k).ncard = lucas k - 2 := by
  have h' := ncard_ptsOfPeriod hk
  rw [h.neg_one_pow] at h'
  omega

/-- The sequences in `periodicCodes k` which do not have period two are finite in number, and there
is one of them less than there are points fixed by `F^k`. -/
theorem ncard_not_periodic_two_add_one {k : ℕ} (hk : 0 < k) :
    {d ∈ periodicCodes k | ¬ Periodic d 2}.Finite ∧
      {d ∈ periodicCodes k | ¬ Periodic d 2}.ncard + 1 =
        (ptsOfPeriod (fibMap : Torus → Torus) k).ncard := by
  have hb := bijOn_toralPoint hk
  have hf := finite_ptsOfPeriod hk
  have h0 : (0 : Torus) ∈ ptsOfPeriod fibMap k := iterate_map_zero fibMap k
  refine ⟨Finite.of_finite_image ?_ hb.injOn, ?_⟩
  · rw [hb.image_eq]
    exact hf.sdiff
  · rw [hb.ncard_eq]
    exact ncard_sdiff_singleton_add_one h0 hf

/-- For `0 < k` there are finitely many `k`-periodic sequences without two adjacent ones, and their
number is the Lucas number `L k`. -/
theorem finite_and_ncard_periodicCodes {k : ℕ} (hk : 0 < k) :
    (periodicCodes k).Finite ∧ (periodicCodes k).ncard = lucas k := by
  obtain ⟨hf, hc⟩ := ncard_not_periodic_two_add_one hk
  have e : periodicCodes k =
      {d ∈ periodicCodes k | ¬ Periodic d 2} ∪ {d ∈ periodicCodes k | toralPoint d = 0} := by
    ext d
    constructor
    · intro hd
      by_cases h : Periodic d 2
      · exact Or.inr ⟨hd, (toralPoint_eq_zero_iff hd.1).2 h⟩
      · exact Or.inl ⟨hd, h⟩
    · rintro (hd | hd) <;> exact hd.1
  have disj : Disjoint {d ∈ periodicCodes k | ¬ Periodic d 2}
      {d ∈ periodicCodes k | toralPoint d = 0} :=
    disjoint_left.2 fun d hd hd' ↦ hd.2 ((toralPoint_eq_zero_iff hd.1.1).1 hd'.2)
  rcases Nat.even_or_odd k with h | h
  · have h₁ : (fun _ : ℤ ↦ false) ≠ fun i ↦ decide (Even i) := fun h ↦ by simpa using congrFun h 0
    have h₂ : (fun _ : ℤ ↦ false) ≠ fun i ↦ decide (Odd i) := fun h ↦ by simpa using congrFun h 1
    have h₃ : (fun i : ℤ ↦ decide (Even i)) ≠ fun i ↦ decide (Odd i) :=
      fun h ↦ by simpa using congrFun h 0
    rw [periodicCodes_fiber_zero_of_even h] at e disj
    refine ⟨e ▸ hf.union (toFinite _), ?_⟩
    rw [e, ncard_union_eq disj hf (toFinite _), ncard_insert_of_notMem (by simp [h₁, h₂]),
      ncard_pair h₃]
    rw [ncard_ptsOfPeriod_of_even hk h] at hc
    have := two_lt_lucas hk h
    omega
  · rw [periodicCodes_fiber_zero_of_odd h] at e disj
    refine ⟨e ▸ hf.union (toFinite _), ?_⟩
    rw [e, ncard_union_eq disj hf (toFinite _), ncard_singleton, hc, ncard_ptsOfPeriod_of_odd h]

/-- For `0 < k` the number of `k`-periodic sequences without two adjacent ones is the Lucas number
`L k`. -/
theorem ncard_periodicCodes {k : ℕ} (hk : 0 < k) : (periodicCodes k).ncard = lucas k :=
  (finite_and_ncard_periodicCodes hk).2

end GoldenToralCoding
