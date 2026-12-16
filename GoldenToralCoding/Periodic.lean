/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import GoldenToralCoding.Coding
public import GoldenToralCoding.FundamentalDomain
public import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Periodic points and periodic codes

* `toralPoint_eq_zero_iff`: a sequence without two adjacent ones is sent to the origin if and only
  if it has period two. There are three such sequences, see `periodic_two_iff`.
* `eq_itinerary_of_isPeriodicPt`: if a sequence without adjacent ones maps to a periodic
  point `x ≠ 0`, its digit at index `i` is one if and only if the lift of `F ^ i x` to the fundamental
  domain lies in the second rectangle.
* `toralPoint_itinerary`: conversely every periodic point `x ≠ 0` is the point of its itinerary.

The reason is that the orbit of a periodic point `x ≠ 0` does not meet the boundary of the two
rectangles (`domainLift_mem_openRectangle`). The sides of the rectangles lie on lines
`unstable = c` or `stable = c` through integral vectors, and by the irrationality of `φ` the only
periodic point with a lift on such a line is the origin.
-/

@[expose] public section

noncomputable section

open Function Real Set SymbolicDynamics.FullShift
open scoped goldenRatio

namespace GoldenToralCoding

/-! ### Two-sided orbits -/

/-- The Fibonacci automorphism of the torus as a permutation. Its integral powers give the two-sided
orbits. -/
def fibPerm : Equiv.Perm Torus := fibMap.toEquiv

/-- The permutation is the Fibonacci automorphism. -/
@[simp] theorem fibPerm_apply (x : Torus) : fibPerm x = fibMap x := rfl

/-- The next point of a two-sided orbit. -/
theorem fibPerm_zpow_add_one (i : ℤ) (x : Torus) :
    (fibPerm ^ (i + 1)) x = fibMap ((fibPerm ^ i) x) := by
  rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply, fibPerm_apply]

/-- For natural exponents the powers of the permutation are the iterates of the automorphism. -/
theorem fibPerm_pow_apply (k : ℕ) (x : Torus) : (fibPerm ^ k) x = fibMap^[k] x := by
  rw [← Equiv.Perm.iterate_eq_pow]
  rfl

/-- The shift by `i : ℤ` corresponds to the `i`-th power of the automorphism. -/
theorem toralPoint_shift_zpow (d : ℤ → Bool) (i : ℤ) :
    toralPoint (shift i d) = (fibPerm ^ i) (toralPoint d) := by
  have step (i : ℤ) : toralPoint (shift (i + 1) d) = fibPerm (toralPoint (shift i d)) := by
    rw [shift_add, toralPoint_shift, fibPerm_apply]
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih => rw [step, ih, fibPerm_zpow_add_one, fibPerm_apply]
  | pred i ih =>
    apply fibPerm.injective
    rw [← step, fibPerm_apply, ← fibPerm_zpow_add_one, sub_add_cancel, ih]

/-- The powers of the automorphism preserve the points fixed by `F^k`. -/
theorem isPeriodicPt_zpow {k : ℕ} {x : Torus} (hx : IsPeriodicPt fibMap k x) (i : ℤ) :
    IsPeriodicPt fibMap k ((fibPerm ^ i) x) := by
  rw [IsPeriodicPt, IsFixedPt, ← fibPerm_pow_apply] at hx ⊢
  rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, add_comm, zpow_add,
    Equiv.Perm.mul_apply, zpow_natCast, hx]

/-- The origin is the only point whose orbit contains the origin. -/
theorem fibPerm_zpow_eq_zero_iff {x : Torus} {i : ℤ} : (fibPerm ^ i) x = 0 ↔ x = 0 := by
  have h : (fibPerm ^ i) 0 = 0 :=
    IsFixedPt.perm_zpow (map_zero fibMap : fibPerm 0 = 0) i
  exact (fibPerm ^ i).injective.eq_iff' h

/-- The only point of the torus fixed by `F^2` is the origin. -/
theorem eq_zero_of_isPeriodicPt_two {x : Torus} (hx : IsPeriodicPt fibMap 2 x) : x = 0 := by
  have h : fibMap (fibMap x) = x := hx
  rw [fibMap_apply, fibMap_apply] at h
  have h₁ : x.1 = 0 := by simpa using congrArg Prod.snd h
  have h₂ : x.1 + x.2 + x.1 = x.1 := congrArg Prod.fst h
  rw [h₁, zero_add, add_zero] at h₂
  exact Prod.ext h₁ h₂

/-! ### The sequences sent to the origin -/

/-- For a sequence without adjacent ones sent to the origin, the lift is `(1, 0)` if the digit
with index `0` is one, and `(0, 0)` or `(0, 1)` otherwise. -/
theorem lift_of_toralPoint_eq_zero {d : ℤ → Bool} (hd : d ∈ goldenMeanShift)
    (h : toralPoint d = 0) :
    d 0 = true ∧ lift d = (1, 0) ∨ d 0 = false ∧ (lift d = (0, 0) ∨ lift d = (0, 1)) := by
  have q0 := inv_goldenRatio_pos
  have q1 := inv_goldenRatio_lt_one
  have qe := inv_goldenRatio_eq_sub_one
  have g := three_halves_lt_goldenRatio
  obtain ⟨a, b, hab⟩ := proj_eq_zero_iff.1 h
  have hu : future d = a + φ⁻¹ * b := by rw [← unstable_lift, hab, unstable_apply]
  have hs : past d = φ * b - a := by rw [← stable_lift, hab, stable_apply]
  have u0 := future_nonneg d
  have u1 := future_le_one hd
  obtain ⟨s0, s1⟩ := past_mem d
  have sum : future d + past d = (φ + φ⁻¹) * b := by rw [hu, hs]; ring
  have b0 : 0 ≤ b := by
    by_contra! hb
    have hb' : (b : ℝ) ≤ -1 := by exact_mod_cast (by omega : b ≤ -1)
    have := mul_le_mul_of_nonneg_left hb' (add_pos goldenRatio_pos q0).le
    linarith
  have b1 : b ≤ 1 := by
    by_contra! hb
    have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
    have := mul_le_mul_of_nonneg_left hb' (add_pos goldenRatio_pos q0).le
    linarith
  rw [hab]
  obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  · simp only [Int.cast_zero, mul_zero, add_zero] at hu
    rw [hu] at u0 u1
    have a0 : 0 ≤ a := by exact_mod_cast u0
    have a1 : a ≤ 1 := by exact_mod_cast u1
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · right
      refine ⟨?_, by simp⟩
      cases h' : d 0 with
      | false => rfl
      | true =>
        have := le_future_of_eq_true h'
        rw [hu, Int.cast_zero] at this
        linarith
    · left
      refine ⟨?_, by simp⟩
      cases h' : d 0 with
      | true => rfl
      | false =>
        have := future_le_of_eq_false hd h'
        rw [hu, Int.cast_one] at this
        linarith
  · simp only [Int.cast_one, mul_one] at hu hs
    rw [hu] at u0 u1
    have a0 : (-1 : ℤ) < a := by exact_mod_cast (by linarith : (-1 : ℝ) < a)
    have a1 : a < (1 : ℤ) := by exact_mod_cast (by linarith : (a : ℝ) < 1)
    obtain rfl : a = 0 := by omega
    right
    refine ⟨?_, by simp⟩
    cases h' : d 0 with
    | false => rfl
    | true =>
      have := past_le_of_eq_true hd h'
      rw [hs, Int.cast_zero, sub_zero] at this
      linarith

/-- A sequence without two adjacent ones is sent to the origin if and only if it has period two. -/
theorem toralPoint_eq_zero_iff {d : ℤ → Bool} (hd : d ∈ goldenMeanShift) :
    toralPoint d = 0 ↔ Periodic d 2 := by
  constructor
  · intro h i
    -- Pass to the sequence with first digit `d i`.
    have key : ∀ e ∈ goldenMeanShift, toralPoint e = 0 → e 2 = e 0 := by
      intro e he h
      have he₁ := shift_mem_goldenMeanShift he 1
      have h₁ : toralPoint (shift 1 e) = 0 := by rw [toralPoint_shift, h, map_zero]
      have h₂ : toralPoint (shift 1 (shift 1 e)) = 0 := by rw [toralPoint_shift, h₁, map_zero]
      have l₀ := lift_of_toralPoint_eq_zero he h
      have l₂ := lift_of_toralPoint_eq_zero (shift_mem_goldenMeanShift he₁ 1) h₂
      rw [lift_shift, lift_shift] at l₂
      have s₁ : shift 1 e 0 = e 1 := by simp
      have s₂ : shift 1 (shift 1 e) 0 = e 2 := by simp
      rw [s₁, s₂] at l₂
      have a₀ : e 0 = true → e 1 = false := he 0
      have a₁ : e 1 = true → e 2 = false := he 1
      cases h0 : e 0 <;> cases h1 : e 1 <;> cases h2 : e 2 <;>
        simp_all [fibMap_apply, Prod.ext_iff]
      rcases l₀ with l₀ | l₀ <;> simp [l₀] at l₂
    have := key (shift i d) (shift_mem_goldenMeanShift hd i)
      (by rw [toralPoint_shift_zpow, h, fibPerm_zpow_eq_zero_iff])
    simpa using this
  · intro h
    exact eq_zero_of_isPeriodicPt_two (isPeriodicPt_toralPoint (k := 2) (by exact_mod_cast h))

/-- There are exactly three sequences of period two without two adjacent ones: the zero sequence and
the two alternating sequences. -/
theorem periodic_two_iff {d : ℤ → Bool} :
    d ∈ goldenMeanShift ∧ Periodic d 2 ↔
      d = (fun _ ↦ false) ∨ d = (fun i ↦ decide (Even i)) ∨ d = (fun i ↦ decide (Odd i)) := by
  constructor
  · rintro ⟨hd, h⟩
    have even (j : ℤ) : d (2 * j) = d 0 := by simpa [mul_comm] using h.int_mul j 0
    have odd (j : ℤ) : d (2 * j + 1) = d 1 := by
      simpa [mul_comm, add_comm] using h.int_mul j 1
    have h₀ : d 0 = true → d 1 = false := hd 0
    have key (a b : Bool) (ha : d 0 = a) (hb : d 1 = b) :
        d = fun i ↦ if Even i then a else b := by
      funext i
      rcases Int.even_or_odd' i with ⟨j, rfl | rfl⟩
      · simp [even, ha]
      · simp [odd, hb]
    cases ha : d 0 <;> cases hb : d 1
    · exact Or.inl ((key _ _ ha hb).trans (by simp))
    · refine Or.inr (Or.inr ((key _ _ ha hb).trans ?_))
      funext i
      by_cases hi : Even i <;> simp [hi, ← Int.not_even_iff_odd]
    · refine Or.inr (Or.inl ((key _ _ ha hb).trans ?_))
      funext i
      by_cases hi : Even i <;> simp [hi]
    · simp [h₀ ha] at hb
  · rintro (rfl | rfl | rfl)
    · exact ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩
    · refine ⟨fun i hi ↦ ?_, fun i ↦ ?_⟩
      · simpa [parity_simps] using hi
      · simp [parity_simps]
    · refine ⟨fun i hi ↦ ?_, fun i ↦ ?_⟩
      · simpa [parity_simps] using hi
      · simp [parity_simps]

/-! ### Reading the digits from the orbit -/

/-- The lift of a periodic point `x ≠ 0` to the fundamental domain lies in the interior of one of
the two rectangles. -/
theorem domainLift_mem_openRectangle {k : ℕ} (hk : 0 < k) {x : Torus}
    (hx : IsPeriodicPt fibMap k x) (h0 : x ≠ 0) : domainLift x ∈ openRectangle (digitAt x) := by
  have hz : IsPeriodicPt fibMap k (proj (domainLift x)) := by rwa [proj_domainLift]
  have hu (a b : ℤ) : unstable (domainLift x) ≠ unstable ((a : ℝ), (b : ℝ)) := fun h ↦ h0 (by
    rw [← proj_domainLift x, eq_intCast_of_unstable_eq hk hz h, proj_intCast])
  have hs (a b : ℤ) : stable (domainLift x) ≠ stable ((a : ℝ), (b : ℝ)) := fun h ↦ h0 (by
    rw [← proj_domainLift x, eq_intCast_of_stable_eq hk hz h, proj_intCast])
  have u0 : unstable (domainLift x) ≠ 0 := by simpa using hu 0 0
  have uq : unstable (domainLift x) ≠ φ⁻¹ := by simpa [unstable_apply ((0 : ℝ), _)] using hu 0 1
  have s0 : stable (domainLift x) ≠ -1 := by simpa using hs 1 0
  have h := domainLift_mem_rectangle x
  cases hb : digitAt x with
  | false =>
    rw [hb] at h
    exact ⟨⟨lt_of_le_of_ne h.1.1 u0.symm, h.1.2⟩, lt_of_le_of_ne h.2.1 s0.symm, h.2.2⟩
  | true =>
    rw [hb] at h
    exact ⟨⟨lt_of_le_of_ne h.1.1 uq.symm, h.1.2⟩, lt_of_le_of_ne h.2.1 s0.symm, h.2.2⟩

/-- If a sequence without two adjacent ones is sent to a periodic point other than the origin, then
its lift lies in the open rectangle with label `d 0`. -/
theorem lift_mem_openRectangle {k : ℕ} (hk : 0 < k) {d : ℤ → Bool} (hd : d ∈ goldenMeanShift)
    (hx : IsPeriodicPt fibMap k (toralPoint d)) (h0 : toralPoint d ≠ 0) :
    lift d ∈ openRectangle (d 0) := by
  have hu (a b : ℤ) : future d ≠ unstable ((a : ℝ), (b : ℝ)) := fun h ↦ h0 (by
    rw [toralPoint, eq_intCast_of_unstable_eq hk hx ((unstable_lift d).trans h), proj_intCast])
  have hs (a b : ℤ) : past d ≠ stable ((a : ℝ), (b : ℝ)) := fun h ↦ h0 (by
    rw [toralPoint, eq_intCast_of_stable_eq hk hx ((stable_lift d).trans h), proj_intCast])
  have u0 : future d ≠ 0 := by simpa using hu 0 0
  have u1 : future d ≠ 1 := by simpa using hu 1 0
  have uq : future d ≠ φ⁻¹ := by simpa [unstable_apply ((0 : ℝ), _)] using hu 0 1
  have s0 : past d ≠ -1 := by simpa using hs 1 0
  have s1 : past d ≠ φ := by simpa [stable_apply ((0 : ℝ), _)] using hs 0 1
  have sq : past d ≠ φ⁻¹ := by
    have h := hs 1 1
    rwa [stable_apply, Int.cast_one, mul_one, ← inv_goldenRatio_eq_sub_one] at h
  have bs := past_mem d
  cases h : d 0 with
  | false =>
    refine ⟨?_, ?_⟩
    · rw [unstable_lift]
      exact ⟨lt_of_le_of_ne (future_nonneg d) u0.symm,
        lt_of_le_of_ne (future_le_of_eq_false hd h) uq⟩
    · rw [stable_lift]
      exact ⟨lt_of_le_of_ne bs.1 s0.symm, lt_of_le_of_ne bs.2 s1⟩
  | true =>
    refine ⟨?_, ?_⟩
    · rw [unstable_lift]
      exact ⟨lt_of_le_of_ne (le_future_of_eq_true h) uq.symm, lt_of_le_of_ne (future_le_one hd) u1⟩
    · rw [stable_lift]
      exact ⟨lt_of_le_of_ne bs.1 s0.symm, lt_of_le_of_ne (past_le_of_eq_true hd h) sq⟩

/-- The itinerary of a point of the torus: the digit with index `i` is the digit of `F ^ i x`. -/
def itinerary (x : Torus) : ℤ → Bool := fun i ↦ digitAt ((fibPerm ^ i) x)

/-- The defining formula of the itinerary. -/
theorem itinerary_apply (x : Torus) (i : ℤ) : itinerary x i = digitAt ((fibPerm ^ i) x) := rfl

/-- The reading rule: a sequence without two adjacent ones which is sent to a periodic point other
than the origin is the itinerary of this point. -/
theorem eq_itinerary_of_isPeriodicPt {k : ℕ} (hk : 0 < k) {d : ℤ → Bool} (hd : d ∈ goldenMeanShift)
    (hx : IsPeriodicPt fibMap k (toralPoint d)) (h0 : toralPoint d ≠ 0) :
    d = itinerary (toralPoint d) := by
  funext i
  have e := toralPoint_shift_zpow d i
  have h := lift_mem_openRectangle hk (shift_mem_goldenMeanShift hd i)
    (by rw [e]; exact isPeriodicPt_zpow hx i) (by rwa [e, Ne, fibPerm_zpow_eq_zero_iff])
  rw [itinerary_apply, ← e]
  have := digitAt_proj h
  rw [shift_apply, add_zero] at this
  exact this.symm

/-- The itinerary of a point fixed by `F^k` has period `k`. -/
theorem periodic_itinerary {k : ℕ} {x : Torus} (hx : IsPeriodicPt fibMap k x) :
    Periodic (itinerary x) k := fun i ↦ by
  rw [itinerary_apply, itinerary_apply, zpow_add, Equiv.Perm.mul_apply, zpow_natCast,
    fibPerm_pow_apply, hx.eq]

/-- The itinerary of a periodic point other than the origin has no two adjacent ones. -/
theorem itinerary_mem_goldenMeanShift {k : ℕ} (hk : 0 < k) {x : Torus}
    (hx : IsPeriodicPt fibMap k x) (h0 : x ≠ 0) : itinerary x ∈ goldenMeanShift := fun i hi ↦ by
  have h := domainLift_mem_openRectangle hk (isPeriodicPt_zpow hx i)
    (by rwa [Ne, fibPerm_zpow_eq_zero_iff])
  rw [itinerary_apply] at hi ⊢
  rw [hi] at h
  have := digitAt_fibMap_of_mem_openRectangle_true h
  rwa [proj_domainLift, ← fibPerm_zpow_add_one] at this

/-- Every periodic point other than the origin is the point of its itinerary. -/
theorem toralPoint_itinerary {k : ℕ} (hk : 0 < k) {x : Torus} (hx : IsPeriodicPt fibMap k x)
    (h0 : x ≠ 0) : toralPoint (itinerary x) = x := by
  have bound (y : Torus) : |unstable (domainLift y)| ≤ φ ∧ |stable (domainLift y)| ≤ φ := by
    obtain ⟨⟨u0, u1⟩, s0, s1⟩ := bounds_of_mem_domain (domainLift_mem y)
    have g := one_lt_goldenRatio
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  have step (i : ℤ) : domainLift ((fibPerm ^ (i + 1)) x) =
      fibMap (domainLift ((fibPerm ^ i) x)) - (((itinerary x i).toNat : ℝ), 0) := by
    have h := domainLift_mem_openRectangle hk (isPeriodicPt_zpow hx i)
      (by rwa [Ne, fibPerm_zpow_eq_zero_iff])
    have := domainLift_fibMap h
    rwa [proj_domainLift, ← fibPerm_zpow_add_one] at this
  have h := eq_lift_of_bounded (z := fun i ↦ domainLift ((fibPerm ^ i) x))
    (fun i ↦ (bound _).1) (fun i ↦ (bound _).2) step 0
  simp only [zpow_zero, Equiv.Perm.one_apply, shift_zero] at h
  rw [toralPoint, ← h, proj_domainLift]

end GoldenToralCoding
