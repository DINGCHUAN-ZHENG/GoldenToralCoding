/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import GoldenToralCoding.Basic

/-!
# A fundamental domain made of two rectangles

In the eigen-coordinates `(unstable, stable)` consider the half-open rectangles

* `rectangle false = [0, φ⁻¹) × [-1, φ)` and
* `rectangle true = [φ⁻¹, 1) × [-1, φ⁻¹)`.

Every point of the torus has exactly one lift in their union (`existsUnique_mem_domain`). The label
of the rectangle which contains this lift is the digit `digitAt x` of the point `x`.

If the lift `z` lies in the open rectangle with label `b`, then the lift of `F x` is
`F z - (b, 0)` (`domainLift_fibMap`). The reduced image of the first open rectangle meets both
rectangles. That of the second lies entirely in the first (`mem_openRectangle_false_iff`,
`mem_openRectangle_true_iff`).
-/

@[expose] public section

noncomputable section

open Function Real Set
open scoped goldenRatio

namespace GoldenToralCoding

/-! ### The fundamental domain -/

/-- The two half-open rectangles in eigen-coordinates. -/
def rectangle : Bool → Set (ℝ × ℝ)
  | false => {z | unstable z ∈ Ico 0 φ⁻¹ ∧ stable z ∈ Ico (-1) φ}
  | true => {z | unstable z ∈ Ico φ⁻¹ 1 ∧ stable z ∈ Ico (-1) φ⁻¹}

/-- The union of the two half-open rectangles. -/
def domain : Set (ℝ × ℝ) := rectangle false ∪ rectangle true

/-- The unstable coordinate of a translate by an integral vector. -/
theorem unstable_add_intCast (z : ℝ × ℝ) (a b : ℤ) :
    unstable (z + ((a : ℝ), (b : ℝ))) = unstable z + a + φ⁻¹ * b := by
  rw [map_add, unstable_apply ((a : ℝ), (b : ℝ)), add_assoc]

/-- The stable coordinate of a translate by an integral vector. -/
theorem stable_add_intCast (z : ℝ × ℝ) (a b : ℤ) :
    stable (z + ((a : ℝ), (b : ℝ))) = stable z + φ * b - a := by
  rw [map_add, stable_apply ((a : ℝ), (b : ℝ)), add_sub_assoc]

/-- All points with coordinates in `[0, 1) × [-1, φ⁻¹)` belong to the domain. -/
theorem mem_domain_of_stable_lt {z : ℝ × ℝ} (hu : unstable z ∈ Ico 0 1)
    (hs : stable z ∈ Ico (-1) φ⁻¹) : z ∈ domain := by
  have h : φ⁻¹ < φ := inv_goldenRatio_lt_one.trans one_lt_goldenRatio
  rcases lt_or_ge (unstable z) φ⁻¹ with h' | h'
  · exact Or.inl ⟨⟨hu.1, h'⟩, hs.1, hs.2.trans h⟩
  · exact Or.inr ⟨⟨h', hu.2⟩, hs⟩

/-- Crude bounds for the points of the domain. -/
theorem bounds_of_mem_domain {z : ℝ × ℝ} (hz : z ∈ domain) :
    unstable z ∈ Ico 0 1 ∧ stable z ∈ Ico (-1) φ := by
  have h₀ := inv_goldenRatio_pos
  have h₁ := inv_goldenRatio_lt_one
  have h₂ := one_lt_goldenRatio
  rcases hz with ⟨hu, hs⟩ | ⟨hu, hs⟩
  · exact ⟨⟨hu.1, hu.2.trans h₁⟩, hs⟩
  · exact ⟨⟨h₀.le.trans hu.1, hu.2⟩, hs.1, hs.2.trans (h₁.trans h₂)⟩

/-- Two points of the domain which differ by an integral vector `(a, b)` with `0 ≤ b` agree. -/
theorem eq_zero_of_add_mem_domain {z : ℝ × ℝ} {a b : ℤ} (hz : z ∈ domain)
    (hw : z + ((a : ℝ), (b : ℝ)) ∈ domain) (hb : 0 ≤ b) : a = 0 ∧ b = 0 := by
  have q0 := inv_goldenRatio_pos
  have qe := inv_goldenRatio_eq_sub_one
  have g := three_halves_lt_goldenRatio
  obtain ⟨⟨u0, u1⟩, s0, s1⟩ := bounds_of_mem_domain hz
  obtain ⟨⟨v0, v1⟩, t0, t1⟩ := bounds_of_mem_domain hw
  rw [unstable_add_intCast] at v0 v1
  rw [stable_add_intCast] at t0 t1
  have b1 : b ≤ 1 := by
    by_contra! h
    have h2 : (2 : ℝ) ≤ b := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left h2 (add_pos goldenRatio_pos q0).le
    linarith
  obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  · simp only [Int.cast_zero, mul_zero, add_zero] at v0 v1
    have lo : (-1 : ℤ) < a := by exact_mod_cast (by linarith : (-1 : ℝ) < a)
    have hi : a < (1 : ℤ) := by exact_mod_cast (by linarith : (a : ℝ) < 1)
    omega
  · simp only [Int.cast_one, mul_one] at v0 v1 t0 t1
    have lo : (-2 : ℤ) < a := by
      exact_mod_cast (by linarith [inv_goldenRatio_lt_one] : (-2 : ℝ) < a)
    have hi : a < (1 : ℤ) := by exact_mod_cast (by linarith : (a : ℝ) < 1)
    obtain rfl | rfl : a = -1 ∨ a = 0 := by omega
    · push_cast at t1
      linarith
    · exfalso
      rcases hw with ⟨⟨-, h⟩, -⟩ | ⟨-, -, h⟩
      · rw [unstable_add_intCast] at h
        push_cast at h
        linarith
      · rw [stable_add_intCast] at h
        push_cast at h
        linarith

/-- Every point of the torus has exactly one lift in the union of the two rectangles. -/
theorem existsUnique_mem_domain (x : Torus) : ∃! z, z ∈ domain ∧ proj z = x := by
  have q0 := inv_goldenRatio_pos
  have q1 := inv_goldenRatio_lt_one
  have qe := inv_goldenRatio_eq_sub_one
  apply existsUnique_of_exists_of_unique
  · -- First make `z.2` and then `unstable z` fractional.
    obtain ⟨z, rfl⟩ := proj_surjective x
    obtain ⟨t, ht, t2, tu⟩ : ∃ t, proj t = proj z ∧ t.2 ∈ Ico 0 1 ∧ unstable t ∈ Ico 0 1 := by
      set c := unstable (z + (((0 : ℤ) : ℝ), ((-⌊z.2⌋ : ℤ) : ℝ))) with hc
      refine ⟨z + (((-⌊c⌋ : ℤ) : ℝ), ((-⌊z.2⌋ : ℤ) : ℝ)), ?_, ?_, ?_⟩
      · rw [map_add, proj_intCast, add_zero]
      · have : (z + (((-⌊c⌋ : ℤ) : ℝ), ((-⌊z.2⌋ : ℤ) : ℝ))).2 = Int.fract z.2 := by
          simp [Int.fract, sub_eq_add_neg]
        rw [this]
        exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      · have : unstable (z + (((-⌊c⌋ : ℤ) : ℝ), ((-⌊z.2⌋ : ℤ) : ℝ))) = Int.fract c := by
          rw [unstable_add_intCast] at hc ⊢
          rw [Int.fract]
          push_cast at hc ⊢
          linarith
        rw [this]
        exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have sum := unstable_add_stable t
    have pos : 0 < φ + φ⁻¹ := add_pos goldenRatio_pos q0
    have lo := mul_nonneg pos.le t2.1
    have hi := mul_lt_mul_of_pos_left t2.2 pos
    obtain ⟨u0, u1⟩ := tu
    -- If `t` is above the domain, subtract `(-1, 1)` or `(0, 1)`.
    rcases lt_or_ge (unstable t) φ⁻¹ with left | right
    · rcases lt_or_ge (stable t) φ with below | above
      · exact ⟨t, Or.inl ⟨⟨u0, left⟩, by linarith, below⟩, ht⟩
      · refine ⟨t + (((1 : ℤ) : ℝ), ((-1 : ℤ) : ℝ)), mem_domain_of_stable_lt ?_ ?_, ?_⟩
        · rw [unstable_add_intCast]
          push_cast
          constructor <;> linarith
        · rw [stable_add_intCast]
          push_cast
          constructor <;> linarith
        · rw [map_add, proj_intCast, add_zero, ht]
    · rcases lt_or_ge (stable t) φ⁻¹ with below | above
      · exact ⟨t, Or.inr ⟨⟨right, u1⟩, by linarith, below⟩, ht⟩
      · refine ⟨t + (((0 : ℤ) : ℝ), ((-1 : ℤ) : ℝ)), mem_domain_of_stable_lt ?_ ?_, ?_⟩
        · rw [unstable_add_intCast]
          push_cast
          constructor <;> linarith
        · rw [stable_add_intCast]
          push_cast
          constructor <;> linarith
        · rw [map_add, proj_intCast, add_zero, ht]
  · rintro z w ⟨hz, rfl⟩ ⟨hw, h⟩
    obtain ⟨a, b, rfl⟩ := proj_eq_proj_iff.1 h
    rcases le_total 0 b with hb | hb
    · obtain ⟨rfl, rfl⟩ := eq_zero_of_add_mem_domain hz hw hb
      simp
    · have h' : z = z + ((a : ℝ), (b : ℝ)) + (((-a : ℤ) : ℝ), ((-b : ℤ) : ℝ)) := by
        ext <;> simp
      obtain ⟨ha, hb⟩ := eq_zero_of_add_mem_domain hw (h' ▸ hz) (by omega)
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      simp

/-- The projection is a bijection from the union of the two rectangles to the torus. -/
theorem bijOn_proj_domain : BijOn proj domain univ := by
  refine ⟨mapsTo_univ _ _, fun z hz w hw h ↦ ?_, fun x _ ↦ ?_⟩
  · exact (existsUnique_mem_domain (proj w)).unique ⟨hz, h⟩ ⟨hw, rfl⟩
  · obtain ⟨z, hz, h⟩ := (existsUnique_mem_domain x).exists
    exact ⟨z, hz, h⟩

/-- The lift of a point of the torus to the union of the two rectangles. -/
def domainLift (x : Torus) : ℝ × ℝ := (existsUnique_mem_domain x).choose

/-- The chosen lift belongs to the domain. -/
theorem domainLift_mem (x : Torus) : domainLift x ∈ domain :=
  (existsUnique_mem_domain x).choose_spec.1.1

/-- The chosen lift is a lift. -/
@[simp] theorem proj_domainLift (x : Torus) : proj (domainLift x) = x :=
  (existsUnique_mem_domain x).choose_spec.1.2

/-- The chosen lift of the projection of a point of the domain is the point itself. -/
theorem domainLift_proj {z : ℝ × ℝ} (hz : z ∈ domain) : domainLift (proj z) = z :=
  (existsUnique_mem_domain (proj z)).unique ⟨domainLift_mem _, proj_domainLift _⟩ ⟨hz, rfl⟩

/-- The digit of a point of the torus: one if the unstable coordinate of its lift to the domain is
at least `φ⁻¹`, and zero otherwise. -/
def digitAt (x : Torus) : Bool := decide (φ⁻¹ ≤ unstable (domainLift x))

/-- The chosen lift lies in the rectangle whose label is the digit of the point. -/
theorem domainLift_mem_rectangle (x : Torus) : domainLift x ∈ rectangle (digitAt x) := by
  rcases domainLift_mem x with h | h
  · rwa [digitAt, decide_eq_false (not_le.2 h.1.2)]
  · rwa [digitAt, decide_eq_true h.1.1]

/-! ### The open rectangles and the automorphism -/

/-- The two open rectangles in eigen-coordinates. -/
def openRectangle : Bool → Set (ℝ × ℝ)
  | false => {z | unstable z ∈ Ioo 0 φ⁻¹ ∧ stable z ∈ Ioo (-1) φ}
  | true => {z | unstable z ∈ Ioo φ⁻¹ 1 ∧ stable z ∈ Ioo (-1) φ⁻¹}

/-- The open rectangles are contained in the domain. -/
theorem openRectangle_subset_domain (b : Bool) : openRectangle b ⊆ domain := by
  intro z hz
  cases b with
  | false => exact Or.inl ⟨Ioo_subset_Ico_self hz.1, Ioo_subset_Ico_self hz.2⟩
  | true => exact Or.inr ⟨Ioo_subset_Ico_self hz.1, Ioo_subset_Ico_self hz.2⟩

/-- The digit of a point with a lift in an open rectangle is the label of the rectangle. -/
theorem digitAt_proj {b : Bool} {z : ℝ × ℝ} (hz : z ∈ openRectangle b) : digitAt (proj z) = b := by
  rw [digitAt, domainLift_proj (openRectangle_subset_domain b hz)]
  cases b with
  | false => exact decide_eq_false (not_le.2 hz.1.2)
  | true => exact decide_eq_true hz.1.1.le

/-- The image of the first open rectangle is the rectangle `(0, 1) × (-1, φ⁻¹)`. It lies across
both rectangles. -/
theorem mem_openRectangle_false_iff {z : ℝ × ℝ} :
    z ∈ openRectangle false ↔
      unstable (fibMap z) ∈ Ioo 0 1 ∧ stable (fibMap z) ∈ Ioo (-1) φ⁻¹ := by
  have g := goldenRatio_pos
  have q := inv_goldenRatio_pos
  have m := goldenRatio_mul_inv
  have m' : φ⁻¹ * φ = 1 := by rw [mul_comm, m]
  rw [unstable_fibMap, stable_fibMap]
  simp only [openRectangle, mem_ofPred_eq, mem_Ioo]
  refine and_congr (and_congr (mul_pos_iff_of_pos_left g).symm ?_)
    (and_comm.trans (and_congr ?_ ?_))
  · rw [← m, mul_lt_mul_iff_right₀ g]
  · rw [← mul_lt_mul_iff_right₀ q, m']
    constructor <;> intro h <;> linarith
  · rw [← mul_lt_mul_iff_right₀ q]
    constructor <;> intro h <;> linarith

/-- The image of the second open rectangle, translated by `(-1, 0)`, is the rectangle
`(0, φ⁻¹) × (φ⁻¹, φ)`. It is the upper part of the first rectangle. -/
theorem mem_openRectangle_true_iff {z : ℝ × ℝ} :
    z ∈ openRectangle true ↔
      unstable (fibMap z - (1, 0)) ∈ Ioo 0 φ⁻¹ ∧ stable (fibMap z - (1, 0)) ∈ Ioo φ⁻¹ φ := by
  have g := goldenRatio_pos
  have q := inv_goldenRatio_pos
  have m := goldenRatio_mul_inv
  have e := inv_goldenRatio_eq_sub_one
  have m' := inv_goldenRatio_mul_self
  rw [map_sub, map_sub, unstable_fibMap, stable_fibMap, unstable_horizontal, stable_horizontal]
  simp only [openRectangle, mem_ofPred_eq, mem_Ioo]
  refine and_congr (and_congr ?_ ?_) (and_comm.trans (and_congr ?_ ?_))
  · rw [← mul_lt_mul_iff_right₀ g, m, sub_pos]
  · rw [← mul_lt_mul_iff_right₀ g]
    constructor <;> intro h <;> linarith
  · rw [← mul_lt_mul_iff_right₀ q, m']
    constructor <;> intro h <;> linarith
  · rw [← mul_lt_mul_iff_right₀ q]
    constructor <;> intro h <;> linarith

/-- If `z` lies in the open rectangle with label `b`, then `F z - (b, 0)` lies in the domain. -/
theorem fibMap_sub_mem_domain {b : Bool} {z : ℝ × ℝ} (hz : z ∈ openRectangle b) :
    fibMap z - ((b.toNat : ℝ), 0) ∈ domain := by
  cases b with
  | false =>
    obtain ⟨hu, hs⟩ := mem_openRectangle_false_iff.1 hz
    have e : fibMap z - (((false.toNat : ℕ) : ℝ), 0) = fibMap z := by ext <;> simp
    rw [e]
    exact mem_domain_of_stable_lt (Ioo_subset_Ico_self hu) (Ioo_subset_Ico_self hs)
  | true =>
    obtain ⟨hu, hs⟩ := mem_openRectangle_true_iff.1 hz
    have q := inv_goldenRatio_pos
    rw [Bool.toNat_true, Nat.cast_one]
    exact Or.inl ⟨Ioo_subset_Ico_self hu, by linarith [hs.1], hs.2⟩

/-- The reduction rule: if the lift `z` of a point lies in the open rectangle with label `b`, then
the lift of its image under `F` is `F z - (b, 0)`. -/
theorem domainLift_fibMap {b : Bool} {z : ℝ × ℝ} (hz : z ∈ openRectangle b) :
    domainLift (fibMap (proj z)) = fibMap z - ((b.toNat : ℝ), 0) := by
  have h : proj (fibMap z - ((b.toNat : ℝ), 0)) = fibMap (proj z) := by
    have h₀ : proj ((b.toNat : ℝ), 0) = 0 := by simpa using proj_intCast b.toNat 0
    rw [map_sub, h₀, sub_zero, proj_fibMap]
  rw [← h, domainLift_proj (fibMap_sub_mem_domain hz)]

/-- A lift in the open rectangle with label one gives digit zero at the next step. -/
theorem digitAt_fibMap_of_mem_openRectangle_true {z : ℝ × ℝ} (hz : z ∈ openRectangle true) :
    digitAt (fibMap (proj z)) = false := by
  rw [digitAt, domainLift_fibMap hz, Bool.toNat_true, Nat.cast_one]
  exact decide_eq_false (not_le.2 (mem_openRectangle_true_iff.1 hz).1.2)

end GoldenToralCoding
