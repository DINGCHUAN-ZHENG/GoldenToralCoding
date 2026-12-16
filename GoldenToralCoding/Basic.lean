/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.Instances.AddCircle.Real

/-!
# The Fibonacci automorphism and its eigen-coordinates

For every commutative group `G` the map `F (x, y) = (x + y, x)` is an automorphism of `G × G`
(`fibMap`). It is used for `G = ℝ`, for the torus `G = ℝ/ℤ`, and it commutes with the projection
`proj : ℝ × ℝ → ℝ/ℤ × ℝ/ℤ`.

On the plane `F` has the eigenvalues `φ` (the golden ratio) and `ψ = -φ⁻¹`. The corresponding
linear coordinates are

* `unstable (x, y) = x + φ⁻¹ y`, which `F` multiplies by `φ`;
* `stable (x, y) = φ y - x`, which `F` multiplies by `-φ⁻¹`.

Since `φ` is irrational, an integral vector is determined by either coordinate. This has the
consequence `eq_intCast_of_unstable_eq` and `eq_intCast_of_stable_eq`: a lift of a periodic point of
the torus which has one coordinate in common with an integral vector is equal to this vector.
-/

@[expose] public section

noncomputable section

open Function Real
open scoped goldenRatio

namespace GoldenToralCoding

/-! ### The automorphism -/

/-- The Fibonacci automorphism `(x, y) ↦ (x + y, x)` of `G × G`. -/
def fibMap {G : Type*} [AddCommGroup G] : G × G ≃+ G × G where
  toFun z := (z.1 + z.2, z.1)
  invFun z := (z.2, z.1 - z.2)
  left_inv z := by simp
  right_inv z := by simp
  map_add' z w := by ext <;> simp [add_add_add_comm]

/-- The defining formula of the Fibonacci automorphism. -/
theorem fibMap_apply {G : Type*} [AddCommGroup G] (z : G × G) : fibMap z = (z.1 + z.2, z.1) := rfl

/-- The torus `ℝ/ℤ × ℝ/ℤ`. -/
abbrev Torus : Type := UnitAddCircle × UnitAddCircle

/-- The projection from the plane to the torus. -/
def proj : ℝ × ℝ →+ Torus where
  toFun z := ((z.1 : UnitAddCircle), (z.2 : UnitAddCircle))
  map_zero' := by simp
  map_add' z w := by simp

/-- The projection reduces both coordinates modulo one. -/
theorem proj_apply (z : ℝ × ℝ) : proj z = ((z.1 : UnitAddCircle), (z.2 : UnitAddCircle)) := rfl

/-- The projection is onto. -/
theorem proj_surjective : Surjective proj := by
  rintro ⟨x, y⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact ⟨(a, b), rfl⟩

/-- The kernel of the projection is the lattice of integral vectors. -/
theorem proj_eq_zero_iff {z : ℝ × ℝ} : proj z = 0 ↔ ∃ a b : ℤ, z = ((a : ℝ), (b : ℝ)) := by
  simp only [proj_apply, Prod.mk_eq_zero, AddCircle.coe_eq_zero_iff, zsmul_one]
  constructor
  · rintro ⟨⟨a, ha⟩, b, hb⟩
    exact ⟨a, b, Prod.ext ha.symm hb.symm⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨⟨a, rfl⟩, b, rfl⟩

/-- Two vectors have the same projection if and only if they differ by an integral vector. -/
theorem proj_eq_proj_iff {z w : ℝ × ℝ} :
    proj z = proj w ↔ ∃ a b : ℤ, z = w + ((a : ℝ), (b : ℝ)) := by
  rw [← sub_eq_zero, ← map_sub, proj_eq_zero_iff]
  simp only [sub_eq_iff_eq_add']

/-- Integral vectors are sent to the origin. -/
@[simp] theorem proj_intCast (a b : ℤ) : proj ((a : ℝ), (b : ℝ)) = 0 :=
  proj_eq_zero_iff.2 ⟨a, b, rfl⟩

/-- The projection commutes with the Fibonacci automorphisms of the plane and of the torus. -/
theorem proj_fibMap (z : ℝ × ℝ) : proj (fibMap z) = fibMap (proj z) := by
  simp [proj_apply, fibMap_apply]

/-- The projection commutes with the iterates. -/
theorem proj_iterate (k : ℕ) (z : ℝ × ℝ) : proj (fibMap^[k] z) = fibMap^[k] (proj z) :=
  Semiconj.iterate_right (f := proj) proj_fibMap k z

/-! ### Numerical facts about the golden ratio -/

/-- `φ⁻¹ = φ - 1`. -/
theorem inv_goldenRatio_eq_sub_one : φ⁻¹ = φ - 1 := by
  rw [inv_goldenRatio]
  linarith [goldenRatio_add_goldenConj]

/-- `φ * φ⁻¹ = 1`. -/
theorem goldenRatio_mul_inv : φ * φ⁻¹ = 1 := mul_inv_cancel₀ goldenRatio_ne_zero

/-- `φ⁻¹ * φ⁻¹ = 1 - φ⁻¹`. -/
theorem inv_goldenRatio_mul_self : φ⁻¹ * φ⁻¹ = 1 - φ⁻¹ := by
  rw [inv_goldenRatio_eq_sub_one]
  linear_combination goldenRatio_sq

/-- `3 / 2 < φ`. -/
theorem three_halves_lt_goldenRatio : 3 / 2 < φ := by
  nlinarith [goldenRatio_sq, one_lt_goldenRatio]

/-- `0 < φ⁻¹`. -/
theorem inv_goldenRatio_pos : 0 < φ⁻¹ := inv_pos.2 goldenRatio_pos

/-- `φ⁻¹ < 1`. -/
theorem inv_goldenRatio_lt_one : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ one_lt_goldenRatio

/-- If `a + φ b = 0` for integers `a` and `b`, then both are zero. -/
theorem eq_zero_of_add_goldenRatio_mul_eq_zero {a b : ℤ} (h : (a : ℝ) + φ * b = 0) :
    a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb
    exact ((goldenRatio_irrational.mul_intCast hb).intCast_add a).ne_zero h
  subst hb
  exact ⟨by simpa using h, rfl⟩

/-! ### Eigen-coordinates -/

/-- The unstable coordinate `x + φ⁻¹ y`. -/
def unstable : ℝ × ℝ →+ ℝ where
  toFun z := z.1 + φ⁻¹ * z.2
  map_zero' := by simp
  map_add' z w := by simp only [Prod.fst_add, Prod.snd_add]; ring

/-- The stable coordinate `φ y - x`. -/
def stable : ℝ × ℝ →+ ℝ where
  toFun z := φ * z.2 - z.1
  map_zero' := by simp
  map_add' z w := by simp only [Prod.fst_add, Prod.snd_add]; ring

/-- The defining formula of the unstable coordinate. -/
theorem unstable_apply (z : ℝ × ℝ) : unstable z = z.1 + φ⁻¹ * z.2 := rfl

/-- The defining formula of the stable coordinate. -/
theorem stable_apply (z : ℝ × ℝ) : stable z = φ * z.2 - z.1 := rfl

/-- The unstable coordinate of a horizontal vector. -/
@[simp] theorem unstable_horizontal (a : ℝ) : unstable (a, 0) = a := by simp [unstable_apply]

/-- The stable coordinate of a horizontal vector. -/
@[simp] theorem stable_horizontal (a : ℝ) : stable (a, 0) = -a := by simp [stable_apply]

/-- The automorphism multiplies the unstable coordinate by `φ`. -/
theorem unstable_fibMap (z : ℝ × ℝ) : unstable (fibMap z) = φ * unstable z := by
  simp only [unstable_apply, fibMap_apply]
  linear_combination z.1 * inv_goldenRatio_eq_sub_one - z.2 * goldenRatio_mul_inv

/-- The automorphism multiplies the stable coordinate by `-φ⁻¹`. -/
theorem stable_fibMap (z : ℝ × ℝ) : stable (fibMap z) = -φ⁻¹ * stable z := by
  simp only [stable_apply, fibMap_apply]
  linear_combination z.2 * goldenRatio_mul_inv - z.1 * inv_goldenRatio_eq_sub_one

/-- The `k`-th iterate multiplies the unstable coordinate by `φ ^ k`. -/
theorem unstable_iterate (k : ℕ) (z : ℝ × ℝ) : unstable (fibMap^[k] z) = φ ^ k * unstable z := by
  induction k with
  | zero => simp
  | succ k ih => rw [iterate_succ_apply', unstable_fibMap, ih, pow_succ']; ring

/-- The `k`-th iterate multiplies the stable coordinate by `(-φ⁻¹) ^ k`. -/
theorem stable_iterate (k : ℕ) (z : ℝ × ℝ) : stable (fibMap^[k] z) = (-φ⁻¹) ^ k * stable z := by
  induction k with
  | zero => simp
  | succ k ih => rw [iterate_succ_apply', stable_fibMap, ih, pow_succ']; ring

/-- The sum of the two coordinates is `(φ + φ⁻¹) y`. -/
theorem unstable_add_stable (z : ℝ × ℝ) : unstable z + stable z = (φ + φ⁻¹) * z.2 := by
  rw [unstable_apply, stable_apply]
  ring

/-- A vector is determined by its two eigen-coordinates. -/
theorem ext_coordinates {z w : ℝ × ℝ} (hu : unstable z = unstable w) (hs : stable z = stable w) :
    z = w := by
  have h := unstable_add_stable z
  rw [hu, hs, unstable_add_stable] at h
  have hy : z.2 = w.2 :=
    (mul_left_cancel₀ (add_pos goldenRatio_pos inv_goldenRatio_pos).ne' h).symm
  refine Prod.ext ?_ hy
  rw [unstable_apply, unstable_apply, hy] at hu
  exact add_right_cancel hu

/-- `√5 = φ + φ⁻¹`. -/
theorem sqrt_five_eq : √5 = φ + φ⁻¹ := by
  rw [inv_goldenRatio, ← sub_eq_add_neg, goldenRatio_sub_goldenConj]

/-- The vector with unstable coordinate `u` and stable coordinate `s`. -/
def ofCoordinates (u s : ℝ) : ℝ × ℝ := (u - φ⁻¹ * ((u + s) / √5), (u + s) / √5)

/-- The unstable coordinate of `ofCoordinates u s` is `u`. -/
@[simp] theorem unstable_ofCoordinates (u s : ℝ) : unstable (ofCoordinates u s) = u := by
  simp [unstable_apply, ofCoordinates]

/-- The stable coordinate of `ofCoordinates u s` is `s`. -/
@[simp] theorem stable_ofCoordinates (u s : ℝ) : stable (ofCoordinates u s) = s := by
  have h : (φ + φ⁻¹) * ((u + s) / √5) = u + s := by
    rw [← sqrt_five_eq]
    exact mul_div_cancel₀ _ (by positivity)
  rw [stable_apply, ofCoordinates]
  linear_combination h

/-- An integral vector with unstable coordinate zero is zero. -/
theorem eq_zero_of_unstable_intCast {a b : ℤ} (h : unstable ((a : ℝ), (b : ℝ)) = 0) :
    a = 0 ∧ b = 0 := by
  rw [unstable_apply, inv_goldenRatio_eq_sub_one] at h
  obtain ⟨h₁, h₂⟩ := eq_zero_of_add_goldenRatio_mul_eq_zero (a := a - b) (b := b)
    (by push_cast; linear_combination h)
  omega

/-- An integral vector with stable coordinate zero is zero. -/
theorem eq_zero_of_stable_intCast {a b : ℤ} (h : stable ((a : ℝ), (b : ℝ)) = 0) :
    a = 0 ∧ b = 0 := by
  rw [stable_apply] at h
  obtain ⟨h₁, h₂⟩ := eq_zero_of_add_goldenRatio_mul_eq_zero (a := -a) (b := b)
    (by push_cast; linear_combination h)
  omega

/-- For `0 < k` no power of `φ` with exponent `k` is one. -/
theorem goldenRatio_pow_ne_one {k : ℕ} (hk : 0 < k) : φ ^ k ≠ 1 :=
  (one_lt_pow₀ one_lt_goldenRatio hk.ne').ne'

/-- For `0 < k` the number `(-φ⁻¹) ^ k` is not one. -/
theorem neg_inv_goldenRatio_pow_ne_one {k : ℕ} (hk : 0 < k) : (-φ⁻¹) ^ k ≠ 1 := by
  intro h
  have := congrArg abs h
  rw [abs_pow, abs_neg, abs_of_pos inv_goldenRatio_pos, abs_one] at this
  exact (pow_lt_one₀ inv_goldenRatio_pos.le inv_goldenRatio_lt_one hk.ne').ne this

/-- The only fixed point of an iterate with positive exponent in the plane is the origin. -/
theorem eq_zero_of_iterate_eq {k : ℕ} (hk : 0 < k) {z : ℝ × ℝ} (h : fibMap^[k] z = z) : z = 0 := by
  have hu := unstable_iterate k z
  have hs := stable_iterate k z
  rw [h] at hu hs
  apply ext_coordinates
  · rw [map_zero]
    by_contra h0
    exact goldenRatio_pow_ne_one hk (mul_right_cancel₀ h0 (by rw [← hu, one_mul]))
  · rw [map_zero]
    by_contra h0
    exact neg_inv_goldenRatio_pow_ne_one hk (mul_right_cancel₀ h0 (by rw [← hs, one_mul]))

/-- Let `z` be a lift of a point fixed by `F^k`, `0 < k`. If `z` and an integral vector have the
same unstable coordinate, then they are equal. -/
theorem eq_intCast_of_unstable_eq {k : ℕ} (hk : 0 < k) {z : ℝ × ℝ}
    (hz : IsPeriodicPt fibMap k (proj z)) {a b : ℤ}
    (h : unstable z = unstable ((a : ℝ), (b : ℝ))) : z = ((a : ℝ), (b : ℝ)) := by
  set w : ℝ × ℝ := ((a : ℝ), (b : ℝ)) with hw
  have h0 : unstable (z - w) = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨m, n, hmn⟩ : ∃ m n : ℤ, fibMap^[k] (z - w) - (z - w) = ((m : ℝ), (n : ℝ)) := by
    apply proj_eq_zero_iff.1
    have hzw : proj (z - w) = proj z := by rw [map_sub, hw, proj_intCast, sub_zero]
    rw [map_sub, proj_iterate, hzw, hz.eq, sub_self]
  have h1 : unstable ((m : ℝ), (n : ℝ)) = 0 := by
    rw [← hmn, map_sub, unstable_iterate, h0, mul_zero, sub_zero]
  obtain ⟨rfl, rfl⟩ := eq_zero_of_unstable_intCast h1
  refine sub_eq_zero.1 (eq_zero_of_iterate_eq hk (sub_eq_zero.1 (hmn.trans ?_)))
  simp

/-- Let `z` be a lift of a point fixed by `F^k`, `0 < k`. If `z` and an integral vector have the
same stable coordinate, then they are equal. -/
theorem eq_intCast_of_stable_eq {k : ℕ} (hk : 0 < k) {z : ℝ × ℝ}
    (hz : IsPeriodicPt fibMap k (proj z)) {a b : ℤ}
    (h : stable z = stable ((a : ℝ), (b : ℝ))) : z = ((a : ℝ), (b : ℝ)) := by
  set w : ℝ × ℝ := ((a : ℝ), (b : ℝ)) with hw
  have h0 : stable (z - w) = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨m, n, hmn⟩ : ∃ m n : ℤ, fibMap^[k] (z - w) - (z - w) = ((m : ℝ), (n : ℝ)) := by
    apply proj_eq_zero_iff.1
    have hzw : proj (z - w) = proj z := by rw [map_sub, hw, proj_intCast, sub_zero]
    rw [map_sub, proj_iterate, hzw, hz.eq, sub_self]
  have h1 : stable ((m : ℝ), (n : ℝ)) = 0 := by
    rw [← hmn, map_sub, stable_iterate, h0, mul_zero, sub_zero]
  obtain ⟨rfl, rfl⟩ := eq_zero_of_stable_intCast h1
  refine sub_eq_zero.1 (eq_zero_of_iterate_eq hk (sub_eq_zero.1 (hmn.trans ?_)))
  simp

end GoldenToralCoding
