/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import GoldenToralCoding.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The number of points fixed by an iterate

The Lucas numbers are `L 0 = 2`, `L 1 = 1` and `L (n + 2) = L n + L (n + 1)`. For the matrix
`A = !![1, 1; 1, 0]` one has `det (A ^ k - 1) = 1 + (-1) ^ k - L k`.

The points of the torus fixed by `F^k`, `0 < k`, are the images of the vectors `z` of the plane for
which `F^k z - z` is integral. Hence they correspond to the cokernel of `A ^ k - 1` on `ℤ²`, whose
order is the absolute value of the determinant (`ncard_ptsOfPeriod_eq_natAbs_det`).
-/

@[expose] public section

noncomputable section

open Function Real Matrix
open scoped goldenRatio

namespace GoldenToralCoding

/-! ### Lucas numbers -/

/-- The Lucas numbers `2, 1, 3, 4, 7, 11, 18, …`, defined like Mathlib's `Nat.fib` by iterating
`(a, b) ↦ (b, a + b)`. -/
def lucas (n : ℕ) : ℕ := ((fun p : ℕ × ℕ ↦ (p.2, p.1 + p.2))^[n] (2, 1)).1

/-- The first Lucas number is two. -/
@[simp] theorem lucas_zero : lucas 0 = 2 := rfl

/-- The second Lucas number is one. -/
@[simp] theorem lucas_one : lucas 1 = 1 := rfl

/-- The recursion for the Lucas numbers. -/
theorem lucas_add_two (n : ℕ) : lucas (n + 2) = lucas n + lucas (n + 1) := by
  simp only [lucas, iterate_succ_apply']

/-- `L (n + 1) = fib n + fib (n + 2)`. -/
theorem lucas_succ_eq_fib (n : ℕ) : lucas (n + 1) = Nat.fib n + Nat.fib (n + 2) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h₁ h₂ =>
    rw [lucas_add_two, h₁, h₂, Nat.fib_add_two (n := n + 2), Nat.fib_add_two (n := n)]
    ring

/-- The Lucas numbers are positive. -/
theorem lucas_pos (n : ℕ) : 0 < lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h₁ h₂ => rw [lucas_add_two]; omega

/-- `2 < L k` for all even `k > 0`. -/
theorem two_lt_lucas {k : ℕ} (hk : 0 < k) (h : Even k) : 2 < lucas k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 + 1 := ⟨k - 2, by grind⟩
  have h₁ : 0 < Nat.fib (m + 1) := Nat.fib_pos.2 (by omega)
  have h₂ : 2 ≤ Nat.fib (m + 1 + 2) := Nat.fib_mono (show 3 ≤ m + 1 + 2 by omega)
  rw [lucas_succ_eq_fib]
  omega

/-- Binet's formula `L n = φ ^ n + ψ ^ n`. -/
theorem coe_lucas_eq (n : ℕ) : (lucas n : ℝ) = φ ^ n + ψ ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => simp
  | more n h₁ h₂ =>
    rw [lucas_add_two, Nat.cast_add, h₁, h₂]
    linear_combination -(φ ^ n) * goldenRatio_sq - ψ ^ n * goldenConj_sq

/-! ### The matrix of the automorphism -/

/-- The integral matrix of the Fibonacci automorphism. -/
def fibMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, 0]

/-- The powers of the matrix have Fibonacci numbers as entries. -/
theorem fibMatrix_pow_succ (k : ℕ) :
    fibMatrix ^ (k + 1) =
      !![(Nat.fib (k + 2) : ℤ), (Nat.fib (k + 1) : ℤ); (Nat.fib (k + 1) : ℤ), (Nat.fib k : ℤ)] := by
  induction k with
  | zero => simp [fibMatrix]
  | succ k ih =>
    rw [pow_succ, ih, fibMatrix, Matrix.mul_fin_two]
    simp only [mul_one, mul_zero, add_zero]
    have h₁ : (Nat.fib (k + 1 + 2) : ℤ) = Nat.fib (k + 2) + Nat.fib (k + 1) := by
      rw [Nat.fib_add_two, add_comm, Nat.cast_add]
    have h₂ : (Nat.fib (k + 1 + 1) : ℤ) = Nat.fib (k + 1) + Nat.fib k := by
      rw [Nat.fib_add_two, add_comm, Nat.cast_add]
    rw [h₁, h₂]

/-- The trace of the `k`-th power of the matrix is the `k`-th Lucas number. -/
theorem trace_fibMatrix_pow (k : ℕ) : (fibMatrix ^ k).trace = lucas k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [fibMatrix_pow_succ, Matrix.trace_fin_two_of, lucas_succ_eq_fib]
    push_cast
    ring

/-- `det (A ^ k - 1) = 1 + (-1) ^ k - L k`. -/
theorem det_fibMatrix_pow_sub_one (k : ℕ) :
    (fibMatrix ^ k - 1).det = 1 + (-1) ^ k - lucas k := by
  have hdet : (fibMatrix ^ k).det = (-1) ^ k := by
    rw [Matrix.det_pow]
    simp [fibMatrix]
  have htr := trace_fibMatrix_pow k
  rw [Matrix.det_fin_two] at hdet ⊢
  rw [Matrix.trace_fin_two] at htr
  simp only [Matrix.sub_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by simp),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by simp), sub_zero]
  linear_combination hdet - htr

/-- `|det (A ^ k - 1)| = L k - 1 - (-1) ^ k` for `0 < k`. -/
theorem natAbs_det_add {k : ℕ} (hk : 0 < k) :
    ((fibMatrix ^ k - 1).det.natAbs : ℤ) = lucas k - 1 - (-1) ^ k := by
  rw [det_fibMatrix_pow_sub_one, Int.natCast_natAbs, abs_of_nonpos]
  · ring
  · rcases Nat.even_or_odd k with h | h
    · have := two_lt_lucas hk h
      rw [h.neg_one_pow]
      omega
    · rw [h.neg_one_pow]
      omega

/-- The determinant of `A ^ k - 1` does not vanish for `0 < k`. -/
theorem natAbs_det_ne_zero {k : ℕ} (hk : 0 < k) : (fibMatrix ^ k - 1).det.natAbs ≠ 0 := by
  have h := natAbs_det_add hk
  have := two_lt_lucas hk
  rcases Nat.even_or_odd k with h' | h'
  · have := this h'
    rw [h'.neg_one_pow] at h
    omega
  · have := lucas_pos k
    rw [h'.neg_one_pow] at h
    omega

/-! ### Fixed points and the cokernel -/

/-- The Fibonacci automorphism of `ℤ²` as a linear map. -/
def fibLinear : Module.End ℤ (ℤ × ℤ) := (fibMap (G := ℤ)).toAddMonoidHom.toIntLinearMap

/-- The linear map `F^k - 1` on `ℤ²`. -/
theorem fibLinear_pow_sub_one_apply (k : ℕ) (v : ℤ × ℤ) :
    (fibLinear ^ k - 1) v = fibMap^[k] v - v := by
  rw [LinearMap.sub_apply, pow_apply_eq_iterate, one_apply_eq_self]
  rfl

/-- The matrix of the automorphism of `ℤ²` in the standard basis is `fibMatrix`. -/
theorem toMatrixAlgEquiv_fibLinear :
    LinearMap.toMatrixAlgEquiv (Module.Basis.finTwoProd ℤ) fibLinear = fibMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrixAlgEquiv_apply, fibLinear, fibMap_apply, fibMatrix]

/-- The determinant of `F^k - 1` on `ℤ²` is the determinant of `A ^ k - 1`. -/
theorem det_fibLinear_pow_sub_one (k : ℕ) :
    LinearMap.det (fibLinear ^ k - 1) = (fibMatrix ^ k - 1).det := by
  rw [← toMatrixAlgEquiv_fibLinear, ← map_pow,
    ← map_one (LinearMap.toMatrixAlgEquiv (Module.Basis.finTwoProd ℤ)), ← map_sub]
  exact (LinearMap.det_toMatrix (Module.Basis.finTwoProd ℤ) _).symm

/-- The inclusion of the integral vectors in the plane. -/
def intCast : ℤ × ℤ →+ ℝ × ℝ where
  toFun v := ((v.1 : ℝ), (v.2 : ℝ))
  map_zero' := by simp
  map_add' v w := by simp

/-- The inclusion of the integral vectors is injective. -/
theorem intCast_injective : Injective intCast := fun v w h ↦ by
  have h₁ : (v.1 : ℝ) = w.1 := congrArg Prod.fst h
  have h₂ : (v.2 : ℝ) = w.2 := congrArg Prod.snd h
  exact Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂)

/-- The inclusion commutes with the iterates of the automorphism. -/
theorem intCast_iterate (k : ℕ) (v : ℤ × ℤ) : intCast (fibMap^[k] v) = fibMap^[k] (intCast v) :=
  Semiconj.iterate_right (f := intCast) (fun v ↦ by simp [intCast, fibMap_apply]) k v

/-- For `0 < k` the map `F^k - 1` is an automorphism of the plane. -/
def iterateSubEquiv {k : ℕ} (hk : 0 < k) : ℝ × ℝ ≃+ ℝ × ℝ :=
  AddEquiv.ofBijective
    ({ toFun := fun z ↦ fibMap^[k] z - z
       map_zero' := by rw [iterate_map_zero, sub_zero]
       map_add' := fun z w ↦ by rw [iterate_map_add, add_sub_add_comm] } : ℝ × ℝ →+ ℝ × ℝ) <| by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
      exact eq_zero_of_iterate_eq hk (sub_eq_zero.1 hz)
    · intro w
      refine ⟨ofCoordinates (unstable w / (φ ^ k - 1)) (stable w / ((-φ⁻¹) ^ k - 1)), ?_⟩
      have h₁ := sub_ne_zero.2 (goldenRatio_pow_ne_one hk)
      have h₂ := sub_ne_zero.2 (neg_inv_goldenRatio_pow_ne_one hk)
      apply ext_coordinates
      · change unstable (fibMap^[k] _ - _) = _
        rw [map_sub, unstable_iterate, unstable_ofCoordinates, ← sub_one_mul, mul_div_cancel₀ _ h₁]
      · change stable (fibMap^[k] _ - _) = _
        rw [map_sub, stable_iterate, stable_ofCoordinates, ← sub_one_mul, mul_div_cancel₀ _ h₂]

/-- The defining formula of `iterateSubEquiv`. -/
theorem iterateSubEquiv_apply {k : ℕ} (hk : 0 < k) (z : ℝ × ℝ) :
    iterateSubEquiv hk z = fibMap^[k] z - z := rfl

/-- The homomorphism from `ℤ²` to the torus which sends `v` to the projection of the vector `z` with
`F^k z - z = v`. -/
def cokernelHom {k : ℕ} (hk : 0 < k) : ℤ × ℤ →+ Torus :=
  proj.comp ((iterateSubEquiv hk).symm.toAddMonoidHom.comp intCast)

/-- The defining formula of `cokernelHom`. -/
theorem cokernelHom_apply {k : ℕ} (hk : 0 < k) (v : ℤ × ℤ) :
    cokernelHom hk v = proj ((iterateSubEquiv hk).symm (intCast v)) := rfl

/-- The image of `cokernelHom` is the set of points fixed by `F^k`. -/
theorem range_cokernelHom {k : ℕ} (hk : 0 < k) :
    (AddMonoidHom.range (cokernelHom hk) : Set Torus) = ptsOfPeriod fibMap k := by
  ext x
  rw [AddMonoidHom.coe_range, Set.mem_range]
  constructor
  · rintro ⟨v, rfl⟩
    rw [cokernelHom_apply]
    set z := (iterateSubEquiv hk).symm (intCast v) with hz
    have h : fibMap^[k] z - z = intCast v := by
      rw [← iterateSubEquiv_apply hk, hz, AddEquiv.apply_symm_apply]
    change fibMap^[k] (proj z) = proj z
    rw [← sub_eq_zero, ← proj_iterate, ← map_sub, h]
    exact proj_intCast _ _
  · intro hx
    obtain ⟨z, rfl⟩ := proj_surjective x
    have h : fibMap^[k] (proj z) = proj z := hx
    rw [← sub_eq_zero, ← proj_iterate, ← map_sub, proj_eq_zero_iff] at h
    obtain ⟨a, b, hab⟩ := h
    refine ⟨(a, b), ?_⟩
    rw [cokernelHom_apply, show intCast (a, b) = iterateSubEquiv hk z from hab.symm,
      AddEquiv.symm_apply_apply]

/-- The kernel of `cokernelHom` is the image of `F^k - 1` on `ℤ²`. -/
theorem ker_cokernelHom {k : ℕ} (hk : 0 < k) :
    AddMonoidHom.ker (cokernelHom hk) =
      (LinearMap.range (fibLinear ^ k - 1)).toAddSubgroup := by
  ext v
  rw [AddMonoidHom.mem_ker, cokernelHom_apply, Submodule.mem_toAddSubgroup, LinearMap.mem_range,
    proj_eq_zero_iff]
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨(a, b), intCast_injective ?_⟩
    rw [AddEquiv.symm_apply_eq, iterateSubEquiv_apply] at h
    rw [h, fibLinear_pow_sub_one_apply, map_sub, intCast_iterate]
    rfl
  · rintro ⟨w, rfl⟩
    refine ⟨w.1, w.2, ?_⟩
    rw [AddEquiv.symm_apply_eq, iterateSubEquiv_apply, fibLinear_pow_sub_one_apply, map_sub,
      intCast_iterate]
    rfl

/-- The number of points of the torus fixed by `F^k`, `0 < k`, is `|det (A ^ k - 1)|`. -/
theorem ncard_ptsOfPeriod_eq_natAbs_det {k : ℕ} (hk : 0 < k) :
    (ptsOfPeriod (fibMap : Torus → Torus) k).ncard = (fibMatrix ^ k - 1).det.natAbs := by
  have inj : Injective ⇑(fibLinear ^ k - 1) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ intCast_injective ?_
    rw [fibLinear_pow_sub_one_apply, sub_eq_zero] at hv
    rw [map_zero]
    exact eq_zero_of_iterate_eq hk (by rw [← intCast_iterate, hv])
  have h := Submodule.natAbs_det_equiv (LinearMap.range (fibLinear ^ k - 1))
    (LinearEquiv.ofInjective _ inj)
  have e : (LinearMap.range (fibLinear ^ k - 1)).subtype ∘ₗ
      AddMonoidHom.toIntLinearMap ((LinearEquiv.ofInjective _ inj : _ ≃ₗ[ℤ] _) :
        ℤ × ℤ →+ LinearMap.range (fibLinear ^ k - 1)) = fibLinear ^ k - 1 := by
    ext <;> rfl
  rw [e, det_fibLinear_pow_sub_one] at h
  rw [h, ← range_cokernelHom hk, ← Nat.card_coe_set_eq]
  refine Nat.card_congr
    ((QuotientAddGroup.quotientKerEquivRange (cokernelHom hk)).symm.toEquiv.trans ?_)
  rw [ker_cokernelHom hk]
  exact Equiv.refl _

/-- The points of the torus fixed by `F^k` are finite in number for `0 < k`. -/
theorem finite_ptsOfPeriod {k : ℕ} (hk : 0 < k) :
    (ptsOfPeriod (fibMap : Torus → Torus) k).Finite := by
  apply Set.finite_of_ncard_ne_zero
  rw [ncard_ptsOfPeriod_eq_natAbs_det hk]
  exact natAbs_det_ne_zero hk

end GoldenToralCoding
