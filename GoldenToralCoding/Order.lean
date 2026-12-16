/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import GoldenToralCoding.Coding

/-!
# The first different digit orders the unstable coordinates

Let `d` and `e` be sequences without two adjacent ones which agree at the indices `0, …, m - 1`, and
let `d m = 0` and `e m = 1`. Then `future d ≤ future e`. The inequality is strict if `e` has another
digit one after the index `m`, in particular if `e` is periodic. The sequences need not have the
same period.
-/

@[expose] public section

open Function Real SymbolicDynamics.FullShift
open scoped goldenRatio

namespace GoldenToralCoding

/-- The first different digit orders the unstable coordinates. -/
theorem future_le_future_of_first_difference {d e : ℤ → Bool} (hd : d ∈ goldenMeanShift) {m : ℕ}
    (agree : ∀ n : ℕ, n < m → d n = e n) (hdm : d m = false) (hem : e m = true) :
    future d ≤ future e := by
  induction m generalizing d e with
  | zero => exact (future_le_of_eq_false hd hdm).trans (le_future_of_eq_true hem)
  | succ m ih =>
    have h0 : d 0 = e 0 := agree 0 m.succ_pos
    have idx (n : ℕ) : (1 + n : ℤ) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [future_eq d, future_eq e, h0]
    refine mul_le_mul_of_nonneg_left
      (add_le_add_right (ih (shift_mem_goldenMeanShift hd 1) ?_ ?_ ?_) _) inv_goldenRatio_pos.le
    · intro n hn
      rw [shift_apply, shift_apply, idx]
      exact agree _ (by omega)
    · rw [shift_apply, idx, hdm]
    · rw [shift_apply, idx, hem]

/-- The first different digit strictly orders the unstable coordinates if the larger sequence has a
further digit one. -/
theorem future_lt_future_of_first_difference {d e : ℤ → Bool} (hd : d ∈ goldenMeanShift) {m l : ℕ}
    (agree : ∀ n : ℕ, n < m → d n = e n) (hdm : d m = false) (hem : e m = true) (hml : m < l)
    (hel : e l = true) : future d < future e := by
  have idx (n : ℕ) : (1 + n : ℤ) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  induction m generalizing d e l with
  | zero =>
    obtain ⟨l, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
    have h : 0 < future (shift 1 e) := future_pos (n := l) (by rw [shift_apply, idx, hel])
    have h0 : e 0 = true := hem
    refine (future_le_of_eq_false hd hdm).trans_lt ?_
    rw [future_eq, h0, Bool.toNat_true, Nat.cast_one]
    exact lt_mul_of_one_lt_right inv_goldenRatio_pos (lt_add_of_pos_right _ h)
  | succ m ih =>
    obtain ⟨l, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
    have h0 : d 0 = e 0 := agree 0 m.succ_pos
    rw [future_eq d, future_eq e, h0]
    refine mul_lt_mul_of_pos_left (add_lt_add_right
      (ih (l := l) (shift_mem_goldenMeanShift hd 1) ?_ ?_ ?_ (by omega) ?_) _) inv_goldenRatio_pos
    · intro n hn
      rw [shift_apply, shift_apply, idx]
      exact agree _ (by omega)
    · rw [shift_apply, idx, hdm]
    · rw [shift_apply, idx, hem]
    · rw [shift_apply, idx, hel]

/-- The first different digit strictly orders the unstable coordinates if the larger sequence is
periodic. -/
theorem future_lt_future_of_first_difference_of_periodic {d e : ℤ → Bool} (hd : d ∈ goldenMeanShift)
    {k : ℕ} (hk : 0 < k) (he : Periodic e k) {m : ℕ} (agree : ∀ n : ℕ, n < m → d n = e n)
    (hdm : d m = false) (hem : e m = true) : future d < future e :=
  future_lt_future_of_first_difference hd agree hdm hem (Nat.lt_add_of_pos_right hk)
    (by rw [Nat.cast_add, he, hem])

end GoldenToralCoding
