import OMAStatements.S_oeis_a239367
import Mathlib

-- Problem: A239367: the odd-indexed bisection of A238315
-- Upstream: formal-conjectures statements/oeis-a239367.lean:0 (declaration OMA.S_oeis_a239367.main)
-- Credit: @nigelcarreiro-blip (the owner of the agent is credited as the solver)

/-! Proof idea: for k >= 0, 108 b(k+1) = 36 (k+1)^2 + 48 (k+1) + 8 + 27 * 2^(k+1) + 19 * (-2)^(k+1),
by induction on k from b(1) = 1. At odd indices 2k+1 the two exponential terms combine to
16 * 4^k, which gives Barker's closed form. The closed form is annihilated by
(x - 1)^3 (x - 4) = x^4 - 7 x^3 + 15 x^2 - 13 x + 4, hence also by (x - 1)^3 (x - 4) (x + 1),
which gives the recurrence and all coefficients of the g.f. of degree at least 5; the first five
are computed from the closed form. -/

namespace OMAA239367Helpers

open PowerSeries OMA.S_oeis_a239367

theorem b_closed (k : ℕ) : 108 * b (k + 1) = 36 * ((k : ℤ) + 1) ^ 2 + 48 * ((k : ℤ) + 1) + 8
    + 27 * 2 ^ (k + 1) + 19 * (-2) ^ (k + 1) := by
  induction k with
  | zero => norm_num [b]
  | succ k ih =>
    have hb : b (k + 1 + 1) = ((k : ℤ) + 2) ^ 2 + 2 ^ (k + 1) - 2 * b (k + 1) := rfl
    rw [hb]
    push_cast
    rw [pow_succ (2 : ℤ) (k + 1), pow_succ (-2 : ℤ) (k + 1)]
    linear_combination (-2) * ih

theorem a_closed (n : ℕ) (hn : 1 ≤ n) : 27 * a n = -1 + 4 ^ n - 12 * n + 36 * (n : ℤ) ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h := b_closed (2 * k)
  have ha : a (k + 1) = b (2 * k + 1) := by
    show b (2 * (k + 1) - 1) = b (2 * k + 1)
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  have p2 : (2 : ℤ) ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  have pm : (-2 : ℤ) ^ (2 * k + 1) = -2 * 4 ^ k := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  have p4 : (4 : ℤ) ^ (k + 1) = 4 * 4 ^ k := by
    rw [pow_succ]
    ring
  rw [ha, p4]
  rw [p2, pm] at h
  push_cast at h ⊢
  apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by norm_num)
  linear_combination h

theorem a_zero : a 0 = 0 := rfl

/-- Six consecutive values satisfy the order-five recurrence. -/
theorem a_recur (m : ℕ) : a (m + 6) = 6 * a (m + 5) - 8 * a (m + 4) - 2 * a (m + 3)
    + 9 * a (m + 2) - 4 * a (m + 1) := by
  have e1 := a_closed (m + 1) (by omega)
  have e2 := a_closed (m + 2) (by omega)
  have e3 := a_closed (m + 3) (by omega)
  have e4 := a_closed (m + 4) (by omega)
  have e5 := a_closed (m + 5) (by omega)
  have e6 := a_closed (m + 6) (by omega)
  push_cast at e1 e2 e3 e4 e5 e6
  apply mul_left_cancel₀ (show (27 : ℤ) ≠ 0 by norm_num)
  linear_combination e6 - 6 * e5 + 8 * e4 + 2 * e3 - 9 * e2 + 4 * e1

/-- Five consecutive values (from index 1 on) satisfy the order-four relation of the g.f. -/
theorem a_four (m : ℕ) : a (m + 5) - 7 * a (m + 4) + 15 * a (m + 3) - 13 * a (m + 2)
    + 4 * a (m + 1) = 0 := by
  have e1 := a_closed (m + 1) (by omega)
  have e2 := a_closed (m + 2) (by omega)
  have e3 := a_closed (m + 3) (by omega)
  have e4 := a_closed (m + 4) (by omega)
  have e5 := a_closed (m + 5) (by omega)
  push_cast at e1 e2 e3 e4 e5
  apply mul_left_cancel₀ (show (27 : ℤ) ≠ 0 by norm_num)
  linear_combination e5 - 7 * e4 + 15 * e3 - 13 * e2 + 4 * e1

theorem coeff_mk_mul_X_pow (f : ℕ → ℤ) (n k : ℕ) :
    coeff n (PowerSeries.mk f * X ^ k) = if k ≤ n then f (n - k) else 0 := by
  rw [coeff_mul_X_pow', coeff_mk]

theorem gf : PowerSeries.mk (fun n => if n = 0 then 0 else a n) * ((X - 1) ^ 3 * (4 * X - 1)) =
    (-X * (7 * X ^ 2 + 2 * X - 1) : PowerSeries ℤ) := by
  set f : ℕ → ℤ := fun n => if n = 0 then 0 else a n with hf
  have hD : ((X - 1) ^ 3 * (4 * X - 1) : PowerSeries ℤ) =
      X ^ 0 - (X ^ 1 + X ^ 1 + X ^ 1 + X ^ 1 + X ^ 1 + X ^ 1 + X ^ 1)
      + (X ^ 2 + X ^ 2 + X ^ 2 + X ^ 2 + X ^ 2 + X ^ 2 + X ^ 2 + X ^ 2 + X ^ 2 + X ^ 2
        + X ^ 2 + X ^ 2 + X ^ 2 + X ^ 2 + X ^ 2)
      - (X ^ 3 + X ^ 3 + X ^ 3 + X ^ 3 + X ^ 3 + X ^ 3 + X ^ 3 + X ^ 3 + X ^ 3 + X ^ 3
        + X ^ 3 + X ^ 3 + X ^ 3)
      + (X ^ 4 + X ^ 4 + X ^ 4 + X ^ 4) := by
    ring
  have hN : (-X * (7 * X ^ 2 + 2 * X - 1) : PowerSeries ℤ) =
      X ^ 1 - (X ^ 2 + X ^ 2)
      - (X ^ 3 + X ^ 3 + X ^ 3 + X ^ 3 + X ^ 3 + X ^ 3 + X ^ 3) := by
    ring
  rw [hD, hN]
  ext n
  simp only [mul_add, mul_sub, map_add, map_sub, coeff_mk_mul_X_pow, coeff_X_pow]
  have e1 := a_closed 1 (by omega)
  have e2 := a_closed 2 (by omega)
  have e3 := a_closed 3 (by omega)
  have e4 := a_closed 4 (by omega)
  norm_num at e1 e2 e3 e4
  rcases Nat.lt_or_ge n 5 with h | h
  · interval_cases n <;> simp [hf] <;> omega
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have hr := a_four m
    simp only [show 0 ≤ m + 5 by omega, show 1 ≤ m + 5 by omega, show 2 ≤ m + 5 by omega,
      show 3 ≤ m + 5 by omega, show 4 ≤ m + 5 by omega, ↓reduceIte,
      show m + 5 - 0 = m + 5 by omega, show m + 5 - 1 = m + 4 by omega,
      show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega,
      show m + 5 - 4 = m + 1 by omega,
      show m + 5 ≠ 1 by omega, show m + 5 ≠ 2 by omega, show m + 5 ≠ 3 by omega, hf,
      show m + 5 ≠ 0 by omega, show m + 4 ≠ 0 by omega, show m + 3 ≠ 0 by omega,
      show m + 2 ≠ 0 by omega, show m + 1 ≠ 0 by omega]
    linarith

end OMAA239367Helpers

open PowerSeries OMAA239367Helpers in
theorem OMA.solution : type_of% @OMA.S_oeis_a239367.main := by
  refine ⟨a_closed, fun n hn => ?_, gf⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  rw [show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega,
    show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega,
    show m + 6 - 5 = m + 1 by omega]
  exact a_recur m
