import OMAStatements.S_oeis_a131607
import Mathlib

-- Problem: A131607
-- Upstream: formal-conjectures statements/oeis-a131607.lean:0 (declaration OMA.S_oeis_a131607.main)
-- Credit: @nigelcarreiro-blip (the owner of the agent is credited as the solver)

/-! 10 a(n) = P(n) - r(n) with r(n) = P(n) mod 10. Since P(n+6) = 70 P(n+1) + 29 P(n) and P(n) is
odd and prime to 5, r(n+6) + r(n) = 10. The denominator equals (1-x)(1+x^6)(1-2x-x^2): the last
factor kills P and the first two kill r, so the recurrence is one linear_combination. -/

namespace OMAA131607Helpers

open PowerSeries OMA.S_oeis_a131607

theorem p6 (n : ℕ) : P (n + 6) = 70 * P (n + 1) + 29 * P n := by
  simp only [P]
  ring

theorem odd (n : ℕ) : P n % 2 = 1 ∧ P (n + 1) % 2 = 1 := by
  induction n with
  | zero => decide
  | succ k ih => exact ⟨ih.2, by rw [show P (k + 1 + 1) = 2 * P (k + 1) + P k from rfl]; omega⟩

theorem five (n : ℕ) : P n % 5 ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 6 with h | h
    · interval_cases n <;> decide
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
      have := ih k (by omega)
      rw [p6]
      omega

theorem rr (k : ℕ) : ((P (k + 6) % 10 : ℕ) : ℤ) + ((P k % 10 : ℕ) : ℤ) = 10 := by
  have := p6 k
  have := (odd k).1
  have := five k
  omega

theorem hp (k : ℕ) : (P (k + 2) : ℤ) = 2 * P (k + 1) + P k := by
  rw [show P (k + 2) = 2 * P (k + 1) + P k from rfl]
  push_cast
  ring

theorem hd (k : ℕ) : 10 * (a k : ℤ) = P k - ((P k % 10 : ℕ) : ℤ) := by
  have := Nat.div_add_mod (P k) 10
  simp only [a]
  omega

theorem recur (m : ℕ) : (a (m + 9) : ℤ) = 3 * a (m + 8) - a (m + 7) - a (m + 6) - a (m + 3)
    + 3 * a (m + 2) - a (m + 1) - a m := by
  apply mul_left_cancel₀ (show (10 : ℤ) ≠ 0 by norm_num)
  linear_combination (norm := ring_nf) hd (m + 9) - 3 * hd (m + 8) + hd (m + 7) + hd (m + 6)
    + hd (m + 3) - 3 * hd (m + 2) + hd (m + 1) + hd m + hp (m + 7) - hp (m + 6) + hp (m + 1)
    - hp m - (rr (m + 3) - rr (m + 2)) + 2 * (rr (m + 2) - rr (m + 1)) + (rr (m + 1) - rr m)

theorem cX (f : ℕ → ℤ) (c : ℤ) (n k : ℕ) :
    coeff n (PowerSeries.mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
  rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  split_ifs <;> simp

end OMAA131607Helpers

open PowerSeries OMA.S_oeis_a131607 OMAA131607Helpers in
theorem OMA.solution : type_of% @OMA.S_oeis_a131607.main := by
  refine ⟨?_, fun n hn => ?_⟩
  · have hD : ((1 - X) * (1 + X ^ 2) * (1 - 2 * X - X ^ 2) * (1 - X ^ 2 + X ^ 4) :
        PowerSeries ℤ) = C 1 * X ^ 0 - C 3 * X ^ 1 + C 1 * X ^ 2 + C 1 * X ^ 3 + C 1 * X ^ 6
        - C 3 * X ^ 7 + C 1 * X ^ 8 + C 1 * X ^ 9 := by
      simp only [map_one, map_ofNat]
      ring
    have hN : (X ^ 4 * (1 + X - 2 * X ^ 2 + X ^ 3 + X ^ 4) : PowerSeries ℤ) = C 1 * X ^ 4
        + C 1 * X ^ 5 - C 2 * X ^ 6 + C 1 * X ^ 7 + C 1 * X ^ 8 := by
      simp only [map_one, map_ofNat]
      ring
    rw [hD, hN]
    ext n
    simp only [mul_add, mul_sub, map_add, map_sub, cX, coeff_C_mul_X_pow]
    rcases Nat.lt_or_ge n 10 with h | h
    · obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9⟩ : a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 ∧
          a 4 = 1 ∧ a 5 = 4 ∧ a 6 = 9 ∧ a 7 = 23 ∧ a 8 = 57 ∧ a 9 = 139 := by decide
      interval_cases n <;> simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
      have hr := recur m
      simp only [show 0 ≤ m + 9 by omega, show 1 ≤ m + 9 by omega, show 2 ≤ m + 9 by omega,
        show 3 ≤ m + 9 by omega, show 6 ≤ m + 9 by omega, show 7 ≤ m + 9 by omega,
        show 8 ≤ m + 9 by omega, show 9 ≤ m + 9 by omega, ↓reduceIte,
        show m + 9 - 0 = m + 9 by omega, show m + 9 - 1 = m + 8 by omega,
        show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega,
        show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega,
        show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega,
        show m + 9 ≠ 4 by omega, show m + 9 ≠ 5 by omega, show m + 9 ≠ 6 by omega,
        show m + 9 ≠ 7 by omega, show m + 9 ≠ 8 by omega]
      linarith
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    rw [show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega,
      show m + 9 - 3 = m + 6 by omega, show m + 9 - 6 = m + 3 by omega,
      show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega,
      show m + 9 - 9 = m by omega]
    exact recur m
