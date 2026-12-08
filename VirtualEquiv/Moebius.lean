import VirtualEquiv.Statement

/-!
# The explicit matrix

If `n ∣ 2 F_m` and `2 ∣ n F_{m+2}`, then with `C = 2 F_m / n` and `B = n F_{m+2} / 2` the matrix
`[[F_{m+1}, -B], [-C, F_{m+1}]]` (determinant `F_{m+1}² - F_m F_{m+2} = (-1)^m`, Cassini) sends
`n α = n φ / 2` to `n β = n (φ - 1) / 2`.
-/

namespace VirtualEquiv

open Nat

/-- Cassini's identity in the form `F_{m+1}² - F_m F_{m+2} = (-1)^m`. -/
lemma cassini (m : ℕ) :
    (fib (m + 1) : ℤ) ^ 2 - fib m * fib (m + 2) = (-1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (fib (m + 3) : ℤ) = fib (m + 1) + fib (m + 2) := by
      exact_mod_cast fib_add_two (n := m + 1)
    have h2 : (fib (m + 2) : ℤ) = fib m + fib (m + 1) := by exact_mod_cast fib_add_two (n := m)
    rw [show m + 1 + 1 = m + 2 by ring, show m + 1 + 2 = m + 3 by ring, h1, pow_succ]
    linear_combination (-1 : ℤ) * ih + (fib (m + 2) : ℤ) * h2

/-- The explicit `PGL₂(ℤ)`-equivalence. -/
lemma pglEquiv_of_fib (n m : ℕ) (C B : ℤ) (hC : (n : ℤ) * C = 2 * fib m)
    (hB : 2 * B = n * fib (m + 2)) : PGLEquiv (n * α) (n * β) := by
  refine ⟨fib (m + 1), -B, -C, fib (m + 1), ?_, ?_, ?_⟩
  · -- determinant
    have hBC : B * C = fib m * fib (m + 2) := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        simp only [Nat.cast_zero, zero_mul] at hC hB
        have hB0 : B = 0 := by linarith
        have hm : (fib m : ℤ) = 0 := by linarith
        rw [hB0, hm]; ring
      · have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
        have : (n : ℤ) * (2 * (B * C - fib m * fib (m + 2))) = 0 := by
          linear_combination (2 * B) * hC + (2 * (fib m : ℤ)) * hB
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hn'
        · linarith
    rcases neg_one_pow_eq_or ℤ m with h | h
    · left; linear_combination cassini m - hBC + h
    · right; linear_combination cassini m - hBC + h
  · -- denominator `F_{m+1} - F_m φ = ψ^m ≠ 0`
    have hC' : (n : ℝ) * C = 2 * fib m := by exact_mod_cast hC
    have key : ((-C : ℤ) : ℝ) * (n * α) + (fib (m + 1) : ℤ) = Real.goldenConj ^ m := by
      rw [← Real.fib_succ_sub_goldenRatio_mul_fib, α]
      push_cast
      linear_combination (-(Real.goldenRatio) / 2) * hC'
    rw [key]
    exact pow_ne_zero _ Real.goldenConj_ne_zero
  · have hC' : (n : ℝ) * C = 2 * fib m := by exact_mod_cast hC
    have hB' : 2 * (B : ℝ) = n * fib (m + 2) := by exact_mod_cast hB
    have hf : (fib (m + 2) : ℝ) = fib m + fib (m + 1) := by exact_mod_cast fib_add_two (n := m)
    have hden : ((-C : ℤ) : ℝ) * (n * α) + (fib (m + 1) : ℤ) ≠ 0 := by
      have key : ((-C : ℤ) : ℝ) * (n * α) + (fib (m + 1) : ℤ) = Real.goldenConj ^ m := by
        rw [← Real.fib_succ_sub_goldenRatio_mul_fib, α]
        push_cast
        linear_combination (-(Real.goldenRatio) / 2) * hC'
      rw [key]; exact pow_ne_zero _ Real.goldenConj_ne_zero
    rw [eq_div_iff hden, α, β]
    push_cast
    linear_combination (-(n : ℝ) * (Real.goldenRatio - 1) * Real.goldenRatio / 4) * hC'
      + (1 / 2 : ℝ) * hB' + (-(n : ℝ) * fib m / 2) * Real.goldenRatio_sq + ((n : ℝ) / 2) * hf

end VirtualEquiv
