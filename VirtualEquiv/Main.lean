import VirtualEquiv.Moebius
import VirtualEquiv.FibPrime

/-!
# The unconditional claims

* `pglEquiv_of_dvd`: if `n ∣ F_m` and `3 ∣ m + 2` then `nα ~ nβ`.
* `entryPointRuleIf`: `n` even, or `n ∣ F_m` with `3 ∤ m`, gives `nα ~ nβ`.
* `mainClaim`: the primes `p ≡ 7, 11, 13, 14 (mod 15)`.
-/

namespace VirtualEquiv

open Nat

/-- If `n ∣ F_m` and `3 ∣ m + 2` (so `F_{m+2}` is even), then `nα ~ nβ`. -/
lemma pglEquiv_of_dvd (n m : ℕ) (h1 : n ∣ fib m) (h3 : 3 ∣ m + 2) :
    PGLEquiv (n * α) (n * β) := by
  obtain ⟨c, hc⟩ := h1
  have h2 : 2 ∣ fib (m + 2) := by
    have := fib_dvd 3 (m + 2) h3
    rwa [show fib 3 = 2 by rfl] at this
  obtain ⟨b, hb⟩ := h2
  refine pglEquiv_of_fib n m (2 * c) (n * b) ?_ ?_
  · rw [hc]; push_cast; ring
  · rw [hb]; push_cast; ring

/-- Even `n`: `nβ = nα - n/2`. -/
lemma pglEquiv_of_even (n : ℕ) (hn : Even n) : PGLEquiv (n * α) (n * β) := by
  obtain ⟨k, hk⟩ := hn
  refine pglEquiv_of_fib n 0 0 k ?_ ?_
  · simp
  · rw [hk]; simp; ring

theorem entryPointRuleIf : EntryPointRuleIf := by
  intro n hn
  rcases hn with hn | ⟨m, hdvd, h3⟩
  · exact pglEquiv_of_even n hn
  · have hm : m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hm with hm | hm
    · exact pglEquiv_of_dvd n m hdvd (by omega)
    · exact pglEquiv_of_dvd n (2 * m) (hdvd.trans (fib_dvd m (2 * m) (dvd_mul_left m 2)))
        (by omega)

lemma goodPrime_equiv (p : ℕ) (hp : p ∈ goodPrimes) : PGLEquiv (p * α) (p * β) := by
  obtain ⟨hpr, hmod⟩ := hp
  have : Fact p.Prime := ⟨hpr⟩
  have h2 : p ≠ 2 := by rintro rfl; norm_num at hmod
  have h5 : p ≠ 5 := by rintro rfl; norm_num at hmod
  obtain ⟨hA, hB⟩ := prime_dvd_fib p h2 h5
  rcases hmod with h | h | h | h
  · -- p ≡ 7: p ≡ 2 (mod 5), p ≡ 1 (mod 3); m = 2(p+1)
    exact pglEquiv_of_dvd p (2 * (p + 1))
      ((hB (by omega)).trans (fib_dvd _ _ (dvd_mul_left _ 2))) (by omega)
  · -- p ≡ 11: p ≡ 1 (mod 5), p ≡ 2 (mod 3); m = p - 1
    exact pglEquiv_of_dvd p (p - 1) (hA (by omega)) (by omega)
  · -- p ≡ 13: p ≡ 3 (mod 5), p ≡ 1 (mod 3); m = 2(p+1)
    exact pglEquiv_of_dvd p (2 * (p + 1))
      ((hB (by omega)).trans (fib_dvd _ _ (dvd_mul_left _ 2))) (by omega)
  · -- p ≡ 14: p ≡ 4 (mod 5), p ≡ 2 (mod 3); m = p - 1
    exact pglEquiv_of_dvd p (p - 1) (hA (by omega)) (by omega)

lemma irrational_α : Irrational α := by
  rw [α]; exact_mod_cast Real.goldenRatio_irrational.div_natCast (m := 2) (by norm_num)

lemma irrational_β : Irrational β := by
  rw [β]
  exact_mod_cast (Real.goldenRatio_irrational.sub_natCast 1).div_natCast (m := 2) (by norm_num)

lemma not_eqPlusMinus : ¬ EqPlusMinusModInt α β := by
  rintro ⟨k, h | h⟩
  · -- α - β = 1/2
    rw [α, β] at h
    have h' : (2 * k : ℝ) = 1 := by linarith
    have : (2 * k : ℤ) = 1 := by exact_mod_cast h'
    omega
  · -- α + β = φ - 1/2 would be rational
    rw [α, β] at h
    apply Real.goldenRatio_irrational
    refine ⟨(2 * k + 1) / 2, ?_⟩
    push_cast
    linarith

lemma goodPrimes_infinite : goodPrimes.Infinite := by
  apply Set.Infinite.mono _ (Nat.infinite_setOfPred_prime_and_modEq (q := 15) (a := 7)
    (by norm_num) (by norm_num))
  rintro p ⟨hp, hmod⟩
  refine ⟨hp, Or.inl ?_⟩
  exact hmod

theorem mainClaim : MainClaim :=
  ⟨irrational_α, irrational_β, goodPrime_equiv, goodPrimes_infinite, not_eqPlusMinus⟩

end VirtualEquiv
