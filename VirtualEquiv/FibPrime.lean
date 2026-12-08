import Mathlib

/-!
# `p ∣ F_{p - (5/p)}`

For a prime `p ≠ 2, 5`: `p ∣ F_{p-1}` if `p ≡ ±1 (mod 5)` and `p ∣ F_{p+1}` if `p ≡ ±2 (mod 5)`.

Proof: in `R = 𝔽_p[ω]/(ω² - ω - 1)` put `s = 2ω - 1`, so `s² = 5`. Euler's criterion and quadratic
reciprocity give `s^p = (5/p) s = (p/5) s`. Since Frobenius is a ring map, `s^p = 2ω^p - 1`, so
`ω^p = ω` or `ω^p = 1 - ω`. With `ω' = 1 - ω` (the other root) one has
`ω^k - ω'^k = F_k s`, which gives `F_{p-1} s = 0`, resp. `F_{p+1} s = 0`; and `s` is a unit.
-/

open Polynomial Nat

namespace VirtualEquiv

local instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

lemma pow_root_eq {R : Type*} [CommRing R] (ω : R) (h : ω ^ 2 = ω + 1) (n : ℕ) :
    ω ^ (n + 1) = (fib (n + 1) : R) * ω + fib n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hf : (fib (n + 2) : R) = fib n + fib (n + 1) := by rw [fib_add_two, Nat.cast_add]
    rw [pow_succ, ih, show n + 1 + 1 = n + 2 by ring, hf]
    linear_combination (fib (n + 1) : R) * h

lemma pow_sub_pow_eq {R : Type*} [CommRing R] (ω : R) (h : ω ^ 2 = ω + 1) (k : ℕ) :
    ω ^ k - (1 - ω) ^ k = (fib k : R) * (2 * ω - 1) := by
  have h' : (1 - ω) ^ 2 = (1 - ω) + 1 := by linear_combination h
  cases k with
  | zero => simp
  | succ k =>
    rw [pow_root_eq ω h, pow_root_eq (1 - ω) h']
    ring

lemma legendre_five (p : ℕ) [hp : Fact p.Prime] (h2 : p ≠ 2) :
    legendreSym p 5 = legendreSym 5 ((p % 5 : ℕ) : ℤ) := by
  have := legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by norm_num) h2
  rw [show ((5 : ℕ) : ℤ) = 5 by norm_num] at this
  rw [this, legendreSym.mod 5 (p : ℤ)]
  push_cast
  rfl

theorem prime_dvd_fib (p : ℕ) [hp : Fact p.Prime] (h2 : p ≠ 2) (h5 : p ≠ 5) :
    ((p % 5 = 1 ∨ p % 5 = 4) → p ∣ fib (p - 1)) ∧
      ((p % 5 = 2 ∨ p % 5 = 3) → p ∣ fib (p + 1)) := by
  set f : (ZMod p)[X] := X ^ 2 - X - 1 with hf
  have hdeg : f.degree ≠ 0 := by
    have : f.degree = 2 := by rw [hf]; compute_degree!
    rw [this]; decide
  have hinj : Function.Injective (algebraMap (ZMod p) (AdjoinRoot f)) := by
    rw [AdjoinRoot.algebraMap_eq]; exact AdjoinRoot.of.injective_of_degree_ne_zero hdeg
  have : CharP (AdjoinRoot f) p := charP_of_injective_algebraMap hinj p
  set ω : AdjoinRoot f := AdjoinRoot.root f with hωdef
  have hω : ω ^ 2 = ω + 1 := by
    have := AdjoinRoot.eval₂_root f
    simp only [hf, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_one] at this
    linear_combination this
  -- units
  have unit_of : ∀ c : ℕ, ¬ p ∣ c → IsUnit (c : AdjoinRoot f) := by
    intro c hc
    have : (c : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    rw [← map_natCast (algebraMap (ZMod p) (AdjoinRoot f))]
    exact this.isUnit.map _
  have hp2 : ¬ p ∣ 2 := by
    intro h; exact h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h)
  have hp5 : ¬ p ∣ 5 := by
    intro h; exact h5 ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp h)
  have u2 : IsUnit (2 : AdjoinRoot f) := by exact_mod_cast unit_of 2 hp2
  have u5 : IsUnit (5 : AdjoinRoot f) := by exact_mod_cast unit_of 5 hp5
  set s : AdjoinRoot f := 2 * ω - 1 with hsdef
  have hs2 : s ^ 2 = 5 := by rw [hsdef]; linear_combination 4 * hω
  have us : IsUnit s := isUnit_of_mul_isUnit_left (by rw [← sq, hs2]; exact u5)
  have uω : IsUnit ω := IsUnit.of_mul_eq_one (ω - 1) (by linear_combination hω)
  have uω' : IsUnit (1 - ω) := IsUnit.of_mul_eq_one (-ω) (by linear_combination hω)
  -- Frobenius
  have hfrob_s : s ^ p = 2 * ω ^ p - 1 := by
    rw [hsdef, sub_pow_char, one_pow, mul_pow]
    congr 2
    rw [show (2 : AdjoinRoot f) = algebraMap (ZMod p) (AdjoinRoot f) 2 by rw [map_ofNat], ← map_pow,
      ZMod.pow_card]
  have hfrob_ω' : (1 - ω) ^ p = 1 - ω ^ p := by rw [sub_pow_char, one_pow]
  -- Euler
  have hodd : 2 * (p / 2) + 1 = p := Nat.two_mul_div_two_add_one_of_odd (hp.out.odd_of_ne_two h2)
  have heuler : s ^ p = algebraMap (ZMod p) (AdjoinRoot f) ((legendreSym p 5 : ℤ) : ZMod p) * s := by
    have hsp : s ^ p = s ^ (2 * (p / 2) + 1) := congrArg (s ^ ·) hodd.symm
    rw [hsp, pow_succ, pow_mul, hs2, legendreSym.eq_pow, map_pow]
    congr 2
    rw [Int.cast_ofNat, map_ofNat]
  -- extracting divisibility
  have extract : ∀ k : ℕ, ω ^ k - (1 - ω) ^ k = 0 → p ∣ fib k := by
    intro k hk
    rw [pow_sub_pow_eq ω hω k] at hk
    have h0 : (fib k : AdjoinRoot f) = 0 := (us.mul_left_eq_zero).mp hk
    rw [← map_natCast (algebraMap (ZMod p) (AdjoinRoot f)), ← map_zero
      (algebraMap (ZMod p) (AdjoinRoot f))] at h0
    exact (ZMod.natCast_eq_zero_iff _ _).mp (hinj h0)
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_le
  constructor
  · intro hmod
    have hL : legendreSym p 5 = 1 := by
      rw [legendre_five p h2]
      rcases hmod with h | h <;> rw [h]
      · exact legendreSym.at_one 5
      · rw [legendreSym.eq_one_iff 5 (by decide)]; decide
    rw [hL] at heuler
    simp only [Int.cast_one, map_one, one_mul] at heuler
    -- ω^p = ω
    have hωp : ω ^ p = ω := by
      have : 2 * (ω ^ p - ω) = 0 := by linear_combination hfrob_s.symm.trans heuler
      have := (u2.mul_right_eq_zero).mp this
      linear_combination this
    have hω'p : (1 - ω) ^ p = 1 - ω := by rw [hfrob_ω', hωp]
    apply extract
    have a : ω ^ (p - 1) = 1 := by
      apply uω.mul_left_cancel
      rw [← _root_.pow_succ', hp1, hωp, mul_one]
    have b : (1 - ω) ^ (p - 1) = 1 := by
      apply uω'.mul_left_cancel
      rw [← _root_.pow_succ', hp1, hω'p, mul_one]
    rw [a, b, sub_self]
  · intro hmod
    have hL : legendreSym p 5 = -1 := by
      rw [legendre_five p h2]
      rcases hmod with h | h <;> rw [h] <;> rw [legendreSym.eq_neg_one_iff] <;> decide
    rw [hL] at heuler
    simp only [Int.cast_neg, Int.cast_one, map_neg, map_one, neg_one_mul] at heuler
    have hωp : ω ^ p = 1 - ω := by
      have : 2 * (ω ^ p - (1 - ω)) = 0 := by
        linear_combination hfrob_s.symm.trans heuler
      have := (u2.mul_right_eq_zero).mp this
      linear_combination this
    have hω'p : (1 - ω) ^ p = ω := by rw [hfrob_ω', hωp]; ring
    apply extract
    rw [pow_succ, pow_succ, hωp, hω'p]
    ring

end VirtualEquiv
