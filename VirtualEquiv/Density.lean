import VirtualEquiv.Main

/-!
# Density `1/2`, assuming Dirichlet's theorem in density form

The set `goodPrimes` is the disjoint union of the four invertible classes `7, 11, 13, 14 (mod 15)`,
each of density `1/φ(15) = 1/8`, so the prime zeta sums add up and the density is `4/8 = 1/2`.
Also two sanity checks of the definition: all primes have density `1`, no primes density `0`.
-/

open Filter Topology

namespace VirtualEquiv

open Classical in
/-- The summand of `primeZetaSum`. -/
noncomputable def zterm (S : Set ℕ) (s : ℝ) (n : ℕ) : ℝ :=
  if n.Prime ∧ n ∈ S then (n : ℝ) ^ (-s) else 0

lemma primeZetaSum_eq (S : Set ℕ) (s : ℝ) : primeZetaSum S s = ∑' n, zterm S s n := rfl

lemma zterm_nonneg (S : Set ℕ) (s : ℝ) (n : ℕ) : 0 ≤ zterm S s n := by
  unfold zterm; split_ifs <;> positivity

lemma summable_zterm (S : Set ℕ) {s : ℝ} (hs : 1 < s) : Summable (zterm S s) := by
  refine Summable.of_nonneg_of_le (zterm_nonneg S s) (fun n => ?_)
    (Real.summable_nat_rpow.mpr (by linarith : -s < -1))
  unfold zterm; split_ifs
  · exact le_rfl
  · positivity

/-- The residue class of `r` modulo 15, as a set of naturals. -/
def cls (r : ℕ) : Set ℕ := {p | (p : ZMod 15) = (r : ZMod 15)}

lemma mem_cls (r n : ℕ) (hr : r < 15) : n ∈ cls r ↔ n % 15 = r := by
  rw [cls, Set.mem_ofPred_eq, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr]

lemma zterm_split (s : ℝ) (n : ℕ) :
    zterm goodPrimes s n =
      zterm (cls 7) s n + zterm (cls 11) s n + zterm (cls 13) s n + zterm (cls 14) s n := by
  unfold zterm
  simp only [goodPrimes, Set.mem_ofPred_eq, mem_cls 7 n (by norm_num), mem_cls 11 n (by norm_num),
    mem_cls 13 n (by norm_num), mem_cls 14 n (by norm_num)]
  by_cases hp : n.Prime
  · simp only [hp, true_and]
    split_ifs <;> first | (exfalso; omega) | ring
  · simp [hp]

lemma primeZetaSum_split {s : ℝ} (hs : 1 < s) :
    primeZetaSum goodPrimes s =
      primeZetaSum (cls 7) s + primeZetaSum (cls 11) s + primeZetaSum (cls 13) s +
        primeZetaSum (cls 14) s := by
  have s7 := summable_zterm (cls 7) hs
  have s11 := summable_zterm (cls 11) hs
  have s13 := summable_zterm (cls 13) hs
  have s14 := summable_zterm (cls 14) hs
  simp only [primeZetaSum_eq]
  rw [tsum_congr (zterm_split s), ((s7.add s11).add s13).tsum_add s14,
    (s7.add s11).tsum_add s13, s7.tsum_add s11]

lemma cls_density (hD : DirichletDensityTheorem) (r : ℕ) (hr : r.Coprime 15) :
    HasDirichletDensity (cls r) (1 / 8) := by
  have h := hD 15 (r : ZMod 15) (by norm_num) ((ZMod.isUnit_iff_coprime r 15).mpr hr)
  rw [show Nat.totient 15 = 8 by decide] at h
  exact_mod_cast h

theorem goodPrimes_density (hD : DirichletDensityTheorem) :
    HasDirichletDensity goodPrimes (1 / 2) := by
  have h := (((cls_density hD 7 (by norm_num)).add (cls_density hD 11 (by norm_num))).add
    (cls_density hD 13 (by norm_num))).add (cls_density hD 14 (by norm_num))
  rw [show (1 / 8 + 1 / 8 + 1 / 8 + 1 / 8 : ℝ) = 1 / 2 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [primeZetaSum_split (Set.mem_Ioi.mp hs), add_div, add_div, add_div]

theorem densityAnswerClaim : DensityAnswerClaim := fun hD =>
  ⟨α, β, irrational_α, irrational_β, goodPrimes, fun _ hn => hn.1, goodPrimes_density hD,
    goodPrime_equiv, not_eqPlusMinus⟩

/-! ## Sanity checks of the density definition -/

lemma primeZetaSum_univ_pos {s : ℝ} (hs : 1 < s) : 0 < primeZetaSum Set.univ s := by
  rw [primeZetaSum_eq]
  have h2 : 0 < zterm Set.univ s 2 := by
    unfold zterm
    simp only [Nat.prime_two, Set.mem_univ, and_self, ↓reduceIte]
    positivity
  exact h2.trans_le ((summable_zterm _ hs).le_tsum 2 (fun j _ => zterm_nonneg _ _ j))

/-- All primes have Dirichlet density `1`. -/
theorem hasDirichletDensity_univ : HasDirichletDensity Set.univ 1 := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (div_self (primeZetaSum_univ_pos (Set.mem_Ioi.mp hs)).ne').symm

/-- The empty set of primes has Dirichlet density `0`. -/
theorem hasDirichletDensity_empty : HasDirichletDensity ∅ 0 := by
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun s => ?_)
  simp [primeZetaSum_eq, zterm]

end VirtualEquiv
