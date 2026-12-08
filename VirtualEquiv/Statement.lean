import Mathlib

/-!
# Statement: Schmieding–Simon, Question 1.11 / 7.18 (positive density of primes)

S. Schmieding and C.-L. Simon, *Isogenies of minimal Cantor systems: from Sturmian to Denjoy and
interval exchanges* (arXiv:2503.02168; Ergodic Theory Dynam. Systems, 2026), ask:

> For a subset `ℕ' ⊂ ℕ`, say that `α, β` are `ℕ'`-virtually `PGL₂(ℤ)`-equivalent when for all
> `n ∈ ℕ'` the numbers `nα, nβ` are `PGL₂(ℤ)`-equivalent. For which subsets `ℕ'` does
> `ℕ'`-virtual `PGL₂(ℤ)`-equivalence imply `PGL₂(ℤ)`-equivalence, or further equality up to sign
> and addition by an integer? [...] What if `ℕ'` is a subset of primes of positive Dirichlet density?

We formalise the answer to the second part ("equality up to sign and addition by an integer"):
**it is not implied.** For `α = φ/2`, `β = (φ - 1)/2` (`φ` the golden ratio) and every prime
`p ≡ 7, 11, 13, 14 (mod 15)`, the numbers `pα` and `pβ` are `PGL₂(ℤ)`-equivalent, this set of primes
has Dirichlet density `1/2`, and `α ≠ ±β (mod ℤ)`.

(The first part, `PGL₂(ℤ)`-equivalence of `α` and `β`, does hold here; it is not formalised.)

The density value uses one cited theorem, Dirichlet's theorem in density form, as the explicit
hypothesis `DirichletDensityTheorem`. Everything else is proved from Mathlib.
-/

open Filter Topology

namespace VirtualEquiv

/-- `PGL₂(ℤ)`-equivalence of real numbers: `y = (a x + b) / (c x + d)` for an integer matrix
`[[a, b], [c, d]]` of determinant `±1` (with nonzero denominator). -/
def PGLEquiv (x y : ℝ) : Prop :=
  ∃ a b c d : ℤ, (a * d - b * c = 1 ∨ a * d - b * c = -1) ∧
    (c : ℝ) * x + d ≠ 0 ∧ y = (a * x + b) / (c * x + d)

/-- The authors' example (Example 7.17): `α = φ / 2`. -/
noncomputable def α : ℝ := Real.goldenRatio / 2

/-- The authors' example (Example 7.17): `β = (φ - 1) / 2`. -/
noncomputable def β : ℝ := (Real.goldenRatio - 1) / 2

/-- The set of primes `p ≡ 7, 11, 13, 14 (mod 15)`. -/
def goodPrimes : Set ℕ :=
  {p | p.Prime ∧ (p % 15 = 7 ∨ p % 15 = 11 ∨ p % 15 = 13 ∨ p % 15 = 14)}

/-- `x = ±y (mod ℤ)`: `x - y` or `x + y` is an integer. -/
def EqPlusMinusModInt (x y : ℝ) : Prop :=
  ∃ k : ℤ, x = y + k ∨ x = -y + k

/-! ## Dirichlet density of a set of primes -/

open Classical in
/-- `∑_{p ∈ S, p prime} p^(-s)`, for real `s` (summable for `s > 1`). -/
noncomputable def primeZetaSum (S : Set ℕ) (s : ℝ) : ℝ :=
  ∑' n : ℕ, if n.Prime ∧ n ∈ S then (n : ℝ) ^ (-s) else 0

/-- The primes in `S` have Dirichlet density `δ`:
`(∑_{p ∈ S} p^(-s)) / (∑_p p^(-s)) → δ` as `s → 1⁺`. -/
def HasDirichletDensity (S : Set ℕ) (δ : ℝ) : Prop :=
  Tendsto (fun s : ℝ => primeZetaSum S s / primeZetaSum Set.univ s) (𝓝[>] 1) (𝓝 δ)

/-- **Cited theorem (hypothesis).** Dirichlet's theorem on primes in arithmetic progressions, in
density form (Dirichlet 1837; e.g. Serre, *A Course in Arithmetic*, Ch. VI, §4): for `q ≥ 1`
and an invertible residue `a` mod `q`, the primes `p ≡ a (mod q)` have Dirichlet density
`1 / φ(q)`. (Serre normalises by `log (1/(s-1))` instead of `∑_p p^(-s)`; the two agree because
`∑_p p^(-s) ~ log (1/(s-1))` as `s → 1⁺`, also in Serre, Ch. VI.) -/
def DirichletDensityTheorem : Prop :=
  ∀ (q : ℕ) (a : ZMod q), q ≠ 0 → IsUnit a →
    HasDirichletDensity {p | (p : ZMod q) = a} (1 / q.totient)

/-! ## Claims -/

/-- **Main claim (unconditional).** `α = φ/2` and `β = (φ-1)/2` are irrational, `pα` and `pβ` are
`PGL₂(ℤ)`-equivalent for every prime `p ≡ 7, 11, 13, 14 (mod 15)`, there are infinitely many such
primes, and `α ≠ ±β (mod ℤ)`. -/
def MainClaim : Prop :=
  Irrational α ∧ Irrational β ∧
    (∀ p ∈ goodPrimes, PGLEquiv (p * α) (p * β)) ∧
    goodPrimes.Infinite ∧
    ¬ EqPlusMinusModInt α β

/-- **Answer to the question, conclusion (ii)** (assuming Dirichlet's density theorem): there are
irrational `α, β` and a set `ℕ'` of primes of Dirichlet density `1/2` such that `nα, nβ` are
`PGL₂(ℤ)`-equivalent for every `n ∈ ℕ'`, but `α ≠ ±β (mod ℤ)`. -/
def DensityAnswerClaim : Prop :=
  DirichletDensityTheorem →
    ∃ a b : ℝ, Irrational a ∧ Irrational b ∧
      ∃ N' : Set ℕ, (∀ n ∈ N', n.Prime) ∧ HasDirichletDensity N' (1 / 2) ∧
        (∀ n ∈ N', PGLEquiv (n * a) (n * b)) ∧ ¬ EqPlusMinusModInt a b

/-- **Entry-point rule, "if" direction.** If `n` is even, or `n` divides a Fibonacci number `F_m`
with `3 ∤ m`, then `nα` and `nβ` are `PGL₂(ℤ)`-equivalent. (By the standard fact `n ∣ F_m ↔ z(n) ∣ m`,
not formalised here, the condition says that `3` does not divide the entry point `z(n)`, the least
`k ≥ 1` with `n ∣ F_k`.) -/
def EntryPointRuleIf : Prop :=
  ∀ n : ℕ, (Even n ∨ ∃ m : ℕ, n ∣ Nat.fib m ∧ ¬ 3 ∣ m) → PGLEquiv (n * α) (n * β)

end VirtualEquiv
