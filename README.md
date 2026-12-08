# Virtual PGL₂(ℤ)-equivalence along a positive-density set of primes: a Lean proof

This repository contains a Lean 4 + Mathlib proof of the main result of the note *"Positive density of primes does
not force equality up to sign modulo ℤ in N′-virtual PGL₂(ℤ)-equivalence"*: an answer to part of a question of
Schmieding and Simon.

## The question

S. Schmieding and C.-L. Simon, *Isogenies of minimal Cantor systems: from Sturmian to Denjoy and interval exchanges*,
arXiv:2503.02168; Ergodic Theory Dynam. Systems (2026), doi:10.1017/etds.2026.10357. Question 1.11 in the introduction,
and Question 7.18 after their Example 7.17 (the same question; the wording below is that of Question 7.18):

> For a subset of ℕ′ ⊂ ℕ, say that α, β are ℕ′-virtually PGL₂(ℤ)-equivalent when for all n ∈ ℕ′ the numbers nα, nβ
> are PGL₂(ℤ)-equivalent. For which subsets ℕ′ does ℕ′-virtual PGL₂(ℤ)-equivalence imply PGL₂(ℤ)-equivalence, or
> further equality up to sign and addition by an integer? [Theorem 7.15] replies both positively when ℕ′ is a subset of
> primes of full Dirichlet density while [Example 7.17] shows that both are false when ℕ′ consists of the positive
> powers of a single prime (and we believe a similar construction extends this counter examples to ℕ′ the positive
> powers of any finite subset of primes. What if ℕ′ is a subset of primes of positive Dirichlet density?
>
> (Question 7.18 in v2 of arXiv:2503.02168; the bracketed references are to their Theorem 7.15 and Example 7.17.)

## The theorem in plain words

Let φ = (1 + √5)/2 be the golden ratio, and take the authors' own example α = φ/2, β = (φ − 1)/2.

**Theorem.** For every prime p ≡ 7, 11, 13 or 14 (mod 15), the numbers pα and pβ are PGL₂(ℤ)-equivalent, and
there are infinitely many such primes. But α ≠ ±β (mod ℤ). Assuming Dirichlet's theorem in density form (the one
hypothesis, see below), these primes form a set of Dirichlet density 1/2. (The question asks about Dirichlet
density; since the set is a union of residue classes, it also has natural density 1/2, but that is not formalised.)

So for a set of primes of positive Dirichlet density, virtual equivalence does **not** imply equality up to sign and
addition by an integer. This answers the second part of the question ("or further ...") negatively.
The first part (PGL₂(ℤ)-equivalence of α and β) does hold for this example; it is not formalised here.

The proof also gives one direction of the note's exact rule: if n is even, or n divides a Fibonacci number F_m with
3 ∤ m, then nα and nβ are PGL₂(ℤ)-equivalent. (By the standard fact that n | F_m exactly when the Fibonacci entry
point z(n) divides m, which is not formalised here, the condition says: n is even or 3 ∤ z(n).)

## The statement

Everything the theorems depend on is in [`VirtualEquiv/Statement.lean`](VirtualEquiv/Statement.lean), which imports
only Mathlib:

```lean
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
```

The proved theorems are

- `VirtualEquiv.mainClaim : MainClaim` (in `VirtualEquiv/Main.lean`), with no hypothesis;
- `VirtualEquiv.densityAnswerClaim : DensityAnswerClaim` (in `VirtualEquiv/Density.lean`);
- `VirtualEquiv.entryPointRuleIf : EntryPointRuleIf` (in `VirtualEquiv/Main.lean`).

## The hypothesis, in plain words

`DirichletDensityTheorem` is Dirichlet's theorem on primes in arithmetic progressions in its density form (Dirichlet
1837; see e.g. J.-P. Serre, *A Course in Arithmetic*, Ch. VI, §4): for every modulus q ≥ 1 and every residue a
that is invertible mod q, the primes p ≡ a (mod q) have Dirichlet density 1/φ(q). Serre divides the prime sum by
log(1/(s − 1)) rather than by Σ_p p^(−s); the two normalisations agree because Σ_p p^(−s) ~ log(1/(s − 1)) as s → 1⁺
(also in Serre, Ch. VI). Mathlib proves that each such class contains infinitely many primes (via L-series of residue
classes), and has a Dirichlet density for prime ideals of number fields with its basic properties, but not this density
theorem, so it is assumed here. It is used only for the value
1/2 of the density, in `DensityAnswerClaim`. `MainClaim` and `EntryPointRuleIf` use no hypothesis; in particular
`MainClaim` proves that the set of primes is infinite, from Mathlib's Dirichlet theorem.

Sanity checks of the density definition (in `VirtualEquiv/Density.lean`): the set of all primes has Dirichlet density
1 (`hasDirichletDensity_univ`, which shows the denominator is positive for s > 1) and the empty set has density 0.

## How to check it

```sh
# needs elan (https://github.com/leanprover/elan)
lake exe cache get     # download prebuilt Mathlib
lake build
lake env lean Axioms.lean
```

The last command prints

    'VirtualEquiv.mainClaim' depends on axioms: [propext, Classical.choice, Quot.sound]
    'VirtualEquiv.densityAnswerClaim' depends on axioms: [propext, Classical.choice, Quot.sound]
    'VirtualEquiv.entryPointRuleIf' depends on axioms: [propext, Classical.choice, Quot.sound]
    'VirtualEquiv.hasDirichletDensity_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
    'VirtualEquiv.hasDirichletDensity_empty' depends on axioms: [propext, Classical.choice, Quot.sound]

i.e. only Lean's three standard axioms: no `sorry`, no `native_decide`, no added axioms. `Axioms.lean` also checks
that the theorems have exactly the frozen statements.

## The proof in plain words

1. **An explicit matrix.** Write F_k for the Fibonacci numbers. Suppose n divides F_m and 3 divides m + 2 (so
   F_{m+2} is even). Put C = 2F_m/n and B = nF_{m+2}/2, both integers. Then

       nβ = (F_{m+1} · nα − B) / (−C · nα + F_{m+1}).

   This is a two-line check using only φ² = φ + 1 and F_{m+2} = F_m + F_{m+1}. The determinant is
   F_{m+1}² − F_m F_{m+2} = (−1)^m (Cassini's identity), and the denominator equals F_{m+1} − F_m φ = ψ^m ≠ 0,
   where ψ = (1 − √5)/2. For even n one can take m = 0, and then nβ = nα − n/2.
2. **Primes divide F_{p−1} or F_{p+1}.** Let p ≠ 2, 5 be prime. In the ring 𝔽_p[ω]/(ω² − ω − 1) put s = 2ω − 1, so
   s² = 5. Euler's criterion and quadratic reciprocity give s^p = (5/p)·s = (p/5)·s. The p-th power map is a ring
   map, so s^p = 2ω^p − 1. Hence ω^p = ω if p ≡ ±1 (mod 5), and ω^p = 1 − ω if p ≡ ±2 (mod 5). Using
   ω^k − (1 − ω)^k = F_k·s, with s invertible, this gives p | F_{p−1} in the first case and p | F_{p+1} in the
   second.
3. **The four classes mod 15.** If p ≡ 11, 14 (mod 15), then p ≡ ±1 (mod 5) and p ≡ 2 (mod 3): take m = p − 1. If
   p ≡ 7, 13 (mod 15), then p ≡ ±2 (mod 5) and p ≡ 1 (mod 3): take m = 2(p + 1), using F_{p+1} | F_{2(p+1)}. In both
   cases 3 | m + 2, so step 1 applies.
4. **Not equal up to sign mod ℤ.** α − β = 1/2 is not an integer, and α + β = φ − 1/2 is irrational.
5. **Density.** The set is the disjoint union of four invertible classes mod 15. Each has density 1/φ(15) = 1/8 by the
   hypothesis. The prime sums add, so the density is 4/8 = 1/2.
6. **Rule, "if" direction.** If n | F_m with 3 ∤ m, use m itself (if m ≡ 1 mod 3) or 2m (if m ≡ 2 mod 3) in step 1.

| File | Content |
|---|---|
| `Statement.lean` | definitions, the hypothesis `DirichletDensityTheorem`, the three claims |
| `Moebius.lean` | Cassini's identity; the explicit matrix (step 1) |
| `FibPrime.lean` | p ∣ F_{p−1} or p ∣ F_{p+1} (step 2) |
| `Main.lean` | steps 3, 4, 6; infinitely many such primes; `mainClaim`, `entryPointRuleIf` |
| `Density.lean` | step 5, `densityAnswerClaim`; sanity checks of the density definition |

## Deviations from the note, and what is not formalised

- The note proves an exact rule (Theorem 1 there): nφ/ℓ ~ n(φ−1)/ℓ if and only if gcd(z(ℓ′), z(n′)) divides 2,
  where z is the Fibonacci entry point. Only the "if" direction for ℓ = 2 is formalised. The "only if" direction
  (which uses Picard groups of quadratic orders) and the general ℓ are not.
- The note's proof for the primes goes through Picard groups and the fact z(p) | p − (5/p). The Lean proof writes
  down the matrix directly from p | F_{p−(5/p)}; no Picard groups are needed.
- Not formalised: the note's Proposition that (i) PGL₂(ℤ)-equivalence holds for every infinite set of primes (the
  authors' own argument), and its theorem on products of powers of a finite set of primes.
- PGL₂(ℤ)-equivalence is stated for all reals by the Möbius action of integer matrices of determinant ±1. The authors
  use the projective action of PGL₂(ℤ) on ℝP¹ and state their results for irrational numbers; for an irrational x the
  denominator cx + d is never 0, and α, β (hence nα, nβ) are irrational (proved), so the two relations agree.
- Dirichlet density is defined with real s → 1⁺ as the ratio of the prime sum over S to the prime sum over all primes.
  This agrees with the normalisation by log(1/(s − 1)) (see the hypothesis section). Its one needed input, Dirichlet's
  density theorem, is assumed as stated above.
- The Fibonacci entry point z(n) does not appear in the Lean statements; the condition is phrased as "n | F_m for
  some m with 3 ∤ m".

## Credits and context

The example α = φ/2, β = (φ − 1)/2 is the authors' own (their Example 7.17, an "almost counter-example"); they report
that fα ~ fβ experimentally for many odd f. The density-1/2 answer and the exact rule are from the note cited above.
Proved by Claude agents (in a human-designed research program). The formalisation verifies the correctness of the
proof; it is not itself a claim of novelty.

## Use of generative AI

The mathematics of the note was produced by AI agents (Anthropic Claude models, run in Claude Code) in a research
program designed and directed by the author in December 2026, and checked by AI referee passes. This Lean
formalisation was written by an AI agent on 7 December 2026. The author is responsible for the content; trust in the
theorem rests on the Lean check above, which anyone can rerun.

## Author

Jessica Liu, CUNY Graduate Center.

## License

Apache License 2.0 (see `LICENSE`).
