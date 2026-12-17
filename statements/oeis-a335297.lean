import Mathlib

/-!
# A335297: a strong Goldbach-type asymptotic half-gap conjecture

Source: https://oeis.org/A335297

For each `m`, let `d(m)` be the minimal half-gap `(q - p) / 2` over odd-prime
representations `2m = p + q` with `p ≤ q`, taking `d(m) = ⊤` (`+∞`) when no
such representation exists, and set `r(m) = d(m) / m` in `ℝ≥0∞` (so a missing
representation has ratio `⊤`, distinct from the genuine `r(m) = 0` when `m` is
an odd prime).

The OEIS entry defines the strict right-to-left (suffix) records `IsRecord m`
of `r` (beginning `22, 46, 58, 146, ...`) and states a stronger form of the
Goldbach conjecture. The literal wording in the entry's comment conflates the
closed left endpoint `a(n) ≤ m < a(n+1)` (where `r(a(n)) > r(a(n+1))`, whereas
between consecutive strict records `r(m) < r(a(n+1))` holds on the open
interval `a(n) < m < a(n+1)`) and does not specify the value on missing
representations. Assigning `⊤` to missing representations and asking whether
`r(m) → 0` as `m → ∞` gives the clean, non-vacuous asymptotic formulation:
for every `ε > 0`, every sufficiently large `m` admits an odd-prime Goldbach
representation `2m = p + q` with both primes within `ε m` of `m` (which in
particular implies that there are infinitely many strict suffix records).
-/

namespace OMA.S_oeis_a335297

/-- `2m = p + q` with odd primes `p ≤ q`. -/
def GoldbachPair (m p q : ℕ) : Prop :=
  2 < p ∧ p.Prime ∧ p ≤ q ∧ q.Prime ∧ p + q = 2 * m

/-- The set of half-gaps `(q - p) / 2` (in `ℕ∞`) of the odd-prime Goldbach
representations of `2m`. -/
def halfGaps (m : ℕ) : Set ENat :=
  {g | ∃ p q : ℕ, GoldbachPair m p q ∧ g = (((q - p) / 2 : ℕ) : ENat)}

/-- The minimal half-gap in `ℕ∞`; equals `⊤` when `2m` has no odd-prime
Goldbach representation, and `0` iff `m` is an odd prime. -/
noncomputable def d (m : ℕ) : ENat :=
  sInf (halfGaps m)

/-- The relative half-gap `r(m) = d(m) / m` in `ℝ≥0∞`; equals `⊤` when `2m`
has no odd-prime Goldbach representation. -/
noncomputable def ratio (m : ℕ) : ENNReal :=
  (d m).toENNReal / (m : ENNReal)

/-- `m` is a strict right-to-left (suffix) record of `ratio`: `m ≥ 3` and every
larger index has strictly smaller ratio. -/
def IsRecord (m : ℕ) : Prop :=
  3 ≤ m ∧ ∀ k : ℕ, m < k → ratio k < ratio m

/-- Strong Goldbach-type asymptotic conjecture associated with A335297:
`ratio m → 0` as `m → ∞` (with missing representations having ratio `⊤`). -/
theorem main :
    Filter.Tendsto ratio Filter.atTop (nhds 0) := by
  sorry

end OMA.S_oeis_a335297
