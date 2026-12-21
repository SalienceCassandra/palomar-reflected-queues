module

public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.BigOperators

/-!
# Optimal fixed tests for reflected queue populations

At each event, start a queue at zero, add the event to all active queues
and replace each negative load by zero. Add the squares of the updated
loads to the score. Sum scores over histories, including repetitions.

Each test appends one fixed finite list of integers to each history of
a fresh copy of the original population. It returns one integer including
all earlier charges. The target is agreement of the scores for every
possible common continuation, including the empty continuation.

The original histories have the same known length n ≥ 2, and each of
their events is in {-1, 0, 1}. Tests are fixed as a function of n alone.
The decoder may or may not be given the population size. There is no
bound on multiplicities. These minima concern nonadaptive tests.
-/

@[expose] public section

namespace Elastic.Stack

/-- Push a new empty queue and advance all queues through one increment. -/
def next (x : ℤ) (qs : List ℤ) : List ℤ :=
  (0 :: qs).map (fun q => max 0 (q + x))

/-- Sum of squared workloads at one endpoint. -/
def sq (qs : List ℤ) : ℤ := (qs.map (fun q => q*q)).sum

/-- Straight reference evaluation, updating every start at each endpoint. -/
def slow (qs : List ℤ) : List ℤ → ℤ
  | [] => 0
  | x :: xs =>
    let rs := next x qs
    sq rs + slow rs xs

end Elastic.Stack

namespace Elastic.Distinguish
open Elastic.Stack

/-- Score the whole history from an empty list of initial loads. -/
def past (xs : List ℤ) := slow [] xs

end Elastic.Distinguish

namespace Elastic.Cohort
open Elastic.Distinguish

/-- A finite population, with repetitions retained. -/
abbrev Population := List (List ℤ)

/-- The reading for one continuation, with the past score included. -/
def aggregate (P : Population) (ys : List ℤ) := (P.map (fun xs => past (xs++ys))).sum

end Elastic.Cohort

namespace Elastic.Fixed
open Cohort

/-- A sequence of integer events. -/
abbrev Word := List ℤ

/-- The input alphabet restriction applies only to the original histories. -/
def Valid (n : ℕ) (w : Word) := w.length = n ∧ ∀ x ∈ w, -1 ≤ x ∧ x ≤ 1

/-- All original histories have length n and obey the event bound. -/
def Allowed (n : ℕ) (P : Population) := ∀ w ∈ P, Valid n w

/-- Equality on the tests forces equality after every continuation.
When size is known, only populations of equal size are compared. -/
def Complete {ι : Type} (n : ℕ) (known : Bool) (tests : ι → Word) :=
  ∀ P Q : Population, Allowed n P → Allowed n Q →
    (known = true → P.length = Q.length) →
    (∀ i, aggregate P (tests i) = aggregate Q (tests i)) →
    ∀ y, aggregate P y = aggregate Q y

/-- Append 0, -1, ..., -n in separate experiments. -/
def knownTests (n : ℕ) (i : Fin (n+1)) : Word := [-(i.val:ℤ)]

/-- Include one additional experiment with event +1. -/
def unknownTests (n : ℕ) (i : Fin (n+2)) : Word := [-((i.val:ℤ)-1)]

variable {n : ℕ}

/-- With size supplied, the n + 1 tests suffice and every complete fixed
family, even one using arbitrarily long continuations, has at least n + 1 tests. -/
theorem optimalKnown (hn : 2 ≤ n) :
    Complete n true (knownTests n) ∧
    ∀ k : ℕ, ∀ t : Fin k → Word, Complete n true t → n+1 ≤ k := by
  sorry

/-- With size unknown, the analogous sharp minimum is n + 2 tests. -/
theorem optimalUnknown (hn : 2 ≤ n) :
    Complete n false (unknownTests n) ∧
    ∀ k : ℕ, ∀ t : Fin k → Word, Complete n false t → n+2 ≤ k := by
  sorry

end Elastic.Fixed
