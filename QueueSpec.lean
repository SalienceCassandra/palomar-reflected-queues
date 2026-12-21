module

public import Mathlib.Tactic.Ring

@[expose] public section

/-!
The head of the list is the newest start. One empty queue starts immediately
before each increment. Its contribution is included at the current endpoint.
Charge each active queue the square of its workload after the update.
-/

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
