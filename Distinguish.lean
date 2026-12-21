module

public import Loads

@[expose] public section

/-!
The exact information retained by any deterministic state correct for every
future. A *single* extra signed increment suffices to distinguish inequivalent
histories, even with different lengths and arbitrary signs in both histories.
-/

namespace Elastic.Distinguish
open Elastic.Memory Elastic.Stack

def stock (xs : List ℤ) := queues [] xs
def past (xs : List ℤ) := slow [] xs

/-- Ordered suffix workloads including zeros. -/
theorem queues_ordered (qs xs : List ℤ) (hh : Elastic.Memory.Nonneg qs)
    (hs : qs.Pairwise (· ≤ ·)) : (queues qs xs).Pairwise (· ≤ ·) := by
  induction xs generalizing qs with
  | nil => exact hs
  | cons x xs ih =>
    apply ih _ (next_nonneg _ _)
    apply List.pairwise_map.mpr
    have ho : (0 :: qs).Pairwise (· ≤ ·) := List.pairwise_cons.mpr ⟨hh,hs⟩
    apply ho.imp
    intro a b hab
    omega

theorem sorted (xs : List ℤ) : (stock xs).reverse.Pairwise (· ≥ ·) :=
  List.pairwise_reverse.mpr (queues_ordered [] xs (by simp [Elastic.Memory.Nonneg]) (by simp))

theorem stocks_nonneg (xs : List ℤ) : Elastic.Memory.Nonneg (stock xs) :=
  queues_nonneg _ _ (by simp [Elastic.Memory.Nonneg])

theorem probe_cons (q : ℤ) (qs : List ℤ) (k : ℤ) :
    probe (q :: qs) k = max 0 (q-k)*max 0 (q-k) + probe qs k := by
  simp [probe]

theorem probe_nonneg (qs : List ℤ) (k : ℤ) : 0 ≤ probe qs k := by
  induction qs with
  | nil => simp [probe]
  | cons q qs ih => rw [probe_cons]; exact add_nonneg (mul_self_nonneg _) ih

theorem cleared {qs : List ℤ} {k : ℤ} (h : ∀ q ∈ qs, q ≤ k) :
    probe qs k = 0 := by
  induction qs with
  | nil => simp [probe]
  | cons q qs ih =>
    rw [probe_cons, max_eq_left (sub_nonpos.mpr (h q (by simp))),
      ih (fun a ha => h a (List.mem_cons_of_mem q ha)), zero_mul, zero_add]

theorem probe_pos {q k : ℤ} (hk : k < q) (qs : List ℤ) : 0 < probe (q :: qs) k := by
  have hp : 0 < max 0 (q-k) := lt_max_of_lt_right (sub_pos.mpr hk)
  rw [probe_cons]
  exact add_pos_of_pos_of_nonneg (mul_pos hp hp) (probe_nonneg _ _)

theorem order_probe {q r : ℤ} {qs rs : List ℤ}
    (hq : (q :: qs).Pairwise (· ≥ ·))
    (he : ∀ k, probe (q :: qs) k = probe (r :: rs) k) : r ≤ q := by
  by_contra! hlt
  have hz := he q
  have hx : ∀ v ∈ (q :: qs), v ≤ q := by
    intro v hv
    rcases List.mem_cons.mp hv with h | h
    · exact h.le
    · exact (List.pairwise_cons.mp hq).1 v h
  rw [cleared hx] at hz
  exact (probe_pos hlt rs).ne hz

/-- Once signed probes are permitted, even an extra zero is detectable.
Probing at −1 amounts to supplying one positive input event. -/
theorem probe_injective {qs rs : List ℤ} (hn : Elastic.Memory.Nonneg qs) (hm : Elastic.Memory.Nonneg rs)
    (hs : qs.Pairwise (· ≥ ·)) (hr : rs.Pairwise (· ≥ ·))
    (he : ∀ k, probe qs k = probe rs k) : qs = rs := by
  induction qs generalizing rs with
  | nil =>
    cases rs with
    | nil => rfl
    | cons r rs =>
      have hrp : -1 < r := by have := hm r (by simp); omega
      have h := he (-1)
      rw [show probe [] (-1) = 0 by simp [probe]] at h
      exact ((probe_pos hrp rs).ne h).elim
  | cons q qs ih =>
    cases rs with
    | nil =>
      have hqp : -1 < q := by have := hn q (by simp); omega
      have h := he (-1)
      rw [show probe [] (-1) = 0 by simp [probe]] at h
      exact ((probe_pos hqp qs).ne' h).elim
    | cons r rs =>
      have hqr := le_antisymm (order_probe hr (fun k => (he k).symm)) (order_probe hs he)
      subst r
      have ht : ∀ k, probe qs k = probe rs k := by
        intro k
        have h := he k
        rw [probe_cons, probe_cons] at h
        exact add_left_cancel h
      exact congrArg (List.cons q) (ih (fun x hx => hn x (List.mem_cons_of_mem q hx))
        (fun x hx => hm x (List.mem_cons_of_mem q hx)) (List.pairwise_cons.mp hs).2
        (List.pairwise_cons.mp hr).2 ht)

theorem last_symbol (xs : List ℤ) (k : ℤ) :
    past (xs ++ [-k]) = past xs + (max 0 (-k)*max 0 (-k) + probe (stock xs) k) := by
  rw [past, slow_append]
  simp [past, slow, Elastic.Stack.next, Elastic.Stack.sq, List.map_map, Function.comp_def,
    probe, stock, sub_eq_add_neg]

/-- Equality of finite summaries is equivalent to equality of *every*
one-step extension. The accumulated answer is itself recoverable by a
single large enough discharge. -/
theorem one_iff (xs ys : List ℤ) :
    (∀ x, past (xs ++ [x]) = past (ys ++ [x])) ↔
    past xs = past ys ∧ stock xs = stock ys := by
  constructor
  · intro h
    let B := max (stock xs).sum (stock ys).sum
    have hz (zs : List ℤ) (hb : (stock zs).sum ≤ B) : probe (stock zs) B = 0 :=
      cleared (fun _ hv => (le_abs_self _).trans ((small (stocks_nonneg zs) hv).trans hb))
    have hp := h (-B)
    rw [last_symbol, last_symbol, hz xs (le_max_left _ _), hz ys (le_max_right _ _)] at hp
    have htotal := add_right_cancel hp
    refine ⟨htotal, List.reverse_injective ?_⟩
    apply probe_injective (fun x hx => stocks_nonneg xs x (List.mem_reverse.mp hx))
      (fun y hy => stocks_nonneg ys y (List.mem_reverse.mp hy)) (sorted xs) (sorted ys)
    intro k
    have hk := h (-k)
    rw [last_symbol, last_symbol, htotal] at hk
    simpa only [probe, List.map_reverse, List.sum_reverse] using add_left_cancel (add_left_cancel hk)
  · rintro ⟨h₁,h₂⟩ x
    simp only [past, slow_append]
    rw [show slow [] xs = slow [] ys from h₁, show queues [] xs = queues [] ys from h₂]

/-- The pair (accumulated total, ordered current workloads) is a complete
invariant of the computation under arbitrary future input. -/
theorem future_iff (xs ys : List ℤ) :
    (∀ zs, past (xs ++ zs) = past (ys ++ zs)) ↔
    past xs = past ys ∧ stock xs = stock ys := by
  constructor
  · exact fun h => (one_iff xs ys).mp (fun x => h [x])
  · rintro ⟨h₁,h₂⟩ zs
    simp only [past, slow_append]
    rw [show slow [] xs = slow [] ys from h₁, show queues [] xs = queues [] ys from h₂]

theorem distinguishing_symbol {xs ys : List ℤ}
    (h : past xs ≠ past ys ∨ stock xs ≠ stock ys) :
    ∃ x, past (xs ++ [x]) ≠ past (ys ++ [x]) := by
  by_contra! he
  obtain ⟨h₁,h₂⟩ := (one_iff xs ys).mp he
  exact h.elim (· h₁) (· h₂)

end Elastic.Distinguish
