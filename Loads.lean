module

public import QueueSpec
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
Workloads, reflected updates and responses to a single discharge.
-/

namespace Elastic.Memory
open Elastic.Stack

/-- Remaining squared workload after a discharge of k. -/
def probe (qs : List ℤ) (k : ℤ) :=
  (qs.map (fun q => max 0 (q-k) * max 0 (q-k))).sum

/-- On nonnegative inputs, each suffix ends with its ordinary sum. -/
def response : List ℤ → ℤ → ℤ
  | [], _ => 0
  | x :: xs, k =>
      max 0 ((x :: xs).sum-k) * max 0 ((x :: xs).sum-k) + response xs k

def Nonneg (xs : List ℤ) := ∀ x ∈ xs, 0 ≤ x

def queues (qs : List ℤ) : List ℤ → List ℤ
  | [] => qs
  | x :: xs => queues (Elastic.Stack.next x qs) xs

theorem slow_append (qs xs ys : List ℤ) :
    slow qs (xs ++ ys) = slow qs xs + slow (queues qs xs) ys := by
  induction xs generalizing qs with
  | nil => simp [queues, slow]
  | cons x xs ih => simp [queues, slow, ih, add_assoc]

theorem next_nonneg (x : ℤ) (qs : List ℤ) : Nonneg (Elastic.Stack.next x qs) := by
  intro q hq
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
  exact le_max_left _ _

theorem queues_nonneg (qs xs : List ℤ) (h : Nonneg qs) :
    Nonneg (queues qs xs) := by
  induction xs generalizing qs with
  | nil => exact h
  | cons x xs ih => exact ih _ (next_nonneg _ _)

theorem probe_step {qs : List ℤ} {x : ℤ} (hx : 0 ≤ x) (hq : Nonneg qs) (k : ℤ) :
    probe (Elastic.Stack.next x qs) k =
      max 0 (x-k) * max 0 (x-k) + probe qs (k-x) := by
  simp only [probe, Elastic.Stack.next, List.map_cons, List.map_map, List.sum_cons, zero_add,
    max_eq_right hx]
  congr 2
  apply List.map_congr_left
  intro q h
  simp only [Function.comp_apply, max_eq_right (add_nonneg (hq q h) hx)]
  rw [show q + x - k = q - (k-x) by omega]

theorem probe_response {qs xs : List ℤ} (h : Nonneg xs) (hq : Nonneg qs) (k : ℤ) :
    probe (queues qs xs) k = response xs k + probe qs (k - xs.sum) := by
  induction xs generalizing qs with
  | nil => simp [queues, response]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : Nonneg xs := fun q hq => h q (List.mem_cons_of_mem x hq)
    rw [queues, ih ht (next_nonneg _ _), probe_step hx hq, response, List.sum_cons,
      show x - (k-xs.sum) = x + xs.sum - k by omega,
      show k - xs.sum - x = k - (x + xs.sum) by omega]
    ring

theorem transparent {xs : List ℤ} (h : Nonneg xs) (k : ℤ) :
    probe (queues [] xs) k = response xs k := by
  rw [probe_response h (by simp [Nonneg])]
  simp [probe]

theorem single_probe (qs : List ℤ) {k : ℤ} (hk : 0 ≤ k) :
    slow qs [-k] = probe qs k := by
  simp [slow, Elastic.Stack.next, Elastic.Stack.sq, List.map_map, Function.comp_def, probe,
    sub_eq_add_neg, max_eq_left (neg_nonpos.mpr hk)]

theorem response_nonneg (xs : List ℤ) (k : ℤ) : 0 ≤ response xs k := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact add_nonneg (mul_self_nonneg _) ih

theorem sum_nonneg {xs : List ℤ} (h : Nonneg xs) : 0 ≤ xs.sum := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [List.sum_cons]
    exact add_nonneg (h x (by simp)) (ih (fun q ht => h q (List.mem_cons_of_mem x ht)))

theorem exhausted {xs : List ℤ} (h : Nonneg xs) {k : ℤ} (hk : xs.sum ≤ k) :
    response xs k = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : Nonneg xs := fun q hq => h q (List.mem_cons_of_mem x hq)
    rw [response, max_eq_left (sub_nonpos.mpr hk), ih ht (by rw [List.sum_cons] at hk; omega)]
    simp

theorem active {xs : List ℤ} {k : ℤ} (hk : 0 ≤ k) (ha : k < xs.sum) :
    0 < response xs k := by
  cases xs with
  | nil => simp at ha; omega
  | cons x xs =>
    have hp : 0 < max 0 ((x :: xs).sum-k) :=
      lt_max_of_lt_right (sub_pos.mpr ha)
    exact add_pos_of_pos_of_nonneg (mul_pos hp hp) (response_nonneg _ _)

theorem small {xs : List ℤ} (hx : Nonneg xs) {v : ℤ} (h : v ∈ xs) : |v| ≤ xs.sum := by
  rw [abs_of_nonneg (hx v h)]
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    have hn : Nonneg xs := fun q hq => hx q (List.mem_cons_of_mem a hq)
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | ht
    · exact le_add_of_nonneg_right (sum_nonneg hn)
    · exact (ih hn ht).trans (le_add_of_nonneg_left (hx a (by simp)))

end Elastic.Memory
