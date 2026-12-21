module

public import Distinguish

@[expose] public section

/-!
# Future equivalence of populations

A history is a list of signed events. Every position starts one queue. The
objective is the sum of squared terminal loads of all windows, with no reset
of the running score. A population keeps multiplicities. We ask for the sum
of the objectives after a common continuation. Different histories in the
same population do not interact, and the observation is additive.
-/

namespace Elastic.Cohort
open Elastic.Distinguish Elastic.Stack Elastic.Memory

abbrev Population := List (List ℤ)

def total (P : Population) := (P.map past).sum
def pool (P : Population) := P.flatMap stock
def aggregate (P : Population) (ys : List ℤ) := (P.map (fun xs => past (xs++ys))).sum

/-- One more empty queue will be started in each history at the next event. -/
def augmented (P : Population) := List.replicate P.length (0:ℤ) ++ pool P

theorem pool_nonneg (P : Population) : Elastic.Memory.Nonneg (pool P) := by
  intro q h
  obtain ⟨xs, _, hq⟩ := List.mem_flatMap.mp h
  exact stocks_nonneg xs q hq

theorem aug_nonneg (P : Population) : Elastic.Memory.Nonneg (augmented P) := by
  intro q h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
    exact le_rfl
  · exact pool_nonneg P q h

theorem probe_append (xs ys : List ℤ) (k : ℤ) :
    probe (xs++ys) k = probe xs k + probe ys k := by
  simp only [probe,List.map_append,List.sum_append]

theorem observe_one (P : Population) (k : ℤ) :
    aggregate P [-k] = total P + probe (augmented P) k := by
  induction P with
  | nil => simp [aggregate,total,augmented,pool,probe]
  | cons xs P ih =>
    have hs : aggregate (xs::P) [-k] = past (xs++[-k]) + aggregate P [-k] := rfl
    rw [hs,last_symbol,ih]
    simp only [total, augmented, pool, List.map_cons, List.sum_cons,
      List.length_cons, List.replicate_succ, List.cons_append,
      List.flatMap_cons, probe_cons, probe_append, zero_sub]
    omega

/-- A probe of an unsorted population sees only multiplicities. -/
theorem probe_perm {qs rs : List ℤ} (h : qs.Perm rs) (k : ℤ) :
    probe qs k = probe rs k :=
  (h.map _).sum_eq

def ordered (qs : List ℤ) := qs.mergeSort (fun q r => decide (q ≥ r))

theorem ordered_perm (qs : List ℤ) : (ordered qs).Perm qs := List.mergeSort_perm _ _

theorem ordered_desc (qs : List ℤ) : (ordered qs).Pairwise (· ≥ ·) := by
  have h := List.pairwise_mergeSort (le := fun q r : ℤ => decide (q ≥ r))
    (by simp; intros; omega) (by simp; intros; omega) qs
  simpa [ordered] using h

theorem ordered_nonneg {qs : List ℤ} (h : Elastic.Memory.Nonneg qs) : Elastic.Memory.Nonneg (ordered qs) :=
  fun q hq => h q ((ordered_perm qs).mem_iff.mp hq)

/-- Signed probes recover the multiset exactly. The sort is a proof device. -/
theorem recover_pool {qs rs : List ℤ} (hq : Elastic.Memory.Nonneg qs) (hr : Elastic.Memory.Nonneg rs)
    (he : ∀ k, probe qs k = probe rs k) : qs.Perm rs := by
  have hh : ordered qs = ordered rs := by
    apply probe_injective (ordered_nonneg hq) (ordered_nonneg hr)
      (ordered_desc qs) (ordered_desc rs)
    intro k
    rw [probe_perm (ordered_perm qs),probe_perm (ordered_perm rs),he]
  exact (ordered_perm qs).symm.trans (hh ▸ ordered_perm rs)

variable {P Q : Population}

/-- Without a known population size the extra zeros are part of the
recoverable multiset. -/
theorem augmented_iff (P Q : Population) :
    (∀ x, aggregate P [x] = aggregate Q [x]) ↔
    total P = total Q ∧ (augmented P).Perm (augmented Q) := by
  constructor
  · intro h
    let B := max (augmented P).sum (augmented Q).sum
    have hz (R : Population) (hb : (augmented R).sum ≤ B) : probe (augmented R) B = 0 :=
      cleared (fun _ hv => (le_abs_self _).trans ((small (aug_nonneg R) hv).trans hb))
    have ht := h (-B)
    rw [observe_one,observe_one,hz P (le_max_left _ _),hz Q (le_max_right _ _),
      add_zero,add_zero] at ht
    refine ⟨ht, recover_pool (aug_nonneg P) (aug_nonneg Q) ?_⟩
    intro k
    have hk := h (-k)
    rw [observe_one,observe_one,ht] at hk
    exact add_left_cancel hk
  · rintro ⟨ht,hm⟩ x
    simpa only [neg_neg] using
      (show aggregate P [-(-x)] = aggregate Q [-(-x)] by
        rw [observe_one,observe_one,ht,probe_perm hm])

theorem one_iff (hlen : P.length = Q.length) :
    (∀ x, aggregate P [x] = aggregate Q [x]) ↔
    total P = total Q ∧ (pool P).Perm (pool Q) := by
  rw [augmented_iff,augmented,augmented,hlen,List.perm_append_left_iff]

/-- Value from one preexisting queue, with no additional starts. -/
def follow (q : ℤ) : List ℤ → ℤ
  | [] => 0
  | x::xs =>
    let r := max 0 (q+x)
    r*r + follow r xs

/-- Existing queues and fresh starts contribute separately. -/
theorem separate (qs ys : List ℤ) :
    slow qs ys = slow [] ys + (qs.map (fun q => follow q ys)).sum := by
  induction ys generalizing qs with
  | nil => simp [slow,follow]
  | cons x ys ih =>
    simp only [slow]
    rw [ih (next x qs),ih (next x [])]
    simp only [next,Stack.sq,List.map_cons,List.map_nil,List.map_map,
      Function.comp_def,List.sum_cons,List.sum_nil,follow,List.sum_map_add]
    ring

/-- The entire future depends on just population size, accumulated total,
and the pooled workload multiset. -/
theorem decomposition (P : Population) (ys : List ℤ) :
    aggregate P ys = total P + P.length * past ys +
      ((pool P).map (fun q => follow q ys)).sum := by
  induction P with
  | nil => simp [aggregate,total,pool]
  | cons xs P ih =>
    have hs : aggregate (xs::P) ys = past (xs++ys) + aggregate P ys := rfl
    have h : past (xs++ys) = past xs + slow (stock xs) ys := slow_append [] xs ys
    rw [hs,h,ih,separate]
    simp only [total,pool,past,List.flatMap_cons,List.map_cons,List.map_append,
      List.sum_cons,List.sum_append,List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

theorem sufficient (hl : P.length = Q.length) (ht : total P = total Q)
    (hp : (pool P).Perm (pool Q)) (ys : List ℤ) :
    aggregate P ys = aggregate Q ys := by
  rw [decomposition,decomposition,hl,ht,(hp.map _).sum_eq]

/-- Population reconstruction from one-event tests, with known mass. -/
theorem one_future (hl : P.length = Q.length) :
    (∀ x, aggregate P [x] = aggregate Q [x]) ↔
    (∀ ys, aggregate P ys = aggregate Q ys) := by
  constructor
  · intro h
    obtain ⟨ht,hp⟩ := (one_iff hl).mp h
    exact sufficient hl ht hp
  · intro h x
    exact h [x]

theorem follow_zero_one {qs : List ℤ} (h : Elastic.Memory.Nonneg qs) :
    (qs.map (fun q => follow q [0,1])).sum =
    (qs.map (fun q => follow q [0])).sum + (qs.map (fun q => follow q [1])).sum := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have hq := h q (by simp)
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [List.map_cons,List.sum_cons,ht]
    simp only [follow,add_zero,max_eq_right hq]
    omega

/-- Observing a zero immediately followed by a one detects the number of
fresh starts at the intermediate step. All prior contributions cancel. -/
theorem recover_mass (P : Population) :
    aggregate P [0,1] + total P - aggregate P [0] - aggregate P [1] = P.length := by
  rw [decomposition, decomposition, decomposition, follow_zero_one (pool_nonneg P),
    show past [0,1] = 2 by decide, show past [0] = 0 by decide, show past [1] = 1 by decide]
  ring

/-- One extra two-step observation recovers the mass even for histories of
heterogeneous lengths. -/
theorem two_iff (P Q : Population) :
    ((∀ x, aggregate P [x] = aggregate Q [x]) ∧ aggregate P [0,1] = aggregate Q [0,1]) ↔
    P.length = Q.length ∧ total P = total Q ∧ (pool P).Perm (pool Q) := by
  constructor
  · rintro ⟨h,h₀⟩
    have ht := ((augmented_iff P Q).mp h).1
    have hl : P.length = Q.length := by
      apply Int.ofNat_inj.mp
      rw [← recover_mass P,← recover_mass Q,h₀,ht,h 0,h 1]
    exact ⟨hl,(one_iff hl).mp h⟩
  · rintro ⟨hl,ht,hp⟩
    exact ⟨(one_iff hl).mpr ⟨ht,hp⟩,sufficient hl ht hp [0,1]⟩

theorem future_iff (P Q : Population) :
    (∀ ys, aggregate P ys = aggregate Q ys) ↔
    P.length = Q.length ∧ total P = total Q ∧ (pool P).Perm (pool Q) := by
  constructor
  · intro h
    exact (two_iff P Q).mp ⟨fun x => h [x],h _⟩
  · rintro ⟨hl,ht,hp⟩
    exact sufficient hl ht hp

theorem queue_size (qs xs : List ℤ) :
    (queues qs xs).length = qs.length + xs.length := by
  induction xs generalizing qs with
  | nil => rfl
  | cons x xs ih => rw [queues,ih,next,List.length_map,List.length_cons,List.length_cons]; omega

theorem same_horizon (P : Population) {n : ℕ} (h : ∀ w ∈ P, w.length = n) :
    (pool P).length = n * P.length := by
  induction P with
  | nil => simp [pool]
  | cons xs P ih =>
    have hx := h xs (by simp)
    have hp := ih (fun ys hy => h ys (List.mem_cons_of_mem _ hy))
    change (stock xs ++ pool P).length = _
    rw [List.length_append,stock,queue_size,hx,List.length_nil,hp,List.length_cons,mul_add,mul_one]
    omega

/-- A common prefix length is sufficient without a separate assumption
of equal population size. -/
theorem horizon_iff {n : ℕ} (hp : ∀ w ∈ P, w.length = n)
    (hq : ∀ w ∈ Q, w.length = n) :
    (∀ x, aggregate P [x] = aggregate Q [x]) ↔ (∀ ys, aggregate P ys = aggregate Q ys) := by
  constructor
  · intro h
    have hh := ((augmented_iff P Q).mp h).2.length_eq
    rw [augmented,augmented,List.length_append,List.length_append,List.length_replicate,
      List.length_replicate,same_horizon P hp,same_horizon Q hq] at hh
    have hl : P.length = Q.length := by
      apply Nat.mul_left_cancel (Nat.succ_pos n)
      rw [Nat.succ_mul,Nat.succ_mul,add_comm,add_comm _ Q.length]
      exact hh
    exact (one_future hl).mp h
  · exact fun h x => h [x]

/-- Without either equal masses or a shared horizon, single-event tests can
fail. Two empty histories and one history containing zero are the example. -/
theorem single_insufficient :
    (∀ x, aggregate [[],[]] [x] = aggregate [[0]] [x]) ∧
    aggregate [[],[]] [0,1] ≠ aggregate [[0]] [0,1] := by
  rw [augmented_iff]
  decide

def left : Population := [[0,0,1,0],[1,0,1,0]]
def right : Population := [[0,0,0,1],[1,1,0,0]]

/-- Four individually distinct response profiles cancel in pairs, for
every common continuation. Even one shared +1 separates the four individuals. -/
theorem paired_cancellation :
    (left ++ right).map (fun w => past (w ++ [1])) = [20,33,21,32] ∧
    total left = 20 ∧ total right = 20 ∧
    (pool left).Perm [0,0,1,1,1,1,1,2] ∧
    (pool right).Perm [0,0,1,1,1,1,1,2] ∧
    ∀ ys, aggregate left ys = aggregate right ys := by
  rw [future_iff]
  decide

end Elastic.Cohort
