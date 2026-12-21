module

public import Lower
public import Invert

@[expose] public section

namespace Elastic.Fixed
open Memory Distinguish Cohort Invert
variable {n : ℕ}

theorem loads (xs qs : Word) (m : ℕ) (h : Cap qs m) (hw : ∀ x ∈ xs, x ≤ 1) :
    Cap (queues qs xs) (m + xs.length) := by
  induction xs generalizing qs m with
  | nil => simpa [queues]
  | cons x xs ih =>
    have hx := hw x (by simp)
    have hn : Cap (Stack.next x qs) (m+1) := by
      intro q hq
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
      rcases List.mem_cons.mp hr with rfl|hr
      · omega
      · have := h r hr; omega
    rw [queues,List.length_cons,show m+(xs.length+1)=m+1+xs.length by omega]
    exact ih _ _ hn (fun z hz => hw z (by simp [hz]))

theorem capped {P : Population} (hp : Allowed n P) : Cap (augmented P) n := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
    omega
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp h
  have u := loads x [] 0 (by simp [Cap]) (fun z hz => ((hp x hx).2 z hz).2)
  rw [zero_add,(hp x hx).1] at u
  exact u q hq

def sqNat (j : ℕ) : ℤ := (j:ℤ)*j
theorem firstSq : First sqNat 1 := by
  refine ⟨by decide, ?_⟩
  intro r hr
  rw [show r = 0 by omega]; decide

theorem readSq (P : Population) (k : ℤ) :
    aggregate P [-k] = total P + reading sqNat (augmented P) k := by
  rw [observe_one,probe,reading]
  congr 2
  apply List.map_congr_left
  intro q _
  simp [sqNat,max_comm]

theorem full {X Y : Word} (nx : Elastic.Memory.Nonneg X) (ny : Elastic.Memory.Nonneg Y) (hl : X.length = Y.length)
    (hp : ∀ j : ℤ, 1 ≤ j → X.count j = Y.count j) : X.Perm Y := by
  have away (q : ℤ) (h : q ≠ 0) : X.count q = Y.count q := by
    by_cases hq : 1 ≤ q
    · exact hp q hq
    rw [List.count_eq_zero_of_not_mem (fun a => by have := nx q a; omega),
        List.count_eq_zero_of_not_mem (fun a => by have := ny q a; omega)]
  apply List.perm_iff_count.mpr
  intro j
  by_cases hj : j = 0
  · subst j
    let s := insert (0:ℤ) (X.toFinset ∪ Y.toFinset)
    have e : (X.map (fun _ => (1:ℤ))).sum = (Y.map (fun _ => (1:ℤ))).sum := by
      simp [List.map_const',hl]
    rw [expand X _ s (by intro q h; simp [s,h]),expand Y _ s (by intro q h; simp [s,h]),
      ← sub_eq_zero,← Finset.sum_sub_distrib,Finset.sum_eq_single 0] at e
    · simpa [sub_eq_zero] using e
    · intro q _ h; rw [away q h,sub_self]
    · simp [s]
  exact away j hj

def knownTests (n : ℕ) (i : Fin (n+1)) : Word := [-(i.val:ℤ)]
def unknownTests (n : ℕ) (i : Fin (n+2)) : Word := [-((i.val:ℤ)-1)]

theorem upperKnown (n : ℕ) : Complete n true (knownTests n) := by
  intro P Q hp hq hm he
  have m := hm rfl
  have a := capped hp
  have b := capped hq
  have h (i : ℕ) (hi : i ≤ n) :
      total P + reading sqNat (augmented P) i = total Q + reading sqNat (augmented Q) i := by
    rw [← readSq,← readSq]
    exact he ⟨i,by omega⟩
  have t := h n le_rfl
  have z {X : Word} (hx : Cap X n) : reading sqNat X n = 0 := by
    simpa using sat firstSq hx (by decide)
  rw [z a,z b,add_zero,add_zero] at t
  have c : ∀ j : ℤ, 1 ≤ j → (augmented P).count j = (augmented Q).count j := by
    apply bins (L:=1) firstSq (by decide) a b
    intro j hj hj'
    have u := h (j-1) (by omega)
    rw [t,show ((j-1:ℕ):ℤ) = (j:ℤ) - ↑(1:ℕ) by omega] at u
    exact add_left_cancel u
  have l : (augmented P).length = (augmented Q).length := by
    simp only [augmented,List.length_append,List.length_replicate,
      same_horizon P (n:=n) (fun x hx => (hp x hx).1),
      same_horizon Q (n:=n) (fun x hx => (hq x hx).1),m]
  exact (one_future m).mp ((augmented_iff P Q).mpr
    ⟨t,full (aug_nonneg P) (aug_nonneg Q) l c⟩)

theorem upperUnknown (n : ℕ) : Complete n false (unknownTests n) := by
  intro P Q hp hq _ he
  apply (horizon_iff (n:=n) (fun x hx => (hp x hx).1) (fun x hx => (hq x hx).1)).mp
  apply (augmented_iff P Q).mpr
  apply invert firstSq (by decide) (aug_nonneg P) (aug_nonneg Q) (capped hp) (capped hq)
  intro j hj
  rw [← readSq,← readSq]
  exact he ⟨j,by omega⟩

theorem optimalKnown (hn : 2 ≤ n) :
    Complete n true (knownTests n) ∧
    ∀ k : ℕ, ∀ t : Fin k → Word, Complete n true t → n+1 ≤ k :=
  ⟨upperKnown n, fun _ _ h => by simpa using lowerKnown hn h⟩

theorem optimalUnknown (hn : 2 ≤ n) :
    Complete n false (unknownTests n) ∧
    ∀ k : ℕ, ∀ t : Fin k → Word, Complete n false t → n+2 ≤ k :=
  ⟨upperUnknown n, fun _ _ h => by simpa using lowerUnknown hn h⟩
end Elastic.Fixed
