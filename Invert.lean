module

public import Mathlib.Data.Finset.Max
public import Cohort
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace Elastic.Invert
open Memory
variable {R : Type} [CommRing R] [IsDomain R] [CharZero R]

def Cap (X : List ℤ) (B : ℕ) := ∀ q ∈ X, q ≤ (B:ℤ)
def First (g : ℕ → R) (d : ℕ) := g d ≠ 0 ∧ ∀ r < d, g r = 0
def reading (g : ℕ → R) (X : List ℤ) (k : ℤ) :=
  (X.map (fun q => g (q-k).toNat)).sum

omit [IsDomain R] [CharZero R] in
theorem expand (X : List ℤ) (f : ℤ → R) (s : Finset ℤ) (h : ∀ q ∈ X, q ∈ s) :
    (X.map f).sum = ∑ q ∈ s, (X.count q : R)*f q := by
  induction X with
  | nil => simp
  | cons a X ih =>
    have ha := h a (by simp)
    rw [List.map_cons,List.sum_cons,ih (fun q hq => h q (by simp [hq]))]
    simp only [List.count_cons,beq_iff_eq,Nat.cast_add,add_mul,Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hbad; exact (hbad ha).elim

omit [IsDomain R] [CharZero R] in
theorem sat {g : ℕ → R} {d B : ℕ} (hg : First g d) {X : List ℤ}
    (hx : Cap X B) (hd : 0 < d) :
    reading g X ((B:ℤ)+1-d) = 0 := by
  induction X with
  | nil => rfl
  | cons a X ih =>
    have ha := hx a (by simp)
    change g _ + reading g X _ = 0
    rw [hg.2 _ (by omega),ih (fun q hq => hx q (by simp [hq])),add_zero]

/-- Any mismatch has a largest differing bin. Probe exactly there. -/
theorem bins {g : ℕ → R} {d B L : ℕ} (hg : First g d) (hd : 0 < d)
    {X Y : List ℤ} (hx : Cap X B) (hy : Cap Y B)
    (he : ∀ j : ℕ, L ≤ j → j ≤ B → reading g X ((j:ℤ)-d) = reading g Y ((j:ℤ)-d)) :
    ∀ j : ℤ, (L:ℤ) ≤ j → X.count j = Y.count j := by
  intro j hj
  let s := X.toFinset ∪ Y.toFinset
  have px (q : ℤ) (h : q ∈ X) : q ∈ s := by simp [s,h]
  have py (q : ℤ) (h : q ∈ Y) : q ∈ s := by simp [s,h]
  let t := s.filter (fun q => (L:ℤ) ≤ q ∧ X.count q ≠ Y.count q)
  by_contra h
  have js : j ∈ s := by
    by_contra hs
    exact h ((List.count_eq_zero_of_not_mem (fun a => hs (px j a))).trans
      (List.count_eq_zero_of_not_mem (fun a => hs (py j a))).symm)
  obtain ⟨q,hq,hm⟩ := t.exists_max_image id ⟨j,Finset.mem_filter.mpr ⟨js,hj,h⟩⟩
  obtain ⟨qs,lo,ne⟩ := Finset.mem_filter.mp hq
  have qb : q ≤ (B:ℤ) := by
    have u : q ∈ X ∨ q ∈ Y := by simpa [s] using qs
    exact u.elim (hx q) (hy q)
  have H := he q.toNat (by omega) (by omega)
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ q),reading,reading,
      expand X _ s px,expand Y _ s py,← sub_eq_zero,← Finset.sum_sub_distrib] at H
  rw [Finset.sum_eq_single q] at H
  · rw [show (q-(q-(d:ℤ))).toNat = d by omega,← sub_mul] at H
    exact ne (Nat.cast_injective (R := R) (sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right hg.1)))
  · intro r hr hrq
    by_cases eq : X.count r = Y.count r
    · rw [eq,sub_self]
    have lt : r < q := by
      by_contra! le
      have m : r ≤ q := hm r (Finset.mem_filter.mpr ⟨hr,by omega,eq⟩)
      omega
    rw [hg.2 _ (by omega),mul_zero,mul_zero,sub_self]
  · intro hbad; exact (hbad qs).elim

theorem invert {g : ℕ → R} {d B : ℕ} (hg : First g d) (hd : 0 < d)
    {X Y : List ℤ} (nx : Elastic.Memory.Nonneg X) (ny : Elastic.Memory.Nonneg Y) (hx : Cap X B) (hy : Cap Y B)
    {a b : R}
    (he : ∀ j : ℕ, j ≤ B+1 → a + reading g X ((j:ℤ)-d) = b + reading g Y ((j:ℤ)-d)) :
    a = b ∧ X.Perm Y := by
  have u := he (B+1) le_rfl
  rw [Nat.cast_add,Nat.cast_one,sat hg hx hd,sat hg hy hd,add_zero,add_zero] at u
  refine ⟨u,List.perm_iff_count.mpr ?_⟩
  intro j
  by_cases hj : 0 ≤ j
  · apply bins (L:=0) hg hd hx hy _ j (by omega)
    intro i _ hi
    exact add_left_cancel (u ▸ he i (by omega) : b + _ = b + _)
  · rw [List.count_eq_zero_of_not_mem (fun h => hj (nx j h)),
        List.count_eq_zero_of_not_mem (fun h => hj (ny j h))]
end Elastic.Invert
