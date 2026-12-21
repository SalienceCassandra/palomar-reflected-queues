module

public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Cohort
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section

namespace Elastic.Fixed
open Cohort Distinguish Memory Stack
abbrev Word := List ℤ
def Valid (n : ℕ) (w : Word) := w.length = n ∧ ∀ x ∈ w, -1 ≤ x ∧ x ≤ 1
def Allowed (n : ℕ) (P : Population) := ∀ w ∈ P, Valid n w

def Complete {ι : Type} (n : ℕ) (known : Bool) (tests : ι → Word) :=
  ∀ P Q : Population, Allowed n P → Allowed n Q →
    (known = true → P.length = Q.length) →
    (∀ i, aggregate P (tests i) = aggregate Q (tests i)) →
    ∀ y, aggregate P y = aggregate Q y

variable {n : ℕ}
abbrev Idx (n : ℕ) := Option (Option (Fin n))
def hill (i : Fin n) : Word :=
  List.replicate (n-(i.val+1)) 0 ++ List.replicate (i.val+1) 1
def base (n : ℕ) : Word := List.replicate n 0
def flash (n : ℕ) : Word := [1,-1] ++ base (n-2)
def w : Idx n → Word
  | none => base n
  | some none => flash n
  | some (some i) => hill i

theorem valid (hn : 2 ≤ n) (i : Idx n) : Valid n (w i) := by
  rcases i with _|(_|j) <;> simp [Valid,w,base,flash,hill,List.mem_replicate] <;>
    omega

theorem quiet (m t : ℕ) :
    slow (base m) (base t) = 0 ∧ queues (base m) (base t) = base (m+t) := by
  induction t generalizing m with
  | zero => simp [base,slow,queues]
  | succ t ih =>
    have a : Elastic.Stack.next 0 (base m) = base (m+1) := by
      simp [Elastic.Stack.next,base,List.replicate_succ,List.map_replicate]
    have b : sq (base (m+1)) = 0 := by
      simp [Elastic.Stack.sq,base,List.map_replicate,List.sum_replicate]
    rw [show base (t+1) = 0 :: base t from List.replicate_succ,slow,queues,a]
    simp only [b,zero_add]
    simpa only [show m+1+t = m+(t+1) by omega] using ih (m+1)

theorem zeroFacts (n : ℕ) : past (base n) = 0 ∧ past (flash n) = 1 ∧
    ∀ k : ℤ, 0 ≤ k → probe (stock (base n)) k = 0 ∧ probe (stock (flash n)) k = 0 := by
  have hb : stock (base n) = base (0+n) := (quiet 0 n).2
  have hf : stock (flash n) = base (2+(n-2)) := by
    change queues [0,0] (base (n-2)) = _
    exact (quiet 2 _).2
  refine ⟨(quiet 0 n).1, ?_, ?_⟩
  · change (1:ℤ) + (0 + slow (base 2) (base (n-2))) = 1
    rw [(quiet 2 _).1]; decide
  · intro k hk
    rw [hb,hf]
    constructor <;> apply cleared <;> intro q h <;>
      obtain ⟨_,rfl⟩ := List.mem_replicate.mp h <;> exact hk

theorem curve (i : Fin n) (k : ℤ) :
    (i.val < k → probe (stock (hill i)) k = 0) ∧
    (k = i.val → 0 < probe (stock (hill i)) k) := by
  have h : Elastic.Memory.Nonneg (hill i) := by
    intro x hx
    simp [hill,List.mem_replicate] at hx
    omega
  have s : (hill i).sum = (i.val:ℤ)+1 := by
    simp [hill,List.sum_replicate]
  rw [stock,transparent h]
  exact ⟨fun _ => exhausted h (by omega),fun _ => active (by omega) (by omega)⟩

theorem indep (a : Idx n → ℤ) (mass : ∑ i, a i = 0)
    (all : ∀ y : Word, ∑ i, a i * past (w i ++ y) = 0) : ∀ i, a i = 0 := by
  have total := all []
  simp only [List.append_nil] at total
  obtain ⟨hb,hf,hz⟩ := zeroFacts n
  have small : ∀ i : Fin n, a (some (some i)) = 0 := by
    by_contra! bad
    let S := Finset.univ.filter (fun i : Fin n => a (some (some i)) ≠ 0)
    have ne : S.Nonempty := by obtain ⟨i,h⟩ := bad; exact ⟨i,by simpa [S]⟩
    obtain ⟨i,hi,hmax⟩ := S.exists_max_image Fin.val ne
    have H := all [-(i.val:ℤ)]
    have hi0 : 0 ≤ (i.val:ℤ) := by omega
    simp only [last_symbol,max_eq_left (neg_nonpos.mpr hi0),zero_mul,zero_add,
      mul_add,Finset.sum_add_distrib,total] at H
    rw [Fintype.sum_option,Fintype.sum_option] at H
    simp only [w,(hz _ hi0).1,(hz _ hi0).2,mul_zero,zero_add] at H
    rw [Finset.sum_eq_single i] at H
    · exact (mul_ne_zero (Finset.mem_filter.mp hi).2 (ne_of_gt ((curve i _).2 rfl))) H
    · intro j _ hj
      by_cases z : a (some (some j)) = 0
      · rw [z,zero_mul]
      have hle := hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩)
      rw [(curve j _).1 (by omega),mul_zero]
    · simp
  rw [Fintype.sum_option,Fintype.sum_option] at total mass
  simp only [w,hb,hf,small,zero_mul,mul_zero,mul_one,Finset.sum_const_zero,add_zero,zero_add] at total
  simp only [small,total,Finset.sum_const_zero,add_zero] at mass
  rintro (_|(_|i))
  · exact mass
  · exact total
  · exact small i

noncomputable def copies (b : Idx n → ℕ) : Population :=
  Finset.univ.toList.flatMap (fun i => List.replicate (b i) (w i))

theorem legal (hn : 2 ≤ n) (b : Idx n → ℕ) : Allowed n (copies b) := by
  intro x h
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hi
  exact valid hn i

theorem evaluation (b : Idx n → ℕ) (f : Word → ℤ) :
    ((copies b).map f).sum = ∑ i, (b i:ℤ) * f (w i) := by
  rw [copies,List.map_flatMap,List.flatMap_def,List.sum_flatten,List.map_map]
  simp only [Function.comp_def,List.map_replicate,List.sum_replicate,nsmul_eq_mul,
    Finset.sum_map_toList]

theorem split (a : Idx n → ℤ) (f : Word → ℤ) :
    (∑ i, a i * f (w i)) = 0 ↔
    ((copies (fun i => (a i).toNat)).map f).sum =
    ((copies (fun i => (-a i).toNat)).map f).sum := by
  rw [evaluation,evaluation,← sub_eq_zero (a := ∑ i, ((a i).toNat:ℤ)*f (w i)),← Finset.sum_sub_distrib]
  have e (i : Idx n) : a i * f (w i) =
      ((a i).toNat:ℤ)*f (w i) - ((-a i).toNat:ℤ)*f (w i) := by
    rw [← sub_mul,show ((a i).toNat:ℤ) - ((-a i).toNat:ℤ) = a i by omega]
  simp only [e]

theorem lower {ι : Type} [Fintype ι] (hn : 2 ≤ n) (f : ι → Word → ℤ)
    (suff : ∀ P Q, Allowed n P → Allowed n Q →
      (∀ j, (P.map (f j)).sum = (Q.map (f j)).sum) →
      ∀ y, aggregate P y = aggregate Q y) : n+2 ≤ Fintype.card ι := by
  have li : LinearIndependent ℤ (fun i : Idx n => fun j => f j (w i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha
    have h := suff _ _ (legal hn (fun i => (a i).toNat)) (legal hn (fun i => (-a i).toNat))
      (fun j => (split a (f j)).mp (by
        have t := congrFun ha j
        simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using t))
    apply indep a
    · have hm := ((Cohort.future_iff _ _).mp h).1
      have l := (split a (fun _ => 1)).mpr (by simp [List.map_const',List.sum_replicate,hm])
      simpa using l
    · exact fun y => (split a (fun x => past (x++y))).mpr (h y)
  have hcard := li.fintype_card_le_finrank
  simp [Idx,Fintype.card_option] at hcard
  omega

theorem lowerUnknown {ι : Type} [Fintype ι] (hn : 2 ≤ n) {t : ι → Word}
    (h : Complete n false t) : n+2 ≤ Fintype.card ι :=
  lower hn (fun j x => past (x ++ t j)) (fun P Q hp hq he => h P Q hp hq (by simp) he)

theorem lowerKnown {ι : Type} [Fintype ι] (hn : 2 ≤ n) {t : ι → Word}
    (h : Complete n true t) : n+1 ≤ Fintype.card ι := by
  let f : Option ι → Word → ℤ
    | none => fun _ => 1
    | some j => fun x => past (x ++ t j)
  have b : n+2 ≤ Fintype.card (Option ι) := by
    apply lower hn f
    intro P Q hp hq he
    apply h P Q hp hq _ (fun j => he (some j))
    intro _
    simpa [f,List.map_const',List.sum_replicate] using he none
  rw [Fintype.card_option] at b
  omega
end Elastic.Fixed
