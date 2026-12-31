import Tuza.ShortSlots

/-! # K members remaining after the grouping and the first prepayments -/

namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)


structure KMember (C : ColorPlan G F) (S : Finset (Sym2 V)) (f e m a r : Sym2 V)
    (i : PageGroup (Sym2 V)) : Prop extends C.ShortSpoke S f e a r i where
  face : S = {f,e,m}
  gap : C.basicTriangles m = ∅
  empty : C.fullTriangles m = ∅
  extra : (C.OriginalShort S f e ∧ C.fullTriangles e = {{e,a,r}}) ∨
    (∃ b d s, C.SideBase S f e b d s ∧ s ∈ C.marks ∧ C.fullTriangles e = {{e,a,r},{e,b,s}})

def priceK (C : ColorPlan G F) (S : Finset (Sym2 V)) (f e : Sym2 V) : ℚ :=
  if C.OriginalShort S f e then 1 else 14/3

/-- The red and spoke functions need only be correct on the current
set. An empty input can always be dropped from a ledger. -/
structure KLabels (C : ColorPlan G F) (D : Finset (Finset (Sym2 V))) where
  red : Finset (Sym2 V) → Sym2 V
  spoke : Finset (Sym2 V) → Sym2 V
  short : Finset (Sym2 V) → Sym2 V
  long : Finset (Sym2 V) → Sym2 V
  valid : ∀ T ∈ D, ∃ m j, C.KMember T (long T) (short T) m (spoke T) (red T) j

namespace KLabels
variable {D : Finset (Finset (Sym2 V))} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (prepaid : Finset (Finset (Sym2 V)))

theorem group_exists : Nonempty (ShortGrouping D L.red L.spoke) :=
  ShortGrouping.exists_grouping .. 

theorem stars : C.ShortStars D L.short L.spoke L.red := by
  constructor
  intro T ht
  obtain ⟨m,j,H⟩ := L.valid T ht
  exact ⟨_,_,_,H.toShortSpoke⟩

def ask (S : Finset (Sym2 V)) (f : Sym2 V) :=
  (M.eligible prepaid).filter fun T =>
    ∃ t, C.PriorityJoin S T f (L.long T) t ∧ ¬ C.Obligation (L.long T) (L.red T) {f,L.long T,t}

def pay (S : Finset (Sym2 V)) (f : Sym2 V) :=
  ∑ T ∈ L.ask M prepaid S f, C.priceK T (L.long T) (L.short T)

theorem ask_sub : L.ask M prepaid S f ⊆ D :=
  ((filter_subset _ _).trans (M.eligible_sub prepaid)).trans M.sub

include h hinj
variable (A : C.Giant S f e m a r i) (U : C.SideBase S f p q d l) (hl : l ∉ extended G F)
include A U hl

theorem ask_dichotomy (ht : T ∈ L.ask M prepaid S f) :
    T ∈ C.slotSites S f r d l ∨
      (C.OriginalShort T (L.long T) (L.short T) ∧ L.red T = l) := by
  obtain ⟨n,j,H⟩ := L.valid T (L.ask_sub M prepaid ht)
  obtain ⟨t,J,hno⟩ := (mem_filter.mp ht).2
  have he := H.toShortSpoke.endpoint_of_lists h H.face H.gap J (.inl hno)
  exact (J.slot_or_original h hinj A U H.toShortSpoke hl he).imp_left (J.slot_site h.feasible)

/-- Only one original label can be charged outside the slot set. -/
theorem original_count :
    (L.ask M prepaid S f \ C.slotSites S f r d l).card ≤ 1 := by
  have aux {T} (ht : T ∈ L.ask M prepaid S f \ C.slotSites S f r d l) :
      T ∈ M.eligible prepaid ∧ L.red T = l := by
    obtain ⟨ha,hs⟩ := mem_sdiff.mp ht
    exact ⟨(mem_filter.mp ha).1,((L.ask_dichotomy h hinj M prepaid A U hl ha).resolve_left hs).2⟩
  exact card_le_one.mpr fun _ ht _ hu =>
    (M.distinct prepaid).1 (aux ht).1 (aux hu).1 ((aux ht).2.trans (aux hu).2.symm)

theorem pay_bound :
    L.pay M prepaid S f ≤
      5 * ((L.ask M prepaid S f ∩ C.slotSites S f r d l).card : ℚ) + 1 := by
  let B := L.ask M prepaid S f
  let R := C.slotSites S f r d l
  let fee := fun T => C.priceK T (L.long T) (L.short T)
  have h₁ : (∑ T ∈ B ∩ R, fee T) ≤ 5 * ((B ∩ R).card : ℚ) := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro T _
    unfold fee priceK
    split <;> norm_num
  have h₂ : (∑ T ∈ B \ R, fee T) ≤ 1 := by
    have h₀ : (B \ R).card ≤ 1 := L.original_count h hinj M prepaid A U hl
    refine le_trans (b := ∑ _T ∈ B \ R, (1:ℚ)) ?_ ?_
    · apply sum_le_sum
      intro T ht
      obtain ⟨ha,hs⟩ := mem_sdiff.mp ht
      have ho := ((L.ask_dichotomy h hinj M prepaid A U hl ha).resolve_left hs).1
      simp [fee,priceK,ho]
    simp [h₀]
  have hh := add_le_add h₁ h₂
  rw [sum_inter_add_sum_sdiff B R fee] at hh
  exact hh

end KLabels
end
end Tuza.ColorPlan
