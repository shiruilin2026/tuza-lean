import Tuza.SpecialCut

/-! # The unused edge and the number of special bases

The choice at a closed strong single agrees with the unused edge of
Section 4. That edge is unique even when two basic lists are empty.
A fan never has an unused edge, so the optional choices are disjoint
from the required ones.
-/
namespace Tuza.ColorPlan
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S : Finset (Sym2 V)} {P : PageGroup (Sym2 V)}
    {a b x u : V} {e f : Sym2 V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

include h in
theorem UnusedChoice.at_single (U : C.UnusedChoice e) (hs : {S} ∈ F) (he : e ∈ S) :
    ∃ a b x, S = tri a b x ∧ e = s(a,b) ∧ C.StrongLengths a b x := by
  obtain ⟨a,b,x,rfl,ht,A⟩ := U
  have hmem : s(a,b) ∈ support {tri a b x} := by simp [tri]
  exact ⟨a,b,x,singleton_injective (h.feasible.owner hs ht
    (by simpa using he : s(a,b) ∈ support {S}) hmem),rfl,A⟩

theorem ClosedAt.unused (A : C.ClosedAt S P) :
    ∃ e ∈ S, C.UnusedChoice e ∧ e ∈ closings G P := by
  obtain ⟨_,hs,a,b,x,rfl,he,L⟩ := A
  exact ⟨s(a,b),by simp [tri],⟨a,b,x,rfl,hs,L⟩,he⟩

include h in
theorem mem_closedStrong_iff :
    S ∈ C.closedStrong ↔ {S} ∈ F ∧
      ∃ e ∈ S, C.UnusedChoice e ∧ ∃ P ∈ books (F \ C.B), e ∈ closings G P := by
  constructor
  · intro hS
    obtain ⟨P,A⟩ := mem_closedStrong.mp hS
    obtain ⟨e,he,U,hc⟩ := A.unused
    exact ⟨A.2.1,e,he,U,P,A.1,hc⟩
  rintro ⟨hs,e,he,U,P,hp,hc⟩
  obtain ⟨a,b,x,rfl,rfl,L⟩ := U.at_single h hs he
  exact mem_closedStrong.mpr ⟨P,hp,hs,a,b,x,rfl,hc,L⟩

include h hinj

theorem StrongLengths.only_unused (L : C.StrongLengths a b x)
    (he : e ∈ tri a b x) (U : C.UnusedChoice e) : e = s(a,b) := by
  have hem := U.empty h hinj
  have hex := (U.exclusion h hinj).2
  rw [tri,mem_insert,mem_insert,mem_singleton] at he
  rcases he with he|rfl|he
  · exact he
  · exfalso
    have h0 := congrArg card hem
    rw [card_empty] at h0
    rcases L with ⟨hl,_⟩|L|L
    · omega
    · have := L.long
      omega
    have := L.long
    omega
  rw [eq_swap] at he
  subst e
  exfalso
  have h0 := congrArg card hem
  rw [card_empty] at h0
  rcases L with ⟨_,⟨hl,_⟩|⟨hl,_⟩⟩|L|L
  · omega
  · omega
  · have := L.short
    omega
  have hpos : (C.exteriorBases s(a,x)).Nonempty := card_pos.mp (by rw [L.exterior]; decide)
  have hsub : C.exteriorBases s(a,x) ⊆ C.baseTriangles s(a,x) := filter_subset _ _
  obtain ⟨k,hk⟩ := base_triangles_nonempty (hpos.mono hsub)
  exact hex ⟨k,.inr hk⟩

theorem UnusedChoice.unique (U : C.UnusedChoice e) (U' : C.UnusedChoice f)
    (hs : {S} ∈ F) (he : e ∈ S) (hf : f ∈ S) : e = f := by
  obtain ⟨a,b,x,rfl,rfl,L⟩ := U'.at_single h hs hf
  exact L.only_unused h hinj he U

theorem FanLengths.no_unused (L : C.FanLengths a b x u)
    (he : e ∈ tri a b x) : ¬ C.UnusedChoice e := by
  intro U
  have hz := congrArg card (U.empty h hinj)
  rw [card_empty] at hz
  rw [tri,mem_insert,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|he
  · rw [← C.card_basicTips,L.first,card_singleton] at hz
    contradiction
  · have := L.long
    omega
  rw [he,eq_swap,← C.card_basicTips,L.second,card_singleton] at hz
  contradiction

theorem FanLengths.not_closedStrong (L : C.FanLengths a b x u) :
    tri a b x ∉ C.closedStrong := by
  intro hm
  obtain ⟨_,e,he,U,_⟩ := (mem_closedStrong_iff h).mp hm
  exact L.no_unused h hinj he U

theorem ClosedAt.chosen_closing (A : C.ClosedAt S P) (U : C.UnusedChoice e)
    (he : e ∈ S) : e ∈ closings G P := by
  obtain ⟨f,hf,U',hc⟩ := A.unused
  rwa [U.unique h hinj U' A.2.1 he hf]

theorem SpecialSelection.chosen_closing {X : Finset (Finset (Sym2 V))}
    (M : C.SpecialSelection X) (hs : S ∈ C.closedStrong)
    (U : C.UnusedChoice e) (he : e ∈ S) :
    e ∈ closings G (M.book ⟨S,M.required hs⟩) :=
  (M.strong _ hs).chosen_closing h hinj U he

theorem SpecialSelection.count_bases {X : Finset (Finset (Sym2 V))}
    (M : C.SpecialSelection X) : (bases M.selected).card = X.card :=
  ((M.specialBooks h hinj).card_bases h.feasible).trans (M.count h.feasible)

end Tuza.ColorPlan
