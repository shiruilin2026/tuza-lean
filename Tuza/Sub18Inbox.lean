import Tuza.Sub18Remove

/-! # Deleting exactly the C4 inboxes served by the substitutions -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open FullCut RegularIndex
namespace WeakBatch
variable {K : C.BlockKit} {B : WeakBatch K} {h : IsOptimal (triangles G) F}
    {E : C.PrimeBatch J} {ι : Type*} [Fintype ι] {N : ι → C.Nomination}
    {A : C.TicketSheet (B.Line J ι)} {I : Type*} [Fintype I]

namespace RestrictedCohort
variable {S : B.Schema h E N A} (H : RestrictedCohort S I)

def ordinary := univ.filter fun j => (H.inbox j).dest ∉ H.recipients
def remaining (j : H.ordinary) := H.inbox j

theorem labels_left {r : C.scarceSites} (hr : r ∉ H.recipients) :
    ScarceTable.labels19 H.remaining r = ScarceTable.labels19 H.inbox r := by
  ext k
  constructor
  · intro hk
    obtain ⟨j,hj,hk⟩ := mem_image.mp hk
    exact mem_image.mpr ⟨j.val,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩,hk⟩
  intro hk
  obtain ⟨j,hj,hk⟩ := mem_image.mp hk
  have hh := (mem_filter.mp hj).2
  have hi : j ∈ H.ordinary := mem_filter.mpr ⟨mem_univ _,by rwa [hh]⟩
  exact mem_image.mpr ⟨⟨j,hi⟩,mem_filter.mpr ⟨mem_univ _,hh⟩,hk⟩

theorem labels_empty {r : C.scarceSites} (hr : r ∈ H.recipients) :
    ScarceTable.labels19 H.remaining r = ∅ := by
  apply eq_empty_of_forall_notMem
  intro k hk
  obtain ⟨j,hj,_⟩ := mem_image.mp hk
  have hh : (H.inbox j.val).dest = r := (mem_filter.mp hj).2
  exact (mem_filter.mp j.property).2 (hh.symm ▸ hr)

theorem left_unchanged (j : H.ordinary) :
    H.Y.debit19 H.remaining j = H.Y.debit19 H.inbox j.val := by
  unfold ScarceTable.debit19 ScarceTable.tariff19
  rw [H.labels_left (show (H.remaining j).dest ∉ H.recipients from (mem_filter.mp j.property).2)]
  rfl

theorem not_selected {i : E.singlesLeft} (hi : i ∉ H.bad) :
    Sum.inr i ∈ H.ordinary := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro hm
  obtain ⟨j,_,hj⟩ := mem_image.mp hm
  have hh := (H.flagged j).2.1
  have he : H.dest j.val = H.dest i := by
    rw [← E.target h H.off H.dest H.meet j.val,← E.target h H.off H.dest H.meet i]
    exact hj
  have hn : i ≠ j.val := fun hd => hi (hd.symm ▸ j.property)
  have ht : (H.receipt j).dest = H.dest j.val := E.target h H.off H.dest H.meet j.val
  rw [ht] at hh
  have hp : 2 ≤ (ScarceTable.labels19 H.inbox (H.dest j.val)).card :=
    two_senders h H.Y H.extra E H.off H.dest H.meet j.val (.inl ⟨i,hn,he.symm⟩)
  omega

theorem paid_elsewhere (i : E.singlesLeft) (hi : i ∉ H.bad) :
    H.Y.debit19 H.remaining ⟨.inr i,H.not_selected hi⟩ ≤ (A.unpairedRate (B.loc ι i) : ℝ) :=
  (H.left_unchanged _).le.trans (H.outside i hi)

theorem handled {W : C.MarkBuy} (hs : H.served W) (j : I ⊕ E.singlesLeft)
    (hj : j ∉ H.ordinary) {σ : C.B → Fin 3}
    (hn : ¬K.secured b σ c (H.inbox j).contact) :
    ¬Disjoint (H.inbox j).contact (W b σ c) := by
  have hd : (H.inbox j).dest ∈ H.recipients :=
    by_contra fun he => hj (mem_filter.mpr ⟨mem_univ _,he⟩)
  obtain ⟨i,_,he⟩ := mem_image.mp hd
  have hr : (H.inbox j).red = (H.receipt i).red :=
    H.label i (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,he.symm⟩,rfl⟩)
  have ht := ((H.inbox j).same_contact h.feasible H.Y (H.receipt i) he.symm hr).1
  rw [ht] at hn ⊢
  exact (hs i K b σ c).2.2.1 hn

end RestrictedCohort
end WeakBatch

end
end Tuza.ColorPlan

