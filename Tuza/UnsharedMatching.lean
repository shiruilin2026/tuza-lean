import Tuza.UnsharedHalf

/-! # At most one actual U referral misses the slots -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
open Credits (bit halfPow)
open Credits.Priority (key wins_pair)
variable (L : C.KLabels X.shortMembers) (M : ShortGrouping X.shortMembers L.red L.spoke)
    {π : Order V} {ρ : PageDraw V} {w : JointDraw V}
    {a b m d p l q : Sym2 V} {j' : PageGroup (Sym2 V)}

variable (hi' : i ∈ X.outsiders X.paidSitesAll) (A : C.Giant (X.entry i) f g m a r j')
    (J : C.SideBase (X.entry i) f p b d t) (ho : t ∉ extended G F)
    (H : X.GiantLong i f)
include h A

theorem u_bill_join (ht : T ∈ X.uBills L M i f) :
    ∃ j ∈ X.outsideSites, X.entry j ∈ X.paidSitesAll ∧ ∃ l k,
      C.PriorityJoin (X.entry i) (X.entry j) f l k ∧ T = {f,l,k} := by
  obtain ⟨ht,_,_,w,S,hs,l,y,k,W,rfl,_⟩ := mem_filter.mp ht
  have hy : f = y := by
    obtain ⟨_,_,_,_,_,heq⟩ := C.mem_basicTriangles.mp ht
    exact X.join_right h W A.first (by rw [heq];simp)
  subst y
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (X.all_sub hs)
  exact ⟨j,X.further_outside hj,hs,l,k,W.flip,insert_comm ..⟩

include hi hi' J ho H

theorem u_bill_off_slot (ht : T ∈ X.uBills L M i f)
    (hs : T ∉ C.slotContacts (X.entry i) f r d t) :
    ∃ S ∈ M.eligible ∅, L.red S = t ∧ C.OriginalShort S (L.long S) (L.short S) ∧
      ∃ k, C.PriorityJoin (X.entry i) S f (L.long S) k ∧ T = {f,L.long S,k} := by
  obtain ⟨j,_,_,l,k,Y,rfl⟩ := X.u_bill_join h L M A ht
  obtain ⟨hB,_,_,w,hw⟩ := mem_filter.mp ht
  rw [insert_comm] at hw
  rcases X.u_draw h hi L M hi' H Y.flip hw with ⟨_,hBC,_⟩|⟨hb,hel,rfl,hN⟩
  · have hh : k = r ∨ k = t := by
      by_contra! hn
      exact Y.giant_no_BC h hi A J hn.1 hn.2 hBC
    exact False.elim (hs (mem_union_left _ (mem_filter.mpr ⟨hB,by rcases hh with rfl|rfl <;> simp⟩)))
  obtain ⟨_,_,B⟩ := L.valid _ hb.1
  obtain ⟨hO,heq,_⟩ := (Y.giant_book h hi A J ho B hN).resolve_left hs
  exact ⟨_,hel,heq,hO,_,Y,rfl⟩

theorem u_original_one :
    (X.uBills L M i f \ C.slotContacts (X.entry i) f r d t).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro T ht U hu
  obtain ⟨S,hS,htS,_,k,Y,rfl⟩ := X.u_bill_off_slot h hi L M hi' A J ho H
    (mem_sdiff.mp ht).1 (mem_sdiff.mp ht).2
  obtain ⟨S',hS',htS',_,k',Y',rfl⟩ := X.u_bill_off_slot h hi L M hi' A J ho H
    (mem_sdiff.mp hu).1 (mem_sdiff.mp hu).2
  obtain rfl := (M.distinct ∅).1 hS hS' (htS.trans htS'.symm)
  rw [(Y.fixed_contact h Y').2]

end
end Tuza.ColorPlan.RegularIndex
