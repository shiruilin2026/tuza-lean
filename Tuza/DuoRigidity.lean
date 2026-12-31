import Tuza.DuoCharge

/-! # Restricted opponents of doubled and large offers (§21) -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


def SideMarked (C : ColorPlan G F) (S : Edges V) (f : Sym2 V) :=
  ∃ e ∈ S, e ≠ f ∧ ∃ k, C.BaseKey e k ∧ k ∈ extended G F

namespace DuoRigid
variable (H : C.DuoRigid S f t) (J : C.PriorityJoin S R f e t)
include H

theorem fixed_color (hg : g ∈ S) (hne : g ≠ f) (A : C.ExteriorOption g r) : r = t := by
  obtain ⟨_,_,B⟩ := A.side hg hne
  exact H _ _ _ B.contact A.1 (.inr ⟨_,B.call⟩)

theorem no_two (hg : g ∈ S) (hne : g ≠ f) : ¬Two (C.ExteriorOption g) := by
  rintro ⟨k,l,A,B,hn⟩
  exact hn ((H.fixed_color hg hne A).trans (H.fixed_color hg hne B).symm)

theorem no_large : ¬C.DuoLarge S f := by
  rintro ⟨_,_,_,_,D,he⟩
  apply H.no_two D.left D.ef
  apply option_two
  rw [card_exteriorOptions D.single D.left]
  omega

include h J

theorem no_double : ¬C.DuoDouble S := by
  rintro ⟨_,_,_,_,_,rfl,D⟩
  obtain ⟨_,_,_,_,B,hq,hn⟩ := D.other_red h J
  exact hn (H _ _ _ B.contact hq (.inr ⟨_,B.call⟩))

theorem no_M : ¬C.AtM S f := by
  rintro ⟨_,_,_,_,B⟩
  exact B.off_join h J.flip (H _ _ _ B.side B.short.outer (.inl B.ordinary))

theorem no_P : ¬ C.PriorityP S f := by
  rintro ⟨_,a,ha,b,hb,ha',hb',hne,r,A,B⟩
  obtain rfl := H.fixed_color ha ha' A
  exact C.exterior_pair h J.left J.first ha hb ha'.symm hb'.symm hne
    (J.basic h.feasible).any (.inr A.2) (.inr B.2) J.outer

theorem marked_base (hs : S ∈ C.scarceSites) (hp : C.FanPriority S f) : C.SideMarked S f := by
  by_contra hm
  have hO (a) (ha : a ∈ S) (ha' : a ≠ f) (k) (hk : C.BaseKey a k) :
      C.ExteriorOption a k := ⟨fun he => hm ⟨a,ha,ha',k,hk,he⟩,hk⟩
  cases hp with
  | double ha ha' hw =>
    obtain ⟨k,l,hk,hl,hn⟩ := hw
    exact H.no_two ha ha' ⟨_,_,hO _ ha ha' _ hk,hO _ ha ha' _ hl,hn⟩
  | both ha hb ha' hb' hne hk hl =>
    have A := hO _ ha ha' _ hk
    have B := hO _ hb hb' _ hl
    obtain rfl := H.fixed_color ha ha' A
    obtain rfl := H.fixed_color hb hb' B
    exact C.exterior_pair h J.left J.first ha hb ha'.symm hb'.symm hne
      (J.basic h.feasible).any (.inr A.2) (.inr B.2) J.outer
  | mixed ha hb ha' hb' hk H' ho ht =>
    have hA := C.mem_basicTriangles.mpr ⟨J.contact,_,C.single_nonbase h.feasible J.right J.second,
      _,J.outer,rfl⟩
    have hB := C.mem_basicTriangles.mpr ⟨ht,_,H'.nonbase,_,ho,rfl⟩
    rcases (mem_filter.mp hs).2.2 _ J.first _ hb hb'.symm with hf|hg
    · exact notMem_empty _ (hf ▸ hA)
    exact notMem_empty _ (hg ▸ hB)

end DuoRigid

structure DuoProtected (C : ColorPlan G F) (S : Edges V) (f t : Sym2 V) : Prop where
  rigid : C.DuoRigid S f t
  noFans : ¬ C.AtY S f
  noM : ¬ C.AtM S f
  noDouble : ¬ C.DuoDouble S
  noLarge : ¬ C.DuoLarge S f
  noBC : ¬ C.PriorityBC S f
  noP : ¬ C.PriorityP S f
  marked : S ∈ C.scarceSites → C.FanPriority S f → C.SideMarked S f

include h in
theorem DuoRigid.protectedAt (H : C.DuoRigid S f t) (J : C.PriorityJoin S R f e t) :
    C.DuoProtected S f t := by
  refine ⟨H,H.no_fan h J,H.no_M h J,H.no_double h J,H.no_large,?_,H.no_P h J,H.marked_base h J⟩
  rintro ⟨_,_,he,hn,hh⟩
  exact H.no_two he hn hh

end
end Tuza.ColorPlan
