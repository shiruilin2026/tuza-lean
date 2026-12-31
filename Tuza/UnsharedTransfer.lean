import Tuza.UnsharedCarrier

/-! # Exact decomposition of possible transfers from prepaid groups to a U site -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

open Credits (halfPow bit)
variable {a b m d p l q : Sym2 V} {j' : PageGroup (Sym2 V)}
    {R : Finset (Edges V)} (Q : X.Orders)

variable {Z' : C.KLabels X.shortMembers} {w : JointDraw V}

def RareTransfer (S : Edges V) (l k r t : Sym2 V) :=
  ¬ C.PriorityP S l ∧ (∀ e s, ¬ C.PriorityL S l e s) ∧ C.NoBasicOff S l ∧
  (k = r ∨ k = t ∨ (¬C.PriorityBC S l ∧ (C.MarkedSide S l ∨ C.KeySplit S l k)))

def BookTransfer (i : Fin (singleCount F)) (S : Edges V) (f l k r d t : Sym2 V) :=
  {f,l,k} ∈ C.slotContacts (X.entry i) f r d t ∨
    (t ≠ k ∧ ∃ e m q j', C.KMember S l e m q t j' ∧ C.OriginalShort S l e)

def UTransfer (Z' : C.KLabels X.shortMembers) (w : JointDraw V)
    (i : Fin (singleCount F)) (f r d t : Sym2 V) (T : Edges V) :=
  ∃ S ∈ X.mainGroup, ∃ l k, C.PriorityJoin (X.entry i) S f l k ∧ T = {l,f,k} ∧
    ((X.priorityRule X.shortMembers w.1 S l f k ∧ RareTransfer (C := C) S l k r t) ∨
      (bookRule Z' w.2 S l f k ∧ X.BookTransfer i S f l k r d t))

include h hi

theorem transfer_iff (A : C.Giant (X.entry i) f g m a r j')
    (J : C.SideBase (X.entry i) f p b d t) (ho : t ∉ extended G F)
    (ht : T ∈ C.basicTriangles f) :
    X.Delegates X.paidSitesAll (X.selectedRule Z' w) i T ↔ X.UTransfer Z' w i f r d t T := by
  constructor
  · rintro ⟨S,_,l,y,k,W,rfl,hS,hL⟩
    have hy : f = y := by
      obtain ⟨_,_,_,_,_,heq⟩ := C.mem_basicTriangles.mp ht
      exact X.join_right h W A.first (by rw [heq];simp)
    subst y
    have Y := W.flip
    refine ⟨S,hS,l,k,Y,rfl,?_⟩
    rcases hL with hY|hp|hb
    · exact False.elim (Y.giant_no_Y h hi A hY)
    · have hx := Y.scarce_blank h hp.1
      refine .inl ⟨hp,Y.giant_no_P h hi A J ho,fun _ _ => Y.giant_no_L h hi A J ho,hx,?_⟩
      by_cases hr : k = r
      · exact .inl hr
      by_cases hk : k = t
      · exact .inr (.inl hk)
      exact .inr (.inr ⟨Y.giant_no_BC h hi A J hr hk,Y.giant_fan h hi A J ho hr hk hp.2.1 hx⟩)
    refine .inr ⟨hb,?_⟩
    obtain ⟨e,n,q,s,u,B,hn⟩ := hb.2.1
    rcases Y.giant_book h hi A J ho B hn with hs|⟨hOr,rfl,hh⟩
    · exact .inl hs
    exact .inr ⟨hh,_,_,_,_,B,hOr⟩
  rintro ⟨S,hS,l,k,W,rfl,hL⟩
  refine ⟨_,mem_union_left _ hS,_,_,_,W.flip,rfl,hS,.inr ?_⟩
  exact hL.imp And.left And.left

end
end Tuza.ColorPlan.RegularIndex
