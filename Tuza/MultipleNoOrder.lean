import Tuza.MultipleOneOrder

/-! # Unrequested linked arms use light tickets and regular protection (§16) -/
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
    {o u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open FullCut
variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
  {U : Bool → Edges V → Prop} {P Q : ℚ} {N M : ℕ}


namespace RegularIndex
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) {i : Fin (singleCount F)} {E : Finset (Edges V)}


variable (M : Contract C)

include h hinj in
theorem linked_none (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅) (hb : (C.baseTriangles s(u,x)).card = 2)
    (hx : 2 ≤ (C.exteriorBases s(v,x)).card)
    (hs : C.OnlySingles (tri u v x) s(u,x))
    (hm : X.LinkedOrders M i s(v,x) s(u,x))
    (hf : ¬(X.askedBasics M i s(v,x)).Nonempty)
    (hj : ¬(X.askedBasics M i s(u,x)).Nonempty)
    (hF : X.holdsOthers D M i s(v,x)) (hG : X.holdsOthers D M i s(u,x)) :
    X.ContractClaim K P D L M i 86 := by
  have hd := A.double h hinj hx
  have ht := A.light_set h hs
  rw [←he] at ht
  obtain ⟨R,_,hr,hq,hu⟩ := TicketSite.light_receipt h.feasible (X.entry_single i) ht.1
  have Hz := X.regular_set h hinj K P D L (he.symm ▸ (A.arms h).1 : s(v,x) ∈ X.entry i)
  have Hw := X.regular_set h hinj K P D L (he.symm ▸ (A.arms h).2.1 : s(u,x) ∈ X.entry i)
  refine X.contract_home K P D L M he R hr (fun _ => ∅) (A.two_home h hg K hb)
    (X.join_bill K P D L Hz Hw) ?_ ?_ ?_
  · intro w s b c T hT σ hn
    obtain ⟨rfl,ht⟩ := X.linked_order_left M hm hj w s b c T hT
    exact (hf ⟨_,mem_filter.mpr ⟨ht,w,s,c,hT⟩⟩).elim
  · intro σ c T e k I hn hs ha
    have hh := (I.at_outer h.feasible hs).1
    rcases MultipleLengths.where_paid hg I with rfl|rfl
    · rcases hh with hh|hh
      · exact .inr ((hG T (I.basic hh) (fun ht => hj ⟨T,ht⟩)).imp_left
          fun h => .inr ⟨rfl,I.basic hh,h⟩)
      exact .inl (hu K σ c _ (mem_union_right _ (I.option hh)) hs)
    rcases hh with hh|hh
    · exact .inr ((hF T (I.basic hh) (fun ht => hf ⟨T,ht⟩)).imp_left
        fun h => .inl ⟨rfl,I.basic hh,h⟩)
    exact .inl (hu K σ c _ (mem_union_left _ (I.option hh)) hs)
  obtain ⟨hxy,hy⟩ := A.counts h hinj
  have hc : C.sideCount s(v,x) s(u,x) ≤ 4 := by
    rw [sideCount,card_exteriorOptions A.single (A.arms h).1,
      card_exteriorOptions A.single (A.arms h).2.1]
    exact_mod_cast (show (C.exteriorBases s(v,x)).card + (C.exteriorBases s(u,x)).card ≤ 4 by omega)
  have hfee : R.fee ≤ 27 := by rw [hq]; linarith only [ht.2,hc]
  have hf' := (Rat.cast_le (K := ℝ)).mpr hfee
  simp only [card_empty,Nat.cast_zero,Fintype.expect_const]
  push_cast at hf' ⊢
  linarith only [hf',X.regular_unit P he (hd.enabled h hinj X P),
    X.regular_unit P he (hd.flip.enabled h hinj X P)]

end RegularIndex
end
end Tuza.ColorPlan
