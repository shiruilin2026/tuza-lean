import Tuza.MultipleNoOrder

/-! # Paying a linked site from the two actual binary transfer indicators (§16) -/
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
theorem linked_contract (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅) (hx : 2 ≤ (C.exteriorBases s(v,x)).card)
    (hm : X.LinkedOrders M i s(v,x) s(u,x))
    (hF : X.holdsOthers D M i s(v,x)) (hG : X.holdsOthers D M i s(u,x)) :
    X.ContractClaim K P D L M i (86 + X.orderedPrice M i s(v,x) + X.orderedPrice M i s(u,x)) := by
  obtain ⟨hxy,hy⟩ := A.counts h hinj
  have hb : (C.baseTriangles s(u,x)).card = 2 := by
    by_contra hh
    have hn : 3 ≤ (C.baseTriangles s(u,x)).card := by omega
    have hc := card_le_card (show C.exteriorBases s(v,x) ⊆ C.baseTriangles s(v,x)
        from filter_subset ..)
    rw [A.no_base h hinj hn,card_empty] at hc
    omega
  have hs : C.OnlySingles (tri u v x) s(u,x) := by
    refine (A.short_kind h).resolve_right ?_
    rintro ⟨p,r,H,hp⟩
    rw [←card_exteriorOptions A.single (A.arms h).1,A.spoke_no_outer h hinj H hp,card_empty] at hx
    omega
  have hd := A.double h hinj hx
  obtain ⟨hl,hr,_⟩ := A.arms h
  have hp := A.two_home h hg K hb
  unfold orderedPrice
  by_cases hf : (X.askedBasics M i s(v,x)).Nonempty
  · rw [ite_eq_left hf]
    by_cases hj : (X.askedBasics M i s(u,x)).Nonempty
    · rw [ite_eq_left hj]
      exact X.linked_received h hinj K P D L M he A hg hb hx hm
    rw [ite_eq_right hj,add_zero]
    exact X.linked_one h hinj K P D L M he hl hr
      (fun _ _ _ I => (MultipleLengths.where_paid hg I).symm) hp hs
      (hd.flip.enabled h hinj X P) (by rw [A.two]; omega) (by omega) hm hj hG
  rw [ite_eq_right hf,add_zero]
  by_cases hj : (X.askedBasics M i s(u,x)).Nonempty
  · rw [ite_eq_left hj]
    exact X.linked_one h hinj K P D L M he hr hl
      (fun _ _ _ I => MultipleLengths.where_paid hg I) hp (A.paid_long h)
      (hd.enabled h hinj X P) (by rw [A.short]; omega) (by omega)
      (X.linked_order_swap M hm) hf hF
  rw [ite_eq_right hj,add_zero]
  exact X.linked_none h hinj K P D L M he A hg hb hx hs hm hf hj hF hG

end RegularIndex
end
end Tuza.ColorPlan
