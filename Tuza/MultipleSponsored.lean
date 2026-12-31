import Tuza.MultiplePrepaid

/-! # A single sponsored contact removes the residual charge (§16) -/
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


open MultipleLengths
variable (M : Contract C)

theorem paid_pair_nine (ht : X.EndPaid D M i T) (hr : X.EndPaid D M i R)
    (hh : X.SponsoredHead D M T ∨ X.SponsoredHead D M R) : X.pairDue D L M i T R ≤ 9 := by
  rw [pairDue,ite_eq_left hh]
  rcases hh with hh|hh
  · rw [show X.oneDue D L M i T = 0 from ite_eq_left hh,zero_add]
    exact X.protected_single D L M hr
  rw [show X.oneDue D L M i R = 0 from ite_eq_left hh,add_zero]
  exact X.protected_single D L M ht

variable (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅)
    (hm : ∀ w s b c T, ¬M i w s b c T) (hs : X.ProtectedEnds D M i)

include h he A hs in
theorem long_end (ht : T ∈ C.basicTriangles s(v,x)) : X.EndPaid D M i T :=
  hs _ (by rw [he]; exact (A.arms h).1) T ht (by rw [he]; exact A.partners h ht)

include h hinj he A hg hm hs

theorem high_paid (hy : 3 ≤ (C.exteriorBases s(u,x)).card)
    (hpaid : ∃ T ∈ C.basicTriangles s(v,x), X.SponsoredHead D M T) :
    X.NetClaim K P D L M i 86 := by
  obtain ⟨T,R,Y,Z,hl,H⟩ := list_payment h A.single (A.arms h).1 A.two
  have ht : T ∈ C.basicTriangles s(v,x) := by rw [hl]; simp
  have hr : R ∈ C.basicTriangles s(v,x) := by rw [hl]; simp
  have h1 := X.paid_pair_nine D L M (X.long_end h D M he A hs ht)
    (X.long_end h D M he A hs hr) (by
      obtain ⟨W,hW,hw⟩ := hpaid
      rw [hl,mem_insert,mem_singleton] at hW
      rcases hW with rfl|rfl <;> tauto)
  have hc := hy.trans (A.counts h hinj).2
  have hx : C.exteriorOptions s(v,x) = ∅ := by
    rw [←card_eq_zero,card_exteriorOptions A.single (A.arms h).1]
    have hn := card_le_card (show C.exteriorBases s(v,x) ⊆ C.baseTriangles s(v,x)
        from filter_subset ..)
    rw [A.no_base h hinj hc,card_empty] at hn
    omega
  have h2 : tailPrice C s(v,x) s(u,x) ≤ 319/8 :=
    (min_le_left _ _).trans (by rw [ite_eq_right (by omega)])
  have H₁ := X.pair_due h hinj K P D L M (he.symm ▸ (A.arms h).1 : s(v,x) ∈ X.entry i)
    ht hr (by rw [he]; exact A.paid_long h) H
  have H₂ := A.buy_short h hinj hg K hx (P := X.pairDue D L M i T R)
    (by linarith only [h1,h2,duo_rate_cap (1 + (C.exteriorBases s(u,x)).card)])
  rw [←he,hl] at H₂
  obtain ⟨R',Z',hr,_,hq,hZ⟩ := H₂
  refine X.contract_net K P D L M (X.contract_charge K P D L M R' hr Z' H₁ ?_ ?_ ?_)
  · exact fun w s b c T hT => (hm w s b c T hT).elim
  · intro b σ c T e k I hd hu ha
    rcases hZ b σ c T e k I hd hu ha with hh|⟨hb,ht⟩
    · exact .inl hh
    by_cases hs : X.SponsoredHead D M T
    · exact .inr (.inr ⟨hb,hs⟩)
    exact .inr (.inl ⟨hb,ht,hs⟩)
  have hq' := (Rat.cast_le (K := ℝ)).mpr hq
  push_cast at hq'
  exact hq'

end RegularIndex
end
end Tuza.ColorPlan
