import Tuza.MultipleHighAsk

/-! # Contract for multiple additions with at least three exterior short bases (§16)

When there are exactly three exterior bases, direct activation on the four
short contacts costs 33.75. Regular orders cost at most 4. This makes a
separate classification of the short partner unnecessary. -/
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
theorem high_price (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hy : 3 ≤ (C.exteriorBases s(u,x)).card) :
    ((72 * rate ((C.basicTriangles s(u,x)).card + (C.exteriorBases s(u,x)).card) : ℚ) : ℝ) +
      X.regularPrice P (X.entry i) s(v,x) ≤ 151/4 := by
  obtain ⟨hc,hz⟩ := A.regular_count h hinj X P hy
  by_cases hh : (C.exteriorBases s(u,x)).card = 3
  · rw [A.short,hh,show 72 * rate (1 + 3) = 135/4 by decide +kernel]
    push_cast
    linarith only [X.regular_unit P he hc]
  have hp := X.regular_price_le P (tri u v x) s(v,x)
  rw [hz (by omega),card_empty,Nat.cast_zero,mul_zero] at hp
  have ht := (Rat.cast_le (K := ℝ)).mpr (duo_rate_cap
    ((C.basicTriangles s(u,x)).card + (C.exteriorBases s(u,x)).card))
  rw [he]
  push_cast at ht ⊢
  linarith only [hp,ht]

include h hinj in
theorem wide_high_contract (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅) (hy : 3 ≤ (C.exteriorBases s(u,x)).card)
    (hm : X.LinkedOrders M i s(v,x) s(u,x)) (hF : X.holdsOthers D M i s(v,x)) :
    X.ContractClaim K P D L M i (86 + X.requestedPrice M i s(v,x)) := by
  have hc := hy.trans (A.counts h hinj).2
  have hx : C.exteriorBases s(v,x) = ∅ := by
    exact eq_empty_of_forall_notMem fun T ht =>
      notMem_empty _ ((A.no_base h hinj hc) ▸ (mem_exteriorBases.mp ht).1)
  obtain ⟨hf,hj,_⟩ := A.arms h
  obtain ⟨Z,hz,hY,hZ,hq⟩ := X.wide_purchases h K M he hf hj hm
  refine X.contract_home K P D L M he (TicketSite.nil C (X.entry_single i))
    (fun j => (notMem_empty _ j.property).elim) Z (A.many_home h hinj hg K hc)
    (X.regular_set h hinj K P D L (he.symm ▸ hf : s(v,x) ∈ X.entry i)) hz ?_ ?_
  · intro σ c T e k I hd hu ha
    have hh := (I.at_outer h.feasible hu).1
    rcases MultipleLengths.where_paid hg I with rfl|rfl
    · exact (hZ σ c T (mem_union.mpr (hh.imp I.basic I.option)) hu ha).elim
    have ht := I.basic (hh.resolve_right fun H => notMem_empty _ (hx ▸ I.option H))
    exact .inr ((hF T ht (fun hn => hY σ c T hn hu ha)).imp_left fun hr => ⟨rfl,ht,hr⟩)
  rw [TicketSite.nil_fee]
  have hp := X.high_price h hinj P he A hy
  have ht := X.request_price M i A.two.le
  have hq' := (Rat.cast_le (K := ℝ)).mpr hq
  push_cast at hp ht hq' ⊢
  linarith only [hp,ht,hq']

include h hinj in
theorem high_contract (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅) (hy : 3 ≤ (C.exteriorBases s(u,x)).card)
    (hm : X.HighOrders M i s(v,x)) (hF : X.holdsOthers D M i s(v,x)) :
    X.ContractClaim K P D L M i (86 + X.requestedPrice M i s(v,x)) := by
  refine X.wide_high_contract h hinj K P D L M he A hg hy ?_ hF
  intro w s b c T hT
  exact (hm w s b c T hT).imp_right (fun ht => mem_union_left _ ht)

end RegularIndex
end
end Tuza.ColorPlan
