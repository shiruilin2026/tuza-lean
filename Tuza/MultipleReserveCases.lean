import Tuza.MultipleReserveComparison
import Tuza.DuoLeanBound

/-! # Reduced prices for the two-demand cases -/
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


include h hinj
theorem reserve_of_duo (A : C.ShortDuo (X.entry i) e f g r s)
    (hn : ¬C.IndependentList (X.entry i)) (hx : ¬C.DuoExpensive (X.entry i)) :
    X.ReservePrices i 93 93 80 := by
  intro K P Z N
  have hh := X.reserve_net_sub K P _ _ Z N (X.reserve_selected Z N)
    (X.duo_lean_bound h hinj K P Z (fun _ _ _ _ _ _ => False) A hn hx (fun _ _ _ _ _ => id))
  exact ⟨hh,X.assist_net K P _ _ hh,X.assist_shared K P _ _ (X.shared_partial K P _ _
    (X.duo_released h K P _ _ A hn) le_rfl)⟩

open MultipleLengths
variable (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅)

include he A hg

theorem reserve_positive_cases (hout : i ∈ X.outsiders X.paidSitesAll)
    (hx : 1 ≤ (C.exteriorBases s(v,x)).card) :
    X.ReservePrices i (379/4) (379/4) 67 ∨ X.ReservePrices i 94 94 58 := by
  by_cases hj : (C.exteriorBases s(v,x)).card = 1 ∧ (C.exteriorBases s(u,x)).card = 2
  · exact .inr (X.reserve_of_positive h hinj hout ⟨_,_,_,he,A,hg,hj⟩)
  left
  have hs : C.OnlySingles (tri u v x) s(u,x) := by
    refine (A.short_kind h).resolve_right ?_
    rintro ⟨p,r,H,hp⟩
    rw [←card_exteriorOptions A.single (A.arms h).1,A.spoke_no_outer h hinj H hp,card_empty] at hx
    omega
  apply X.reserve_of_supply
  intro K P Z
  suffices hh : X.MarkClaim K P X.paidSitesAll (X.selectedRule Z) i (379/4) from
    ⟨hh,X.assist_mark K P _ _ hh le_rfl,X.reserve_assisted h hinj K P _ _ he A hg hs⟩
  apply X.claim_mark
  by_cases hy : 3 ≤ (C.exteriorBases s(u,x)).card
  · obtain ⟨R,Q,Y,hq,hY,hR⟩ := X.pooled_high h hinj K P X.paidSitesAll (X.selectedRule Z) he A hg hy
    exact ⟨R,Q,Y,hq.trans (by norm_num),hY,hR⟩
  by_cases hx2 : 2 ≤ (C.exteriorBases s(v,x)).card
  · obtain ⟨R,Q,Y,hq,hY,hR⟩ := X.linked_payment h hinj K P Z he A hg hx2
    exact ⟨R,Q,Y,hq.trans (by norm_num),hY,hR⟩
  have hb : (C.baseTriangles s(u,x)).card = 2 := by
    by_contra hh
    have hc : 3 ≤ (C.baseTriangles s(u,x)).card := by have := A.bases; omega
    have hw := card_le_card (show C.exteriorBases s(v,x) ⊆ C.baseTriangles s(v,x)
        from filter_subset ..)
    rw [A.no_base h hinj hc,card_empty] at hw
    omega
  have hh := (A.counts h hinj).1
  have hm := X.pooled_variable h hinj K P X.paidSitesAll (X.selectedRule Z) he A hg
    (by omega) hb (q := 18) (P' := 379/4)
    (fun hs => by
      simpa using X.pooled_short h hinj K P X.paidSitesAll (X.selectedRule Z) he A (by omega) hs)
    (by rw [show (C.exteriorBases s(v,x)).card = 1 by omega,
        show (C.exteriorBases s(u,x)).card = 1 by omega]; decide +kernel)
  simpa using hm


theorem reserve_zero_six (hout : i ∈ X.outsiders X.paidSitesAll)
    (hx : (C.exteriorBases s(v,x)).card = 0)
    {α β : ℝ} (ha : 7/100 ≤ α) :
    ∃ a b c, (1-α-β)*(a-86) + β*(b-86) + α*(c-86) ≤
      6 + (if i ∈ X.matchedSites then 11/2 else 0) ∧ X.ReservePrices i a b c := by
  rcases X.reserve_zero_reduced h hinj hout he A hg hx with H|H|⟨hm,H|H⟩
  · exact ⟨_,_,_,by split <;> linarith only [ha],H⟩
  · exact ⟨_,_,_,by split <;> linarith only [ha],H⟩
  · exact ⟨_,_,_,by rw [ite_eq_left hm]; linarith only [ha],H⟩
  exact ⟨_,_,_,by rw [ite_eq_left hm]; linarith only [ha],H⟩

end RegularIndex
end
end Tuza.ColorPlan
