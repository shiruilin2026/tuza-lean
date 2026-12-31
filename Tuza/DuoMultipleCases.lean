import Tuza.DuoMultiplePositive
import Tuza.MixedPositive

/-! # Refinement for positive counts on the long demand -/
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

variable (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅)
include he A h hinj hg


theorem positive_cases (hx : 1 ≤ (C.exteriorBases s(v,x)).card) :
    X.ThreePrices i (379/4) (379/4) 78 ∨
    ∀ K P (Z : C.KLabels X.shortMembers),
      X.MarkClaim K P X.paidSitesAll (X.selectedRule Z) i (397/4) ∧
      X.NetClaim K P X.paidSitesAll (X.selectedRule Z) (fun _ _ _ _ _ _ => False) i (197/2) ∧
      X.SharedClaim K P X.paidSitesAll (X.selectedRule Z) (releasedEdges C) i (125/2) := by
  by_cases hj : (C.exteriorBases s(v,x)).card = 1 ∧ (C.exteriorBases s(u,x)).card = 2
  · exact .inr fun K P Z => X.multiple_one_two h hinj K P Z he A hg hj.1 hj.2 _
      (fun _ _ _ _ _ => id)
  left
  apply X.shared_three
  case J => exact fun K P _ => X.multiple_bases h K P _ _ he A hg
  intro K P Z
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

end RegularIndex
end
end Tuza.ColorPlan
