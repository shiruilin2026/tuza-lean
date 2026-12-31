import Tuza.MultipleFallback
import Tuza.ClaimPrice

/-! # The explicit remaining price tests at multiple-addition members (§16) -/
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

def MultipleFee (i : Fin (singleCount F)) (u v x : V) (T R W : Edges V) : Prop :=
  let f := s(v,x)
  let g := s(u,x)
  let t := tailPrice C f g + X.pairPrice D L i T R
  (C.exteriorOptions f = ∅ → 86 < t + 72 * rate (1 + (C.exteriorBases g).card)) ∧
    ((C.OnlySingles (tri u v x) g ∧
      86 < t + C.sideCount f g * (27/4) + X.onePrice D L i W) ∨
     (∃ p r, C.Primary g p r ∧ C.OrdinarySpoke p ∧ C.exteriorOptions f = ∅ ∧
       86 < t + 18 + (C.exteriorBases g).card * (5:ℚ)))

def MultipleResidual (i : Fin (singleCount F)) : Prop :=
  ∃ u v x, X.entry i = tri u v x ∧ C.MultipleLengths u v x ∧ C.fullTriangles s(u,v) = ∅ ∧
    ∃ T R W, C.basicTriangles s(v,x) = {T,R} ∧ T ≠ R ∧ C.basicTriangles s(u,x) = {W} ∧
      (2 ≤ (C.exteriorBases s(u,x)).card → X.AllowedHeads i {T,R}) ∧
      (1 ≤ (C.exteriorBases s(v,x)).card → X.Cleared ∅ i W) ∧
      ∃ L : C.KLabels X.shortMembers, X.MultipleFee X.paidSitesAll (X.selectedRule L) i u v x T R W

variable (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅)
include he A h hinj

theorem small_branch (hs : C.OnlySingles (tri u v x) s(u,x)) (hw : C.basicTriangles s(u,x) = {W}) :
    X.PartialBill K P D L i (headSet (C.basicTriangles s(u,x))) (↑(X.onePrice D L i W) : ℝ) := by
  have ht : W ∈ C.basicTriangles s(u,x) := by rw [hw]; simp
  have hv := X.one_charged h hinj K P D L (i := i) ht (by rw [he]; exact (A.arms h).2.1)
    (by rw [he]; exact hs _ ht)
  rw [hw]
  rw [show headSet {W} = (fun b U => b = true ∧ U = W) by
    funext b U; simp [headSet]]
  exact hv

include hg

theorem multiple_bill {Y Z : Event V}
    (hl : C.basicTriangles s(v,x) = {T,R}) (H : C.PaymentPair T R s(v,x) Y Z)
    (hw : C.basicTriangles s(u,x) = {W}) :
    X.MarkPageBill K P D L i 86 ∨ X.MultipleFee D L i u v x T R W := by
  have ht : ∀ U ∈ ({T,R} : Finset (Edges V)), SinglePartner F (X.entry i) U := by
    rw [he,← hl]
    exact A.paid_long h
  have B := X.pair_charged h hinj K P D L H (ht _ (by simp)) (ht _ (by simp))
  rw [←hl] at B
  by_cases hh : X.MarkPageBill K P D L i 86
  · exact .inl hh
  right
  refine ⟨fun hx => lt_of_not_ge (fun hp => hh (X.finish_set K P D L he
    (A.buy_short h hinj hg K hx (by linarith only [hp])) B)),?_⟩
  rcases A.short_kind h with hs|⟨p,r,F,hp⟩
  · refine .inl ⟨hs,lt_of_not_ge fun hq => hh ?_⟩
    have J := X.join_bill K P D L B (X.small_branch h hinj K P D L he A hs hw)
    have heq : (fun b U => headSet (C.basicTriangles s(v,x)) b U ∨
        headSet (C.basicTriangles s(u,x)) b U) = headSet (C.basicDuo s(v,x) s(u,x)) := by
      funext b U
      exact propext (by simp only [headSet,basicDuo,mem_union,and_or_left])
    rw [heq,← Rat.cast_add] at J
    exact X.finish_set K P D L he (A.light_plan h hinj hg K hs (by linarith only [hq])) J
  exact .inr ⟨p,r,F,hp,A.spoke_no_outer h hinj F hp,lt_of_not_ge fun hq =>
    hh (X.finish_set K P D L he (A.probe_plan h hinj hg F hp K (by linarith only [hq])) B)⟩

theorem multiple_pending (hu : i ∈ X.claimPending) : X.MultipleResidual i := by
  obtain ⟨T,R,Y,Z,hl,H⟩ := list_payment h A.single (A.arms h).1 A.two
  obtain ⟨W,hw⟩ := card_eq_one.mp A.short
  refine ⟨u,v,x,he,A,hg,T,R,W,hl,H.distinct,hw,?_,?_,?_⟩
  · rw [←hl]
    exact X.multiple_long h hinj he A
  · exact fun hx => X.multiple_short h hinj he A hx W (by rw [hw]; simp)
  by_contra hn
  apply (mem_filter.mp hu).2
  intro K P L
  exact X.claim_mark K P _ _ ((X.multiple_bill h hinj K P _ _ he A hg hl H hw).resolve_right
    (fun hh => hn ⟨L,hh⟩))

end RegularIndex
end
end Tuza.ColorPlan
