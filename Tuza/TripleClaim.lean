import Tuza.TripleRight
import Tuza.OuterConsent

/-! # A site with five contacts uses one mixed ticket and two ordinary permissions -/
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

include h hi

theorem fifth_route (A : C.TripleOne (X.entry i) e f g r t)
    (J : C.BaseKey f t) (hb : (C.baseTriangles e).Nonempty) :
    ∃ (R : C.TicketSite (X.entry i)) (Q : X.Orders) (B : SplitPurchase V),
      (∀ j, (R.request j).role = .late ∧ (R.request j).paired = false) ∧
      X.totalOrders P Q + (Tuza.Requests.bill B : ℝ) + R.fee ≤ 171/2 ∧
      ∀ (K : C.BlockKit) b σ c s W l k, C.Incidence (X.entry i) W l k →
        ¬ C.Dispensable (X.entry i) W → ¬ K.secured b σ c W → Disjoint W (B b s c) →
        R.Due W b c ∨ (W ∈ C.basicTriangles f ∧ SinglePartner F (X.entry i) W ∧ X.outerConsent D i Q W b s) := by
  obtain ⟨p,q,H,B,hT,_⟩ := A.primary_singles h J hb
  obtain ⟨N,M,hN,hp,hd,hm,hM⟩ := A.fifth_pay h hi (ContactIndex V) J hb H B
  have he : N.demand ∈ X.entry i := by rw [hd]; exact A.left
  have F := H.payment h B A.single A.left A.right A.fg
  obtain ⟨Q,hQ,hT',hU'⟩ := X.route_pair h hi P i {f,p,r} {g,q,r} true true
  let R := TicketSite.lone A.single N he
  let G := X.outerConsent D i Q
  let Y := cancelPair (G {f,p,r}) (G {g,q,r}) (act f p) (act g q) r
  refine ⟨R,Q,fun b s c => M b s c ∪ Y b s c,fun _ => ⟨hN,hp⟩,?_,?_⟩
  · have hY : 58 + Tuza.Requests.bill Y + X.designationFee i {f,p,r} true +
        X.designationFee i {g,q,r} true ≤ 86 := by
      unfold Y G
      rw [X.outer_full D Q H.open_triad (fun b => hT' b (.inl rfl)),
        X.outer_full D Q B.open_triad (fun b => hU' b (.inl rfl)),
        ← X.outer_fee D,← X.outer_fee D]
      exact F.rates.ordinary _ _ _ _ F.distinct _
    have hz : R.fee = 14 := by rw [TicketSite.lone_fee,hN]; rfl
    have hc := (Rat.cast_le (K := ℝ)).mpr (bill_union M Y)
    have hh := (Rat.cast_le (K := ℝ)).mpr hm
    have ht := (Rat.cast_le (K := ℝ)).mpr hY
    rw [hz]
    push_cast at hc hh ht hQ ⊢
    linarith only [hc,hh,ht,hQ]
  intro K b σ c s W l k I hd' hn hs
  obtain ⟨hs,hY⟩ := disjoint_union_right.mp hs
  have hc := F.protects (G {f,p,r}) (G {g,q,r}) K b σ c s
  rcases hM K b σ c s W l k I hn hs with ⟨rfl,hr⟩|rfl|rfl
  · exact .inl (TicketSite.lone_due A.single N he hr)
  · exact .inr ⟨H.basic,hT,hc.1 hn hY⟩
  exact False.elim (hd' (A.right_disp h J hb B.basic I.2.1))

theorem fifth_conditional (A : C.TripleOne (X.entry i) e f g r t)
    (J : C.BaseKey f t) (hb : (C.baseTriangles e).Nonempty) (hr :
      ∀ T ∈ C.basicTriangles f, ∀ j, X.BasicOpposite i T j → X.entry j ∈ C.scarceSites) :
    X.MarkClaim K P D L i (171/2) := by
  obtain ⟨R,Q,B,hR,hq,hB⟩ := X.fifth_route h hi P D A J hb
  refine ⟨R,fun _ => Q,fun _ s b _ c => B b s c,?_,?_,?_⟩
  · rw [Fintype.expect_const,mark_splits]
    exact hq
  · intro w b σ c s T e k I hd hn hh
    rcases hB K b σ c s T e k I hd hn hh with hT|⟨ht,hp,hg⟩
    · exact .inr (.inl hT)
    rcases X.outer_obligation h D L (Q := Q) (w := w) (s := s) I hp (Or.inl hg) with ⟨rfl,j,J⟩|H
    · exact .inl ⟨rfl,⟨_,hr _ ht _ J⟩,J.2.2.2⟩
    exact .inr (.inr H)
  exact fun j => ⟨by simp [(hR j).1],(hR j).2⟩

theorem fifth_claim (A : C.TripleOne (X.entry i) e f g r t)
    (J : C.BaseKey f t) (hb : (C.baseTriangles e).Nonempty) (hr : X.ScarceOpposite i) :
    X.MarkClaim K P D L i 86 := by
  obtain ⟨R,Q,B,hR,hq,hB⟩ := X.fifth_route h hi P D A J hb
  refine ⟨R,fun _ => Q,fun _ s b _ c => B b s c,?_,?_,?_⟩
  · rw [Fintype.expect_const,mark_splits]
    exact hq.trans (by norm_num)
  · intro w b σ c s T e k I hd hn hh
    rcases hB K b σ c s T e k I hd hn hh with hT|⟨_,hp,hg⟩
    · exact .inr (.inl hT)
    rcases X.outer_obligation h D L (Q := Q) (w := w) (s := s) I hp (Or.inl hg) with ⟨rfl,j,J⟩|H
    · exact .inl ⟨rfl,⟨_,hr I hd J⟩,J.2.2.2⟩
    exact .inr (.inr H)
  exact fun j => ⟨by simp [(hR j).1],(hR j).2⟩

end
end Tuza.ColorPlan.RegularIndex
