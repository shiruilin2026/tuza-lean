import Tuza.DuoTwoSame

/-! # Full local allowance whenever the common-red third list grows -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


namespace RegularIndex
open Tuza.Requests
open Credits (bit)
open scoped Classical
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans)
  (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

include h hi

theorem duo_common_complete (A : C.ShortDuo (X.entry i) e f g r r)
    (hg : (C.fullTriangles g).Nonempty) (hn : ¬ C.IndependentList (X.entry i)) :
    X.MarkClaim K P D L i 86 := by
  by_cases hE : ∃ k, C.ExteriorOption g k
  case neg =>
    exact X.duo_finish_at K P D L (A.duo_marks_stop h hi K hg (fun t ht => hE ⟨_,ht⟩) hn)
      (X.empty_bill K P D L i) (by norm_num)
  obtain ⟨k,H⟩ := hE
  by_cases hc : 2 ≤ (C.exteriorOptions g).card ∨ 2 ≤ (C.exteriorOptions e).card ∨
      2 ≤ (C.exteriorOptions f).card
  · exact X.duo_equal_growth h hi K P D L A hg hn (X.duo_guard_both h hi A H hc)
  have hp := card_pos.mpr (show (C.exteriorOptions g).Nonempty from ⟨_,mem_exteriorOptions.mpr H⟩)
  have hh : (C.exteriorOptions g).card = 1 := by omega
  by_cases he : (C.exteriorOptions e).card = 1
  · exact X.duo_two_common h hi K P D L A H he hh
  by_cases hf : (C.exteriorOptions f).card = 1
  · exact X.duo_two_common h hi K P D L A.swap H hf hh
  by_cases hb : ∃ a, C.BaseKey e a
  · obtain ⟨a,B⟩ := hb
    exact X.duo_one_common h hi K P D L A H (by omega) hh.le (A.fixed_second h hi H B)
  exact X.duo_one_common h hi K P D L A.swap H (by omega) hh.le (A.unchanged h H hb)

theorem duo_common_pending (A : C.ShortDuo (X.entry i) e f g r r) (hu : i ∈ X.claimPending) :
    C.fullTriangles g = ∅ := by
  by_contra hh
  obtain ⟨hp,hq⟩ := mem_filter.mp hu
  exact hq (fun K P L => X.duo_common_complete h hi K P _ _ A (nonempty_iff_ne_empty.mpr hh)
    (X.pending_facts (X.page_pending_sub hp)).2.2.1)

end RegularIndex
end
end Tuza.ColorPlan
