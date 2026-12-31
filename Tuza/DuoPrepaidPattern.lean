import Tuza.DuoPatternStable

/-! # Protected endpoints suffice for the two-contact designation -/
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

variable (M : Contract C) {p' q' : ℝ} {U W' : Bool → Edges V → Prop}

include h hi

theorem duo_prepaid_pattern (A : C.ShortDuo (X.entry i) e f g r s)
    (hn : ¬C.IndependentList (X.entry i))
    (H : C.PatternP (X.entry i) T R) (ht : OpenTriad G F T) (hr : OpenTriad G F R)
    (hm : ∀ w s b c T, ¬M i w s b c T) (hs : X.ProtectedEnds D M i) :
    X.NetClaim K P D L M i 86 := by
  obtain ⟨a,_,_,_,hu⟩ := H.rules
  by_cases hg : C.fullTriangles g = ∅
  · by_cases hf : f = a
    · obtain ⟨he,hE⟩ := X.duo_pattern_stable h H ht hr hu A.left (hf ▸ A.ef)
      obtain ⟨_,B,Q⟩ := X.duo_pattern_one h K A.swap hg he hE
      exact X.duo_net_one h hi K P D L M B Q hm hs (by norm_num)
    obtain ⟨he,hE⟩ := X.duo_pattern_stable h H ht hr hu A.right hf
    obtain ⟨_,B,Q⟩ := X.duo_pattern_one h K A hg he hE
    exact X.duo_net_one h hi K P D L M B Q hm hs (by norm_num)
  have hj := nonempty_iff_ne_empty.mpr hg
  by_cases heq : r = s
  · subst s
    exact X.contract_net K P D L M (X.contract_free K P D L M
      (X.duo_common_complete h hi K P D L A hj hn) hm)
  have hga : g = a := by
    by_contra hh
    obtain ⟨W,hW⟩ := hj
    have hp := (X.duo_pattern_stable h H ht hr hu A.third hh).1 hW
    exact notMem_empty _ (A.gap ▸ hp)
  subst a
  obtain ⟨he,hE⟩ := X.duo_pattern_stable h H ht hr hu A.left A.eg
  obtain ⟨hf,hF⟩ := X.duo_pattern_stable h H ht hr hu A.right A.fg
  obtain ⟨p,B⟩ := A.first.basic.primary
  obtain ⟨q,J⟩ := A.second.basic.primary
  have h₃ := (A.third_lists h heq).2.2
  have hy := (K.by_length h.feasible A.single A.left ((card_le_card he).trans A.count_first.le)).union
    ((K.by_length h.feasible A.single A.right ((card_le_card hf).trans A.swap.count_first.le)).union
      (K.by_length h.feasible A.single A.third h₃))
  have hY : K.TailCost (X.entry i) (X.entry i) (77/2) := by
    refine hy.all ?_ (by decide +kernel)
    intro W t k I
    have hv := I.2.2.1
    rwa [A.different_face h,mem_insert,mem_insert,mem_singleton] at hv
  have hh : K.DuoPlan (X.entry i) (bothRequests {e,p,r} {f,q,s}) 34 := by
    refine BlockKit.DuoPlan.lights (z:=0) h.feasible A.single hY.home_at (A.gap_lights h h₃)
      (fun _ => ∅) (.const _) (by simp) ?_ (by norm_num)
    intro σ c W t k I _ hn _
    have hv := I.2.2.1
    rw [A.different_face h,mem_insert,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact .inr (.inl ⟨rfl,B.singleton A.count_first (he I.full)⟩)
    · exact .inr (.inr ⟨rfl,J.singleton A.swap.count_first (hf I.full)⟩)
    exact .inl (A.duo_gap h.feasible I hn)
  exact X.duo_net_two h hi K P D L M (o:=.standard)
    ⟨⟨e,A.left,B.basic,.inl (by decide +kernel)⟩,hE _ B.basic⟩
    ⟨⟨f,A.right,J.basic,.inl (by decide +kernel)⟩,hF _ J.basic⟩ hh hm hs (by norm_num)

end RegularIndex
end
end Tuza.ColorPlan
