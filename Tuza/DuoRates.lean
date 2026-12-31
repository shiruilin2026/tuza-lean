import Tuza.DuoDraws

/-! # Which heads prices require a separate agreement (§21) -/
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
variable (X : C.RegularIndex) (L : C.KLabels X.shortMembers)

def DuoFee (i : Fin (singleCount F)) (T : Edges V) (o : Offer) : Prop :=
  (9 ≤ o.price ∧ ∃ j, X.BasicOpposite i T j ∧ ¬ C.Dispensable (X.entry i) T) ∨
  (∃ j ∈ X.outsideSites, j ≠ i ∧ ∃ f e r,
    C.PriorityJoin (X.entry j) (X.entry i) f e r ∧ T = {f,e,r} ∧
    ((9 ≤ o.price ∧ X.entry j ∈ X.paidSitesAll ∧
      (C.AtY (X.entry j) f ∨ (X.entry j ∈ C.scarceSites ∧ C.FanPriority (X.entry j) f))) ∨
    ((o = .large ∧ C.DuoLarge (X.entry i) e ∨ o = .doubled ∧ C.DuoDouble (X.entry i)) ∧
      ¬C.Dispensable (X.entry j) T ∧ C.DuoRigid (X.entry j) f r ∧
      ¬C.AtY (X.entry j) f ∧ ¬shortLaw C (X.entry j) f e r ∧
      (X.entry j ∉ X.paidSitesAll ∨ (X.entry j ∈ C.scarceSites ∧ C.FanPriority (X.entry j) f)))))

include h hi

theorem duo_rate_high (A : C.DuoDuty (X.entry i) T o)
    (hh : o.price < X.headRate X.paidSitesAll (X.selectedRule L) i T) :
    X.DuoFee i T o := by
  have hr : ¬X.ToRegular i T := by
    intro ht
    rw [X.head_regular _ _ ht] at hh
    exact (not_lt_of_ge (show 4 ≤ o.price by cases o <;> decide +kernel)) hh
  obtain ⟨U,hU,hne,hm⟩ := A.partner
  obtain ⟨j,rfl⟩ := (X.mem _).mp hU
  obtain ⟨e,f,r,J,rfl,hcase⟩ := A.contact h hi (X.entry_single i) hU hne hm
  rw [insert_comm] at hr hh hm hcase ⊢
  have hj : j ∈ X.outsideSites := mem_sdiff.mpr ⟨mem_univ _,fun hreg =>
    hr ⟨⟨j,hreg⟩,f,e,r,J.flip.common h.feasible,rfl⟩⟩
  have hji : j ≠ i := fun he => hne (congrArg X.entry he)
  have hnear : X.Near X.paidSitesAll i {f,e,r} ↔ X.entry j ∈ X.paidSitesAll := by
    refine ⟨?_,fun hu => ⟨j,hji,hu,hm⟩⟩
    rintro ⟨l,hli,hl,hh⟩
    obtain ⟨b,k,I⟩ := at_single h.feasible J.flip.contact (J.flip.common h.feasible |>.contact h.feasible)
      (X.entry_single i) (not_disjoint_iff.mpr ⟨_,by simp,J.first⟩)
    exact X.other_unique h I hh hli hm hji ▸ hl
  refine .inr ⟨_,hj,hji,_,_,_,J.flip,rfl,?_⟩
  rcases hcase with hp|⟨hp,hD,H⟩
  · have hx := hp.trans_lt hh
    have hn : X.Near X.paidSitesAll i {f,e,r} :=
      by_contra fun hn => (not_le.mpr hx) (X.head_far _ _ hn)
    refine .inl ⟨hp,hnear.mp hn,or_iff_not_imp_left.mpr fun hY => ?_⟩
    exact by_contra fun hP =>
      (not_le.mpr hx) (X.head_half _ _ (X.same_half h L J.flip hY hP))
  have hY := H.no_fan h J.flip
  have hK := no_short_rule h H J.flip
  refine .inr ⟨hp,hD,H,hY,hK,or_iff_not_imp_left.mpr fun hn => ?_⟩
  have hx := hnear.mpr (by_contra fun hno => hn hno)
  by_contra hP
  have ha (w : JointDraw V) : ¬X.Delegates X.paidSitesAll (X.selectedRule L w) i {f,e,r} := by
    intro hd
    rcases (X.same_delegation h L J.flip hd).2 with hy|hb|hk
    · exact hY hy
    · exact hP ⟨hb.1,hb.2.1⟩
    exact hK hk.2.1
  rw [X.head_near _ _ hr hx] at hh
  norm_num [ha,bit] at hh
  exact (not_lt_of_ge (show 0 ≤ o.price by cases o <;> decide +kernel)) hh

theorem duo_fee_bill (K : C.BlockKit) (P : X.Plans) (A : C.DuoDuty (X.entry i) T o)
    (hn : ¬X.DuoFee i T o) :
    X.HeadBill K P X.paidSitesAll (X.selectedRule L) i T o.price := by
  obtain ⟨e,he,ht,_⟩ := A.basic
  have hc : X.Cleared ∅ i T := by_contra fun hh => hn (.inl (X.duo_facing h hi A hh))
  have hh : X.headRate X.paidSitesAll (X.selectedRule L) i T ≤ o.price :=
    le_of_not_gt fun hh => hn (X.duo_rate_high h hi L A hh)
  exact X.head_estimate h hi K P _ _ ht he A.partner hc (by exact_mod_cast hh)

end RegularIndex
end
end Tuza.ColorPlan
