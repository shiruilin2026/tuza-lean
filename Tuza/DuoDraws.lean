import Tuza.DuoContacts

/-! # The actual draws opposing a two-list request (§21) -/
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


include h in
theorem DuoRigid.no_fan (H : C.DuoRigid S e r) (J : C.PriorityJoin S R e f r) :
    ¬ C.AtY S e := by
  rintro ⟨o,x,y,u,P,Q,rfl,rfl,_,A,_⟩
  have hn := A.distinct h.feasible
  simp at hn
  have ne : s(o,x) ≠ s(x,y) := by rw [ne_eq, Sym2.eq_iff]; grind only
  exact A.red_ne J.contact (H _ _ _ ⟨by simp [tri],ne,A.contact,
    ⟨P,A.first,A.left⟩,.inl A.outer⟩ A.outer (.inl A.spoke))


namespace RegularIndex
open Tuza.Requests
open Credits (bit)
variable (X : C.RegularIndex) (L : C.KLabels X.shortMembers)

include h

theorem no_short_rule (H : C.DuoRigid S e r) (J : C.PriorityJoin S R e f r) :
    ¬ shortLaw C S e f r := by
  rintro ⟨_,_,_,_,_,A,hn⟩
  have hh := H _ _ _ ⟨A.second,A.diff.symm,A.triangle,⟨_,A.book,A.spoke⟩,.inl A.outer⟩
    A.outer (.inl A.toShortSpoke.ordinary)
  exact hn (mem_union_left _ (mem_obligations.mpr (.inr
    ⟨C.mem_basicTriangles.mpr ⟨J.contact,_,C.single_nonbase h.feasible J.right J.second,
      _,J.outer,rfl⟩,by simp [hh]⟩)))

theorem same_delegation {w : JointDraw V}
    (J : C.PriorityJoin S (X.entry i) f e r)
    (H : X.Delegates X.paidSitesAll (X.selectedRule L w) i {f,e,r}) :
    S ∈ X.mainGroup ∧ X.allRule L w S f e r := by
  obtain ⟨U,_,f',g,r',J',ht,hL⟩ := H
  obtain rfl := X.join_right h J' J.second (by rw [← ht]; simp)
  obtain ⟨rfl,rfl⟩ := X.join_owner h J J' ht
  have hr := J.outer
  have hm : r ∈ ({f,e,r'} : Edges V) := by rw [← ht]; simp
  rw [mem_insert,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl
  · exact False.elim (hr (mem_union_left _ (IsFeasible.single_sub J.left J.first)))
  · exact False.elim (hr (mem_union_left _ (IsFeasible.single_sub J.right J.second)))
  exact hL

theorem same_half (J : C.PriorityJoin S (X.entry i) f e r)
    (hn : ¬ C.AtY S f) (hp : ¬(S ∈ C.scarceSites ∧ C.FanPriority S f)) :
    X.OpenHalf X.paidSitesAll (X.selectedRule L) i {f,e,r} := by
  have HH (w : JointDraw V) (H : X.Delegates X.paidSitesAll (X.selectedRule L w) i {f,e,r}) :
      bookRule L w.2 S f e r := by
    rcases (X.same_delegation h L J H).2 with hy|hb|hk
    · exact False.elim (hn hy)
    · exact False.elim (hp ⟨hb.1,hb.2.1⟩)
    exact hk
  by_cases hS : S ∈ X.shortMembers
  case neg =>
    have hh (w : JointDraw V) :
        ¬X.Delegates X.paidSitesAll (X.selectedRule L w) i {f,e,r} := fun H => hS (HH w H).1
    norm_num [OpenHalf,hh,bit]
  obtain ⟨m,j,B⟩ := L.valid _ hS
  have hh : (𝔼 w : JointDraw V, bit (¬shortPage j (L.spoke S) w.2)) = 1/2 := by
    rw [mean_second (fun ρ => bit (¬shortPage j (L.spoke S) ρ))]
    have hc : (𝔼 ρ, bit (shortPage j (L.spoke S) ρ)) = 1/2 :=
      B.toShortSpoke.selected_half
    simp only [bit_inverse,expect_sub_distrib,Fintype.expect_const,hc]
    norm_num
  rw [OpenHalf,← hh]
  refine expect_le_expect fun w _ => ?_
  by_cases hw : shortPage j (L.spoke S) w.2
  · simp [bit,hw]
    split <;> norm_num
  have hD : ¬ X.Delegates X.paidSitesAll (X.selectedRule L w) i {f,e,r} := by
    intro H
    obtain ⟨_,_,j',hj',ha',hq⟩ := HH w H
    have he := h.feasible.owner (mem_sdiff.mp (mem_filter.mp B.book).1).1
      (mem_sdiff.mp (mem_filter.mp hj').1).1 B.spoke ha'
    exact hw (he.symm ▸ hq)
  simp [hw,hD]

end RegularIndex
end
end Tuza.ColorPlan
