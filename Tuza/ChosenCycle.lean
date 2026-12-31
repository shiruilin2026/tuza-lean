import Tuza.MarkConflict

/-! # No-chord selection when two pairs have two options per demand -/
namespace Tuza.ColorPlan.ThreeFrame
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z : V} (M : C.ThreeFrame E a b c x y z)
    (h : IsOptimal (triangles G) F) (hn : C.NoChords x y z)
variable {p q p' q' p'' q'' : V → Prop} {R T J : Finset (Sym2 V)} {r s : Sym2 V}
    {u v : V} {i : PageGroup (Sym2 V)}
include M h hn

theorem separate_requests (A : C.ChosenPair a b x p q R)
    (B : C.ChosenPair b c z p' q' T) (D : C.ChosenPair c a y p'' q'' J)
    (hi : i ∈ C.B) (hr : r ∈ R) (hs : s ∈ T) (hri : r ∈ C.zone i) (hsi : s ∈ C.zone i) :
    False := by
  obtain ⟨ha,hb⟩ := M.mark_joint h hn A B hi (mem_inter.mpr ⟨hr,hri⟩) (mem_inter.mpr ⟨hs,hsi⟩)
  exact M.clash h hn ha hb D

theorem joint_requests (A : C.ChosenPair a b x p q R)
    (B : C.ChosenPair b c z p' q' T) (D : C.ChosenPair c a y p'' q'' J)
    (i) (hi : i ∈ C.B) : ((R ∪ T ∪ J) ∩ C.zone i).card ≤ 1 := by
  have ab := fun {r s} => M.separate_requests h hn A B D hi (r := r) (s := s)
  have bd := fun {r s} => M.spin.spin.separate_requests h hn.spin.spin B D A hi (r := r) (s := s)
  have da := fun {r s} => M.spin.separate_requests h hn.spin D A B hi (r := r) (s := s)
  refine card_le_one.mpr ?_
  intro r hr s hs
  obtain ⟨hr,hri⟩ := mem_inter.mp hr
  obtain ⟨hs,hsi⟩ := mem_inter.mp hs
  simp only [mem_union,or_assoc] at hr hs
  rcases hr with hr|hr|hr <;> rcases hs with hs|hs|hs
  · exact card_le_one.mp A.size _ hr _ hs
  · exact False.elim (ab hr hs hri hsi)
  · exact False.elim (da hs hr hsi hri)
  · exact False.elim (ab hs hr hsi hri)
  · exact card_le_one.mp B.size _ hr _ hs
  · exact False.elim (bd hr hs hri hsi)
  · exact False.elim (da hr hs hri hsi)
  · exact False.elim (bd hs hr hsi hri)
  · exact card_le_one.mp D.size _ hr _ hs

theorem no_chosen_cycle (A : C.ChosenPair a b x p q R)
    (B : C.ChosenPair b c z p' q' T) (D : C.ChosenPair c a y p'' q'' J)
    (hc : CycleSix p q p' q' p'' q'') : False := by
  obtain ⟨u,v,w,l,m,n,hu,hv,hw,hl,hm,hn',hadj⟩ := hc
  have ha : R ⊆ R ∪ T ∪ J := subset_union_left.trans subset_union_left
  have hb : T ⊆ R ∪ T ∪ J := subset_union_right.trans subset_union_left
  have hd : J ⊆ R ∪ T ∪ J := subset_union_right
  exact M.no_sparse_cycle h hn (M.joint_requests h hn A B D)
    ⟨u,v,w,l,m,n,(A.left _ hu).weaken ha,(A.right _ hv).weaken ha,
      (B.left _ hw).weaken hb,(B.right _ hl).weaken hb,
      (D.left _ hm).weaken hd,(D.right _ hn').weaken hd,hadj⟩

theorem two_flexible (A : C.TwoDemands a b x) (B : C.TwoDemands b c z)
    (D : C.OrdinaryPair c a y) : False := by
  obtain ⟨_,_,_,ha,hl,hr⟩ := A
  obtain ⟨_,_,_,hb,hl',hr'⟩ := B
  obtain ⟨_,_,_,hd⟩ := D.choose h (by rw [tri_swap]; exact M.acy)
  exact M.no_chosen_cycle h hn ha hb hd (cycle_six_pairs ha.lists hb.lists hd.lists
    (adjacentTips_of_two (.inl hr)) (adjacentTips_of_two (.inl hr'))
    (adjacentTips_of_two (.inr hl)) (clearGap_of_free_end (.inl hr))
    (clearGap_of_free_end (.inl hr')) (clearGap_of_free_end (.inr hl')))

end Tuza.ColorPlan.ThreeFrame
