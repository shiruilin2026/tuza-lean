import Tuza.MediumPath

/-! # Completing the other four demands around a medium short edge -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z : V} (M : C.ThreeFrame E a b c x y z)
    (h : IsOptimal (triangles G) F) (hn : C.NoChords x y z)
variable {p q p' q' p'' q'' : V → Prop} {R T J : Finset (Sym2 V)} {r s : Sym2 V}
    {u v : V} {i : PageGroup (Sym2 V)}
variable {d d' f k l : Sym2 V} {hinj : C.DistinctInputs}

def WeakBasic (C : ColorPlan G F) (a b x : V) :=
  WeakPair (C.HasBasicTip a x) (C.HasBasicTip b x)

theorem OrdinaryPair.weak (A : C.OrdinaryPair a b x) (ho : IsOptimal (triangles G) F)
    (hs : {tri a b x} ∈ F) : C.WeakBasic a b x := by
  rcases A with A|⟨ha,_,hb⟩|⟨hb,_,ha⟩
  · have he := (A.lists ho hs).2
    rcases he.long with ha|hb
    · obtain ⟨v,hv,_⟩ := he.second x
      exact .inr ⟨ha,v,hv⟩
    · obtain ⟨u,hu,_⟩ := he.first x
      exact .inl ⟨⟨u,hu⟩,hb⟩
  · exact .inl ⟨ha,hb⟩
  · exact .inr ⟨ha,hb⟩

theorem MediumFirst.weak (A : C.MediumFirst a b x) : C.WeakBasic a b x := by
  obtain ⟨u,hu⟩ := A.short
  exact .inl ⟨⟨u,(hu u).mpr rfl⟩,A.long⟩

theorem WeakBasic.flip (A : C.WeakBasic a b x) : C.WeakBasic b a x := WeakPair.swap A

theorem ChosenPair.marked (A : C.ChosenPair a b x p q R) : R ⊆ C.marks := by
  intro r hr
  rcases A.info r hr with ha|hb
  · exact ha.1
  · exact hb.1

theorem ChosenPair.two (A : C.ChosenPair a b x p q R) (hp : Two p) (hq : Two q) :
    Two (C.TipsIn R a x) ∧ Two (C.TipsIn R b x) := by
  obtain ⟨u,v,hu,hv,hn⟩ := hp
  obtain ⟨s,t,hs,ht,hn'⟩ := hq
  exact ⟨⟨u,v,A.left _ hu,A.left _ hv,hn⟩,⟨s,t,A.right _ hs,A.right _ ht,hn'⟩⟩

namespace ThreeFrame
variable (hi : C.DistinctInputs) (A : C.MediumFirst a b x)
include M h hn A hi

theorem far_two (B : C.TwoDemands b c z) (D : C.WeakBasic c a y) : False := by
  obtain ⟨p,q,R,B,hp,hq⟩ := B
  obtain ⟨hl,hr⟩ := B.two hp hq
  refine M.medium_path h hn hi A B.size B.marked ?_ ((WeakPair.in_tips D R).close hl hr)
  intro r hr
  obtain ⟨u,hu,hur,_⟩ := B.through hr
  exact ⟨u,by simp at hu ⊢; grind only,hur⟩

theorem near_mark_choice (B : C.WeakBasic b c z) (wm : C.OpenTip c y u r) (hr : r ∈ C.marks)
    (hb : ∃ t, C.HasBasicTip c y t) (hl : Two (C.HasBasicTip a y)) : False := by
  obtain ⟨t,ht⟩ := hb
  have hh : C.HasMarkedTip c y u := ⟨r,hr,wm⟩
  have he : s(c,y) ∈ tri a c y := by simp [tri]
  have hne : t ≠ u := fun heq => hh.not_basic h M.acy he he (heq ▸ ht)
  have hp : Two (C.TipsIn {r} c y) := ⟨t,u,.inl ht,.inr ⟨r,by simp,wm⟩,hne⟩
  refine M.medium_path h hn hi A (R := {r}) (by simp) (singleton_subset_iff.mpr hr) ?_
    ((WeakPair.in_tips B {r}).path hp (hl.in_tips _))
  intro s hs
  rw [mem_singleton.mp hs]
  rcases wm.side with hh|hh
  · exact ⟨c,by simp,by simp [hh]⟩
  · exact ⟨y,by simp,by simp [hh]⟩

theorem near_extra_choice (B : C.WeakBasic b c z) (wm : C.OpenTip a y u r) (hr : r ∈ C.marks)
    (hb : ∃ t, C.HasBasicTip a y t) (hl : Two (C.HasBasicTip c y)) (hy : y ∈ r) : False := by
  obtain ⟨t,ht⟩ := hb
  have hh : C.HasMarkedTip a y u := ⟨r,hr,wm⟩
  have he := tip_edge a c y
  have hne : t ≠ u := fun heq => hh.not_basic h M.acy he he (heq ▸ ht)
  have hp : Two (C.TipsIn {r} a y) := ⟨t,u,.inl ht,.inr ⟨r,by simp,wm⟩,hne⟩
  refine M.medium_path h hn hi A (R := {r}) (by simp) (singleton_subset_iff.mpr hr) ?_
    ((WeakPair.in_tips B {r}).path (hl.in_tips _) hp)
  intro s hs
  exact ⟨y,by simp,by rw [mem_singleton.mp hs]; exact hy⟩

end ThreeFrame
end Tuza.ColorPlan
