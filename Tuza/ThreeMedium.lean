import Tuza.TwoMedium
import Tuza.MediumFan

/-! # Three medium singles

Among the three orientations of the short demands, two consecutive
singles have the same orientation. The length-one gap between the
short demands can be filled before the last pair is considered.
-/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z : V} (M : C.ThreeFrame E a b c x y z)
    (h : IsOptimal (triangles G) F) (hn : C.NoChords x y z)
variable {p q p' q' p'' q'' : V → Prop} {R T J : Finset (Sym2 V)} {r s : Sym2 V}
    {u v : V} {i : PageGroup (Sym2 V)}
variable {d d' f k l : Sym2 V} {hinj : C.DistinctInputs}

theorem MarkedReserve.in_block (hm : C.MarkedReserve s(a,x) i) :
    ∃ u r, r ∈ C.zone i ∧ r ∈ C.marks ∧ C.OpenTip a x u r := by
  obtain ⟨hi,f,hf,r,hr,hred,ht⟩ := hm
  obtain ⟨b,c,d,_,_,_,he⟩ := (mem_triangles G).mp ht
  obtain ⟨u,hu⟩ := page_form (show s(a,x) ∈ tri b c d by rw [← he]; simp)
  have hx := he.trans hu
  obtain ⟨k,hk⟩ := C.tag_of_red hred
  refine ⟨u,r,hr,?_,hx ▸ ht,⟨k,hk⟩,f,hf,hx.symm⟩
  rw [zone,ite_eq_left hi] at hr
  exact hred.resolve_left (not_not.mpr (C.block_subset_extended hi hr))

include h in
theorem MediumFirst.between (A : C.MediumFirst a b x) (hs : {tri a b x} ∈ F)
    (hu : C.HasBasicTip a x u) (v : V) :
    ∃ R : Finset (Sym2 V), R.card ≤ 1 ∧ R ⊆ C.marks ∧
      (∀ r ∈ R, b ∈ r ∨ x ∈ r) ∧ ∃ w, C.TipsIn R b x w ∧ u ≠ w ∧ w ≠ v := by
  by_cases hm : ∃ w, C.HasBasicTip b x w ∧ u ≠ w ∧ w ≠ v
  · obtain ⟨w,hw,hn,hv⟩ := hm
    exact ⟨∅,by simp,empty_subset _,by simp,w,.inl hw,hn,hv⟩
  have hxu : C.HasBasicTip b x u := by
    obtain ⟨w,hw,hne⟩ := A.long.avoid v
    by_cases hh : u = w
    · exact hh.symm ▸ hw
    · exact False.elim (hm ⟨w,hw,hh,hne⟩)
  rcases A.shared u hu hxu with hl|⟨l,m,⟨s,hsm,wl⟩,⟨t,htm,wm⟩,hne⟩
  · obtain ⟨w,hw,hwu,hwv⟩ := hl.avoid u v
    exact False.elim (hm ⟨w,hw,hwu.symm,hwv⟩)
  have hmark {n r} (w : C.OpenTip b x n r) (hr : r ∈ C.marks) (hn : n ≠ v) :
      ∃ R : Finset (Sym2 V), R.card ≤ 1 ∧ R ⊆ C.marks ∧
        (∀ r ∈ R, b ∈ r ∨ x ∈ r) ∧ ∃ w, C.TipsIn R b x w ∧ u ≠ w ∧ w ≠ v := by
    have hw : C.HasMarkedTip b x n := ⟨r,hr,w⟩
    refine ⟨{r},by simp,singleton_subset_iff.mpr hr,?_,n,.inr ⟨r,by simp,w⟩,?_,hn⟩
    · intro t ht
      rw [mem_singleton.mp ht]
      rcases w.side with he|he <;> simp [he]
    · exact fun heq => hw.not_basic h hs (by simp [tri]) (tip_edge _ _ _) (heq ▸ hu)
  by_cases hh : l = v
  · exact hmark wm htm (by grind only)
  exact hmark wl hsm hh

namespace ThreeFrame
variable (hi : C.DistinctInputs)
include M h hn hi

theorem consecutive_medium (A : C.MediumFirst a b x)
    (B : C.MediumFirst b c z) (D : C.MediumPair c a y) : False := by
  obtain ⟨u,hu⟩ := A.short
  obtain ⟨v,hv⟩ := B.short
  have hu' := (hu u).mpr rfl
  have hv' := (hv v).mpr rfl
  obtain ⟨R,hc,hr,ha,w,hw,huw,hwv⟩ := A.between h M.abx hu' v
  obtain ⟨t,ht,htv⟩ := B.long.avoid v
  have hp : PathFour (C.TipsIn R a x) (C.TipsIn R b x)
      (C.TipsIn R b z) (C.TipsIn R c z) :=
    ⟨u,w,v,t,.inl hu',hw,.inl hv',.inl ht,huw,hwv,htv.symm⟩
  rcases D with D|D
  · refine M.spin.medium_path h hn.spin hi D hc hr ?_ hp
    intro r hs
    rcases ha r hs with hh|hh
    · exact ⟨b,by simp,hh⟩
    · exact ⟨x,by simp,hh⟩
  refine M.spin.swapAB.medium_path h hn.spin.swapAB hi D hc hr ?_ hp.flip
  intro r hs
  rcases ha r hs with hh|hh
  · exact ⟨b,by simp,hh⟩
  · exact ⟨x,by simp,hh⟩

theorem reverse_medium (A : C.MediumFirst b a x)
    (B : C.MediumFirst c b z) (D : C.MediumPair c a y) : False :=
  M.spin.spin.swapAB.consecutive_medium h hn.spin.spin.swapAB hi B A D.flip

theorem three_medium (A : C.MediumPair a b x)
    (B : C.MediumPair b c z) (D : C.MediumPair c a y) : False := by
  rcases A with A|A <;> rcases B with B|B
  · exact M.consecutive_medium h hn hi A B D
  · rcases D with D|D
    · exact M.spin.consecutive_medium h hn.spin hi D A (.inr B)
    · exact M.spin.spin.reverse_medium h hn.spin.spin hi B D (.inl A)
  · rcases D with D|D
    · exact M.spin.spin.consecutive_medium h hn.spin.spin hi B D (.inr A)
    · exact M.spin.reverse_medium h hn.spin hi D A (.inl B)
  · exact M.reverse_medium h hn hi A B D

end ThreeFrame
end Tuza.ColorPlan
