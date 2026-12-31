import Tuza.FanGate
import Tuza.MergedRequests

/-! # Freeing the two spokes of a choice and a distant input (§10.2) -/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {u v x w y p z : V} {i j I : PageGroup (Sym2 V)} {s d g t : Sym2 V}
  {S T : Finset (Sym2 V)}
  (R : C.OrdinaryChoice v x p i j) (h : IsFeasible (triangles G) F)
  (ho : IsFeasible (triangles G) H) (hsub : F \ C.B ⊆ H)

include R

theorem OrdinaryChoice.left_spoke : C.OrdinarySpoke s(v,p) :=
  ⟨_,R.left,R.first,R.first_spoke⟩

theorem OrdinaryChoice.choices (hI : I ∈ H) (hf : IsFeasible (triangles G) H)
    (hinc : F \ C.B ⊆ H) : (insert s(v,p) {s(x,p)} ∩ support I).card ≤ 1 := by
  refine card_le_one.mpr fun a ha b hb => ?_
  obtain ⟨ha,hA⟩ := mem_inter.mp ha
  obtain ⟨hb,hB⟩ := mem_inter.mp hb
  have diff (h₁ : s(v,p) ∈ support I) (h₂ : s(x,p) ∈ support I) : False :=
    R.diff ((hf.owner (hinc (mem_filter.mp R.left).1) hI R.first h₁).trans
      (hf.owner hI (hinc (mem_filter.mp R.right).1) h₂ R.second))
  rw [mem_insert,mem_singleton] at ha hb
  grind only

include ho hsub

theorem OrdinaryChoice.avoid : Avoidable H {s(v,p),s(x,p)} := by
  intro b hb
  by_cases hi : s(v,p) ∈ support b
  · obtain ⟨U,hU,h₁⟩ := ho.avoid_noncore (R.left_spoke.off_core ho hsub) _ hb
    refine ⟨U,hU,disjoint_insert_left.mpr ⟨disjoint_singleton_left.mp h₁,
      disjoint_singleton_left.mpr ?_⟩⟩
    intro hm
    have hh := (tri_distinct R.triangle).1
    have heq := card_le_one.mp (R.choices hb ho hsub) _ (mem_inter.mpr
      ⟨by simp,hi⟩) _ (mem_inter.mpr ⟨by simp,subset_support hU hm⟩)
    rw [Sym2.eq_iff] at heq
    grind only
  obtain ⟨U,hU,h₂⟩ := ho.avoid_noncore (R.swap.left_spoke.off_core ho hsub) _ hb
  exact ⟨U,hU,disjoint_insert_left.mpr ⟨fun hm => hi (subset_support hU hm),h₂⟩⟩

include h in
theorem Distant.choice_avoid (D : C.Distant S T d) (he : s(v,x) ∈ S)
    (hc : d ∉ core (F \ C.B)) (hback : d ∈ occupied H → d ∈ occupied (F \ C.B)) :
    Avoidable H {d,s(v,p),s(x,p)} := by
  intro i hi
  by_cases hdi : d ∈ support i
  · obtain ⟨j,hj,hdj,hfar⟩ := D
    obtain ⟨b,hb,hdb⟩ := mem_biUnion.mp (hback (support_subset_occupied hi hdi))
    obtain rfl := ho.owner hi (hsub hb) hdi hdb
    have hd' : d ∈ C.zone i := by rw [zone,ite_eq_right (mem_sdiff.mp hb).2]; exact hdb
    obtain rfl := zone_owner h (mem_sdiff.mp hb).1 (mem_filter.mp hj).1 hd' hdj
    obtain ⟨u,hu,hdu⟩ := (h.mono sdiff_subset).avoid_noncore hc _ hb
    refine ⟨u,hu,disjoint_insert_left.mpr ⟨disjoint_singleton_left.mp hdu,?_⟩⟩
    refine disjoint_left.mpr fun e he' heu => hfar e ?_ ?_
    · rw [zone,ite_eq_right (mem_sdiff.mp hb).2]
      exact subset_support hu heu
    · exact near_left R.triangle he (by simp [tri]) (by rw [book_sides]; exact mem_insert_of_mem he')
  obtain ⟨u,hu,hdu⟩ := R.avoid ho hsub i hi
  exact ⟨_,hu,disjoint_insert_left.mpr ⟨fun hm => hdi (subset_support hu hm),hdu⟩⟩

end Tuza.ColorPlan
