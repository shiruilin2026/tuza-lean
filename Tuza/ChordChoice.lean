import Tuza.ChordInput

/-! # Selecting three contacts opposite a single exterior chord (§5)

The middle single supplies two different tips. At most one of their
requests uses a block, and in that event the block contains no input.
At the blocked end, two base classes suffice to avoid both the adjacent
tip and the requested block.
-/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z u v w : V} {d r s t k : Sym2 V}

structure MiddleTip (C : ColorPlan G F) (p z v : V) (s : Sym2 V) : Prop where
  witness : C.OpenTip p z v s
  red : C.Red s
  compat : ∀ ⦃f d⦄, C.Calls f d → C.InputOK d s

theorem MiddleTip.basic (wt : C.HasBasicTip b z v) :
    ∃ s, C.MiddleTip b z v s ∧ s ∉ extended G F := by
  obtain ⟨r,wr⟩ := wt
  exact ⟨r,⟨wr.openTip,.inl wr.2.1,fun _ _ _ => .outside wr.2.1⟩,wr.2.1⟩

theorem ReserveData.middle (A : C.ReserveData b c z) (hf : IsFeasible (triangles G) F) :
    ∃ v s, C.MiddleTip b z v s := by
  obtain ⟨i,_,⟨⟨hi,f,hf',s,hs,hred,ht⟩,hempty⟩,_⟩ := A.marks
  obtain ⟨p,q,w,_,_,_,heq⟩ := (mem_triangles G).mp ht
  obtain ⟨v,hv⟩ := page_form (show s(b,z) ∈ tri p q w by rw [← heq]; simp)
  have he := heq.trans hv
  refine ⟨v,s,⟨he ▸ ht,⟨C.extra i,.inr ⟨i,hi,rfl,?_⟩⟩,f,hf',he.symm⟩,hred,?_⟩
  · rwa [zone,ite_eq_left hi] at hs
  · intro f d hc j hj hd hs'
    obtain rfl := zone_owner hf (mem_filter.mp (C.sub hi)).1
      (mem_filter.mp (C.sub hj)).1 hs hs'
    exact False.elim (hempty _ hd _ hc)

theorem AllPair.middle_tips (B : C.AllPair b c z) (h : IsOptimal (triangles G) F)
    (hs : {tri b c z} ∈ F) :
    ∃ v w s t, C.MiddleTip b z v s ∧ C.MiddleTip c z w t ∧ v ≠ w ∧ C.Separate s t := by
  have pair (hpair : ∃ v w, C.HasBasicTip b z v ∧ C.HasBasicTip c z w ∧ v ≠ w) :
      ∃ v w s t, C.MiddleTip b z v s ∧ C.MiddleTip c z w t ∧ v ≠ w ∧ C.Separate s t := by
    obtain ⟨v,w,hv,hw,hne⟩ := hpair
    obtain ⟨s,hv,hs⟩ := MiddleTip.basic hv
    obtain ⟨t,hw,_⟩ := MiddleTip.basic hw
    exact ⟨_,_,_,_,hv,hw,hne,.of_out hs⟩
  rcases B with B|B|B|B|B
  · exact pair (B.basic_neighbors h hs)
  · obtain ⟨v,s,hv⟩ := B.middle h.feasible
    obtain ⟨w,hw,hwv,_⟩ := B.long.avoid v v
    obtain ⟨t,hw,ht⟩ := MiddleTip.basic hw
    exact ⟨_,_,_,_,hv,hw,hwv.symm,(Separate.of_out ht).flip⟩
  · obtain ⟨w,t,hw⟩ := B.middle h.feasible
    obtain ⟨v,hv,hvw,_⟩ := B.long.avoid w w
    obtain ⟨s,hv,hs⟩ := MiddleTip.basic hv
    exact ⟨_,_,_,_,hv,hw,hvw,.of_out hs⟩
  · obtain ⟨v,hv⟩ := B.short
    obtain ⟨w,hw,hwv⟩ := B.long.avoid v
    exact pair ⟨v,w,(hv v).mpr rfl,hw,hwv.symm⟩
  obtain ⟨w,hw⟩ := B.short
  obtain ⟨v,hv,hvw⟩ := B.long.avoid w
  exact pair ⟨v,w,hv,(hw w).mpr rfl,hvw⟩

namespace ThreeFrame
variable (M : C.ThreeFrame E a b c x y z) (h : IsOptimal (triangles G) F)
    (honly : C.OnlyXY x y z)
include M h honly

private theorem end_misses_z (W : C.BaseOption b x u d r)
    {i : PageGroup (Sym2 V)} (hi : i ∈ C.B) (hr : r ∈ C.zone i) : ¬OnGroup i z := by
  intro hz
  have hn := M.nodup
  simp at hn
  obtain ⟨_,_,heq⟩ := W.data
  rcases W.ends_data heq with ⟨_,rfl⟩|⟨_,rfl⟩
  · obtain ⟨hm,hedge,htag⟩ := M.block_chord h.feasible hi (by simp) (by simp)
      (zone_on hr (by simp : x ∈ s(x,u))) hz (by grind only)
    have hh := honly _ hm hedge _ htag
    rw [Sym2.eq_iff] at hh
    grind only
  have := M.terminal_block h.feasible hi (by simp) (by simp)
    (zone_on hr (by simp : b ∈ s(b,u))) hz
  grind only

theorem end_far (W : C.BaseOption b x u d r) (ww : C.OpenTip c z w t) :
    C.Separate r t := by
  intro i hi hr ht
  have hc := (ww.meets_demand ht).resolve_right (M.end_misses_z h honly W hi hr)
  have hn := M.nodup
  simp at hn
  obtain ⟨_,_,heq⟩ := W.data
  rcases W.ends_data heq with ⟨_,rfl⟩|⟨_,rfl⟩
  · have := M.terminal_block h.feasible hi (by simp) (by simp) hc
      (zone_on hr (by simp : x ∈ s(x,u)))
    grind only
  have := M.terminal_block h.feasible hi (by simp) (by simp) hc
    (zone_on hr (by simp : b ∈ s(b,u)))
  grind only

theorem end_avoid (hb : Two (C.BaseKey s(b,x))) (wv : C.OpenTip b z v s) :
    ∃ u d r, C.BaseOption b x u d r ∧ u ≠ v ∧ C.Separate r s := by
  have hbx : s(b,x) ∈ tri a b x := by simp [tri]
  rcases wv.side with rfl|rfl
  · obtain ⟨k,hk⟩ := wv.classed
    obtain ⟨l,hl,hne⟩ := hb.avoid k
    obtain ⟨u,d,r,W,hr⟩ := hl.option
    obtain ⟨hneq,hsep⟩ := C.tag_separation h.feasible hr hk hne
    refine ⟨_,_,_,W,?_,?_⟩
    · rintro rfl
      obtain ⟨f,⟨i,hi,hfi,_⟩,heq⟩ := W.data
      rcases W.ends_data heq with ⟨rfl,_⟩|⟨_,hh⟩
      · exact C.tag_out h.feasible hk
          (support_subset_occupied (mem_filter.mp (C.ordinary hi)).1 (fixed_subset _ hfi))
      · exact hneq hh
    · intro i hi hri hsi
      rw [zone,ite_eq_left hi] at hri hsi
      exact hsep i hi hri hsi
  obtain ⟨k,l,hk,hl,hne⟩ := hb
  obtain ⟨u,d,r,W,hr⟩ := hk.option
  obtain ⟨u',d',r',W',hr'⟩ := hl.option
  have sep {u d r} (W : C.BaseOption b x u d r) : C.Separate r s(z,v) :=
    fun _ hi hri hsi => M.end_misses_z h honly W hi hri (zone_on hsi (by simp))
  by_cases hv : u = v
  · exact ⟨_,_,_,W',hv ▸ (W.ne h W' M.abx hbx hr hr' hne).symm,sep W'⟩
  exact ⟨_,_,_,W,hv,sep W⟩

end ThreeFrame
end Tuza.ColorPlan
