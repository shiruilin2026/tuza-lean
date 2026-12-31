import Tuza.FullExtra
import Tuza.LengthSelection

/-! # Deriving the special-base witness conditions from the length tests

The short demand, when there is one, comes first in StrongLengths and
FanLengths. SpecialLists records the long demand first. The base and
the closing are unordered, so the change of order is immaterial.
-/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {x y z t a b : V}

theorem SpecialLists.wide_long (hx : Three (C.HasBasicTip x z)) :
    Three (C.JoinedTip x y z) := by
  obtain ⟨u,v,w,hu,hv,hw,hn⟩ := hx
  exact ⟨u,v,w,.inl hu.option,.inl hv.option,.inl hw.option,hn⟩

private theorem wide_extra (hx : Two (C.HasBasicTip x z))
    (ht : C.JoinedTip x y z t) (hn : ¬ C.HasBasicTip x z t) :
    Three (C.JoinedTip x y z) := by
  obtain ⟨u,v,hu,hv,hne⟩ := hx
  exact ⟨u,v,t,.inl hu.option,.inl hv.option,ht,hne,
    fun he => hn (he ▸ hu),fun he => hn (he ▸ hv)⟩

private theorem wide_mark (h : IsOptimal (triangles G) F)
    (hs : {tri y x z} ∈ F) (hx : Two (C.HasBasicTip x z))
    (hm : C.HasMarkedTip x z t ∨ C.HasMarkedTip y z t) : Three (C.JoinedTip x y z) := by
  apply wide_extra hx (t := t)
  · rcases hm with ⟨r,_,hr⟩|⟨s,_,hs⟩
    · exact .inl ⟨r,hr⟩
    exact .inr ⟨s,hs⟩
  · have he : s(x,z) ∈ tri y x z := by simp [tri]
    rcases hm with hm|hm
    · exact hm.not_basic h hs he he
    exact hm.not_basic h hs (tip_edge _ _ _) he

private theorem narrow_same (hx : Two (C.HasBasicTip x z)) (hy : Two (C.HasBasicTip y z))
    (hn : ¬ Three (C.JoinedTip x y z)) :
    C.basicTips y z = C.basicTips x z ∧ (C.basicTriangles s(y,z)).card = 2 ∧
      (C.basicTriangles s(x,z)).card = 2 := by
  obtain ⟨a,b,ha,hb,hab⟩ := hx
  have cover (t) (ht : C.JoinedTip x y z t) : t = a ∨ t = b := by
    by_contra! hne
    exact hn ⟨a,b,t,.inl ha.option,.inl hb.option,ht,hab,hne.1.symm,hne.2.symm⟩
  have htx : C.basicTips x z = {a,b} := by
    apply Subset.antisymm
    · intro t ht
      simpa using cover _ (.inl (C.mem_basicTips.mp ht).option)
    · exact insert_subset (C.mem_basicTips.mpr ha) (singleton_subset_iff.mpr (C.mem_basicTips.mpr hb))
  have hty : C.basicTips y z = {a,b} := by
    apply eq_of_subset_of_card_le
    · intro t ht
      simpa using cover _ (.inr (C.mem_basicTips.mp ht).option)
    · rw [card_pair hab,C.card_basicTips]
      obtain ⟨u,v,hu,hv,huv⟩ := hy
      rw [← C.card_basicTips]
      exact one_lt_card_iff.mpr ⟨u,v,C.mem_basicTips.mpr hu,C.mem_basicTips.mpr hv,huv⟩
  rw [← C.card_basicTips,← C.card_basicTips,htx,hty,card_pair hab]
  simp

theorem OrdinaryLengths.special (L : C.OrdinaryLengths y x z)
    (h : IsOptimal (triangles G) F) (hs : {tri y x z} ∈ F) : C.SpecialLists x y z := by
  obtain ⟨hx,hy⟩ := L
  have H := C.basic_tips_two hx
  rcases hy with ⟨hy,hex⟩|⟨hy,i,hi⟩
  · have K := C.basic_tips_two hy
    have hsecond : ∃ t, C.HasBasicTip y z t := by
      obtain ⟨t,_,ht,_⟩ := K
      exact ⟨t,ht⟩
    refine ⟨H,.inl hsecond,.inl K.options,?_⟩
    refine or_iff_not_imp_left.mpr fun hn => ?_
    obtain ⟨he,ha,hb⟩ := narrow_same H K hn
    have hnm : ¬∃ i, C.MarkedReserve s(y,z) i := by
      rintro ⟨i,hi⟩
      obtain ⟨t,ht⟩ := hi.tip
      exact hn (wide_mark h hs H (.inr ht))
    have hnm' : ¬∃ i, C.MarkedReserve s(x,z) i := by
      rintro ⟨i,hi⟩
      obtain ⟨t,ht⟩ := hi.tip
      exact hn (wide_mark h hs H (.inl ht))
    obtain ⟨hy',hx'⟩ := (hex ha hb hnm hnm').2 he
    exact ⟨base_triangles_nonempty hx',base_triangles_nonempty hy',K⟩
  · obtain ⟨u,hu⟩ := C.basic_tips_fixed hy
    have hu' := (hu u).mpr rfl
    obtain ⟨t,ht⟩ := hi.tip
    have hne := ht.not_basic h hs (tip_edge _ _ _) (tip_edge y x z)
    have htu : t ≠ u := fun he => hne (he.symm ▸ hu')
    refine ⟨H,.inl ⟨u,hu'⟩,.inl ⟨t,u,?_,hu'.option,htu⟩,.inl (wide_mark h hs H (.inr ht))⟩
    obtain ⟨_,_,hw⟩ := ht
    exact ⟨_,hw⟩

theorem MediumFirst.special (L : C.MediumFirst y x z) (h : IsOptimal (triangles G) F)
    (hs : {tri y x z} ∈ F) : C.SpecialLists x y z := by
  obtain ⟨t,ht⟩ := L.short
  obtain ⟨k,_,hk,_⟩ := L.bases
  have hy := (ht t).mpr rfl
  refine ⟨L.long,.inl ⟨_,hy⟩,.inr (.inl ⟨_,hk⟩),.inl ?_⟩
  by_cases hx : C.HasBasicTip x z t
  · rcases L.shared _ hy hx with hlong|⟨_,_,hm,_⟩
    · exact SpecialLists.wide_long hlong
    exact wide_mark h hs L.long (.inl hm)
  exact wide_extra L.long (.inr hy.option) hx

theorem ReservedFirst.special (L : C.ReservedFirst y x z) (h : IsFeasible (triangles G) F) :
    C.SpecialLists x y z := by
  obtain ⟨t,q,r,s,ht,hq,hne,_⟩ := L.options h
  exact ⟨L.long.first_two,.inr L,.inl ⟨t,q,⟨r,ht⟩,⟨s,hq⟩,hne⟩,
    .inl (SpecialLists.wide_long L.long)⟩

theorem StrongLengths.special (L : C.StrongLengths y x z)
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs) (hs : {tri y x z} ∈ F) :
    C.SpecialLists x y z := by
  rcases L with L|L|L
  · exact L.special h hs
  · exact (L.first h hinj hs).special h hs
  · exact L.data.first.special h.feasible

/-- For either choice of short edge only the fan lengths are needed. -/
theorem FanLengths.special (L : C.FanLengths y x z t) : C.SpecialLists x y z := by
  have hl := C.basic_tips_three L.long
  have hy := (L.second_tip t).mpr rfl
  exact ⟨hl.first_two,.inl ⟨_,hy⟩,.inr (.inr ⟨hl,t,hy,(L.first_tip t).mpr rfl⟩),
    .inl (SpecialLists.wide_long hl)⟩

end Tuza.ColorPlan
