import Tuza.OrdinaryPair
import Tuza.PairSparse

/-! # Two omissions with ordinary strong singles and fans (§5)

With one short basic list and a marked reserve, first choose distinct
basic tips on the other single. One exposure then supplies two choices
on each of the remaining demands. When there is a chord it suffices
to prepare the two ends instead.
-/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y : V} {k : Sym2 V} (h : IsOptimal (triangles G) F)

include h

theorem OrdinaryPair.basic_neighbors (A : C.OrdinaryPair a b x) (hs : {tri a b x} ∈ F) :
    ∃ u v, C.HasBasicTip a x u ∧ C.HasBasicTip b x v ∧ u ≠ v := by
  have wh : ((∃ u, C.HasBasicTip a x u) ∧ Two (C.HasBasicTip b x)) ∨
      ((∃ v, C.HasBasicTip b x v) ∧ Two (C.HasBasicTip a x)) := by
    rcases A with A|⟨hu,_,hb⟩|⟨hv,_,ha⟩
    · have he := (A.lists h hs).2
      rcases he.long with ha|hb
      · obtain ⟨v,hv,_⟩ := he.second x
        exact .inr ⟨⟨v,hv⟩,ha⟩
      · obtain ⟨u,hu,_⟩ := he.first x
        exact .inl ⟨⟨u,hu⟩,hb⟩
    · exact .inl ⟨hu,hb⟩
    · exact .inr ⟨hv,ha⟩
  rcases wh with ⟨⟨u,hu⟩,hb⟩|⟨⟨v,hv⟩,ha⟩
  · obtain ⟨v,hv,hvu⟩ := hb.avoid u
    exact ⟨u,v,hu,hv,hvu.symm⟩
  obtain ⟨u,hu,huv⟩ := ha.avoid v
  exact ⟨u,v,hu,hv,huv⟩

/-- The endpoint can avoid an exterior chord. A marked reserve
supplies this option even if the only basic tip is the other extra. -/
theorem OrdinaryPair.off_outer (A : C.OrdinaryPair a b x) (hs : {tri a b x} ∈ F)
    (q : OuterEdge G F x y) : ∃ u r, C.OpenTip b x u r ∧ r ≠ s(x, y) := by
  have hh : C.AvoidsExtra b x ∨ ∃ i, C.MarkedReserve s(b, x) i := by
    rcases A with A|⟨_,_,hb⟩|⟨_,hm,_⟩
    · exact .inl (A.lists h hs).2.second
    · exact .inl hb.avoidsExtra
    · exact .inr hm
  rcases hh with ha|⟨i,hi⟩
  · obtain ⟨u,⟨r,hr⟩,hn⟩ := ha y
    refine ⟨u,r,hr.openTip,fun heq => ?_⟩
    obtain ⟨_,_,ht⟩ := hr.openTip.edge
    have hu := (hr.openTip.ends ht).2
    rw [heq,Sym2.mem_iff] at hu
    obtain rfl := hu.resolve_left (tri_distinct hr.1).2.1.symm
    exact (hn.resolve_left (not_not.mpr rfl)) q
  obtain ⟨u,r,hr,hw⟩ := hi.tip
  obtain ⟨j,hj,hrj⟩ := C.inBlock r hr
  exact ⟨u,r,hw,fun heq => q.2 (heq ▸ C.block_subset_extended hj hrj)⟩

theorem MarkPair.free_both (A : C.MarkPair a b x) (hs : {tri a b x} ∈ F) :
    ∃ H, IsOptimal (triangles G) H ∧ F \ C.B ⊆ H ∧
      (∀ l m t, C.HasBasicTip l m t → C.FreedTip H l m t) ∧
      Two (C.FreedTip H a x) ∧ Two (C.FreedTip H b x) := by
  rcases A with ⟨⟨u,hu⟩,⟨i,hi⟩,⟨v,w,hv,hw,hvw⟩⟩|⟨⟨u,hu⟩,⟨i,hi⟩,⟨v,w,hv,hw,hvw⟩⟩
  · obtain ⟨t,ht⟩ := hi.tip
    obtain ⟨H,ho,hsub,hb,hm⟩ := ht.expose h
    have hn : t ≠ u := fun he => ht.not_basic h hs (tip_edge _ _ _) (tip_edge _ _ _) (he ▸ hu)
    exact ⟨H,ho,hsub,hb,⟨t,u,hm,hb _ _ _ hu,hn⟩,v,w,hb _ _ _ hv,hb _ _ _ hw,hvw⟩
  obtain ⟨t,ht⟩ := hi.tip
  obtain ⟨H,ho,hsub,hb,hm⟩ := ht.expose h
  have hg : s(b, x) ∈ tri a b x := by simp [tri]
  have hn : t ≠ u := fun he => ht.not_basic h hs hg hg (he ▸ hu)
  exact ⟨H,ho,hsub,hb,⟨v,w,hb _ _ _ hv,hb _ _ _ hw,hvw⟩,t,u,hm,hb _ _ _ hu,hn⟩

namespace PairFrame
variable (M : C.PairFrame E a b c x y) (hinj : C.DistinctInputs) (L : C.OmittedSet E)
include M

theorem no_mark_pair_clear (hn : C.PairClear b c x y)
    (A : C.MarkPair a b x) (B : C.OrdinaryPair a c y) : False := by
  obtain ⟨v,w,hv,hw,hvw⟩ := B.basic_neighbors h M.acy
  obtain ⟨H,ho,hsub,hb,ha,hx⟩ := A.free_both h M.abx
  obtain ⟨u,hu,huv⟩ := ha.avoid v
  obtain ⟨t,ht,htu⟩ := hx.avoid u
  exact M.no_freed_path h hn ho hsub ⟨t,u,v,w,ht,hu,hb _ _ _ hv,hb _ _ _ hw,htu,huv,hvw⟩

theorem no_ordinary_chord (hc : C.NoCross b c x y) (hxy : s(x, y) ∈ G.edgeSet)
    (hr : C.Tag s(x, y) k) (A : C.OrdinaryPair a b x) (B : C.OrdinaryPair a c y) : False := by
  by_cases he : s(x, y) ∈ extended G F
  · obtain ⟨_,_,_,hu,_⟩ := A.basic_neighbors h M.abx
    obtain ⟨_,_,_,hv,_⟩ := B.basic_neighbors h M.acy
    exact M.block_chord h hc hxy hr he hu hv
  have q : OuterEdge G F x y := ⟨hxy,he⟩
  obtain ⟨u,r,wu,hr⟩ := A.off_outer h M.abx q
  obtain ⟨v,s,wv,hs⟩ := B.off_outer h M.acy q.flip
  exact M.outer_open h hc q wu hr wv (by rw [Sym2.eq_swap]; exact hs)

include hinj L
theorem no_cross_ordinary (hcx : s(c, x) ∈ G.edgeSet) (hr : C.Tag s(c, x) k)
    (A : C.OrdinaryPair a b x) : False := by
  rcases A with A|⟨_,⟨i,hi⟩,hb⟩|⟨_,⟨i,hi⟩,ha⟩
  · exact M.no_cross_broad h hinj L hcx hr A
  · obtain ⟨_,hw⟩ := hi.tip
    exact M.no_cross_mark h hinj L hcx hr (.inl ⟨hw,hb⟩)
  · obtain ⟨_,hw⟩ := hi.tip
    exact M.no_cross_mark h hinj L hcx hr (.inr ⟨hw,ha⟩)

/-- All combinations of ordinary strong singles and fans, allowing
arbitrary chords and cross pairs and an ordinary spoke at bc. -/
theorem no_ordinary_pair (A : C.OrdinaryPair a b x) (B : C.OrdinaryPair a c y) : False := by
  have hc : C.NoCross b c x y := by
    intro r hr he l ht
    rw [mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl
    · exact M.no_cross_ordinary h hinj L he ht A
    · exact M.swap.no_cross_ordinary h hinj L he ht B
  have hn : C.PairClear b c x y := by
    intro r hr he l ht
    rw [mem_insert,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl
    · exact hc _ (by simp) he l ht
    · exact hc _ (by simp) he l ht
    · exact M.no_ordinary_chord h hc he ht A B
  rcases A with A|A
  · rcases B with B|B
    · exact M.no_broad_pair h hinj L A B
    have hn' : C.PairClear c b y x := by
      intro r hr
      rw [Sym2.eq_swap (a := y) (b := x)] at hr
      exact hn r (by simp at hr ⊢; tauto)
    exact M.swap.no_mark_pair_clear h hn' B (.inl A)
  exact M.no_mark_pair_clear h hn A B

end PairFrame
end Tuza.ColorPlan
