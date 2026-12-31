import Tuza.PairBaseTrade

/-! # The chordless path with a medium single (§5)

Choose the two basic witnesses on the other single first. If the
unique short tip conflicts with its neighbor, the preselected base
provides a different tip. A reserve-strong neighbor allows a choice
using no base.
-/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y u v t w p q : V} {d r : Sym2 V}
    (M : C.PairFrame E a b c x y) (h : IsOptimal (triangles G) F)
    (hinj : C.DistinctInputs) (L : C.OmittedSet E) (hn : C.PairClear b c x y)

theorem MediumFirst.basic_neighbors (A : C.MediumFirst a b x) :
    ∃ u v, C.HasBasicTip a x u ∧ C.HasBasicTip b x v ∧ u ≠ v := by
  obtain ⟨u,hh⟩ := A.short
  obtain ⟨v,hv,hvu⟩ := A.long.avoid u
  exact ⟨u,v,(hh u).mpr rfl,hv,hvu.symm⟩

theorem AllPair.basic_or_reserve (A : C.AllPair a b x)
    (ho : IsOptimal (triangles G) F) (hs : {tri a b x} ∈ F) :
    (∃ u v, C.HasBasicTip a x u ∧ C.HasBasicTip b x v ∧ u ≠ v) ∨ C.ReservePair a b x := by
  rcases A.cases with A|A|A
  · exact A.imp_left fun hh => hh.basic_neighbors ho hs
  · exact .inl A.basic_neighbors
  obtain ⟨v,u,hv,hu,hvu⟩ := A.basic_neighbors
  exact .inl ⟨u,v,hu,hv,hvu.symm⟩

namespace PairFrame
include M h hn

/-- A reserve-strong left single against two fixed basic choices on
the right. There is just one mark to expose. -/
theorem reserve_basic_clear (A : C.ReservePair a b x)
    (wt : C.HasBasicTip a y t) (ww : C.HasBasicTip c y w) (htw : t ≠ w) : False := by
  rcases A with A|A
  · obtain ⟨u,v,r,s,wu,wv,huv,_⟩ := A.options h.feasible
    obtain ⟨z,e,wz,hzt⟩ : ∃ z e, C.OpenTip a x z e ∧ z ≠ t := by
      by_cases hh : u = t
      · exact ⟨v,s,wv,hh ▸ huv.symm⟩
      exact ⟨u,r,wu,hh⟩
    obtain ⟨_,hk⟩ := wz.classed
    obtain ⟨H,ho,hsub,hback,hfree⟩ := C.expose_tagged h hk
    obtain ⟨l,wl,hlz,_⟩ := A.long.avoid z z
    exact M.no_freed_path h hn ho hsub ⟨l,z,t,w,wl.freed_of_subset hback,⟨e,wz,hfree⟩,
      wt.freed_of_subset hback,ww.freed_of_subset hback,hlz,hzt,htw⟩
  obtain ⟨u,_,r,_,wu,_⟩ := A.options h.feasible
  obtain ⟨_,hk⟩ := wu.classed
  obtain ⟨H,ho,hsub,hback,hfree⟩ := C.expose_tagged h hk
  obtain ⟨v,wv,hvu,hvt⟩ := A.long.avoid u t
  exact M.no_freed_path h hn ho hsub ⟨u,v,t,w,⟨r,wu,hfree⟩,wv.freed_of_subset hback,
    wt.freed_of_subset hback,ww.freed_of_subset hback,hvu.symm,hvt,htw⟩

omit M h in
theorem reverse_clear : C.PairClear c b y x := by
  intro r hr
  rw [Sym2.eq_swap (a := y) (b := x)] at hr
  exact hn r (by simp at hr ⊢; tauto)

theorem basic_four (wu : C.HasBasicTip b x u) (wv : C.HasBasicTip a x v)
    (wt : C.HasBasicTip a y t) (ww : C.HasBasicTip c y w)
    (huv : u ≠ v) (hvt : v ≠ t) (htw : t ≠ w) : False :=
  M.no_freed_path h hn h sdiff_subset
    ⟨u,v,t,w,wu.freed,wv.freed,wt.freed,ww.freed,huv,hvt,htw⟩

include hinj L

theorem medium_clear (A : C.MediumFirst a b x ∨ C.MediumFirst b a x)
    (B : C.AllPair a c y) : False := by
  have hd := M.nodup
  simp at hd
  rcases B.basic_or_reserve h M.acy with ⟨t,w,wt,ww,htw⟩|B
  · rcases A with A|A
    · obtain ⟨z,hz⟩ := A.short
      have wz := (hz z).mpr rfl
      by_cases hzt : z = t
      · obtain ⟨u,d,r,W,hdy⟩ := select_off_vertex h hinj M.abx (tip_edge _ _ _) A.bases y
        have hut : u ≠ t := fun he => W.tip.not_basic h M.abx (tip_edge _ _ _)
          (by rw [he,← hzt]; exact wz)
        obtain ⟨v,wv,hvu⟩ := A.long.avoid u
        exact M.clear_base_trade h hinj L hn (.inr ⟨rfl,rfl⟩) W hdy wv wt ww hvu.symm
          (.inr hut) (.inl (by grind only)) htw
      obtain ⟨v,wv,hvz⟩ := A.long.avoid z
      exact M.basic_four h hn wv wz wt ww hvz hzt htw
    obtain ⟨z,hz⟩ := A.short
    have wz := (hz z).mpr rfl
    obtain ⟨v,wv,hvt⟩ := A.long.avoid t
    by_cases hzv : z = v
    · have hb : s(b, x) ∈ tri a b x := by simp [tri]
      obtain ⟨u,d,r,W,hdy⟩ := select_off_vertex h hinj M.abx hb A.bases y
      have huv : u ≠ v := fun he => W.tip.not_basic h M.abx hb (by rw [he,← hzv]; exact wz)
      exact M.clear_base_trade h hinj L hn (.inl ⟨rfl,rfl⟩) W hdy wv wt ww huv
        (.inl (by grind only)) (.inr hvt) htw
    exact M.basic_four h hn wz wv wt ww hzv hvt htw
  rcases A with A|A
  · obtain ⟨u,v,wu,wv,huv⟩ := A.basic_neighbors
    exact M.swap.reserve_basic_clear h (reverse_clear hn) B wu wv huv
  obtain ⟨v,u,wv,wu,hvu⟩ := A.basic_neighbors
  exact M.swap.reserve_basic_clear h (reverse_clear hn) B wu wv hvu.symm

theorem no_all_clear (A : C.AllPair a b x) (B : C.AllPair a c y) : False := by
  rcases A.cases with A'|A'
  · rcases B.cases with B'|B'
    · exact M.no_nonbase_pair h hinj L A' B'
    exact M.swap.medium_clear h hinj L (reverse_clear hn) B' A
  exact M.medium_clear h hinj L hn A' B

end PairFrame
end Tuza.ColorPlan
