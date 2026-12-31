import Tuza.BaseFiltering

/-! # Lower bounds for the short list after filtering -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z : V} (M : C.ThreeFrame E a b c x y z)
    (h : IsOptimal (triangles G) F) (hn : C.NoChords x y z)
variable {p q p' q' p'' q'' : V → Prop} {R T J : Finset (Sym2 V)} {r s : Sym2 V}
    {u v : V} {i : PageGroup (Sym2 V)}
variable {d d' f k l : Sym2 V} {hinj : C.DistinctInputs}

variable (hs : {tri a b x} ∈ F) (A : C.MediumFirst a b x)
    (hi : C.DistinctInputs) (hc : R.card ≤ 1) (sep : C.OffBase R a x)

include h hs A sep in
theorem MediumFirst.three_allowed (hk : Two (C.AllowedKey R a x)) :
    Three (C.ShortOption R a x) := by
  obtain ⟨t,ht⟩ := A.short
  have hw := (ht t).mpr rfl
  obtain ⟨k,l,hk,hl,hkl⟩ := hk
  obtain ⟨u,hu,d,r,w,hr⟩ := hk.use sep
  obtain ⟨v,hv,d',s,w',hs'⟩ := hl.use sep
  exact ⟨t,u,v,.inl hw,.inr hu,.inr hv,
    fun heq => w.tip.not_basic h hs (tip_edge _ _ _) (heq ▸ hw),
    fun heq => w'.tip.not_basic h hs (tip_edge _ _ _) (heq ▸ hw),
    w.ne h w' hs (tip_edge _ _ _) hr hs' hkl⟩

include h hs A in
theorem MediumFirst.three_short : Three (C.ShortOption ∅ a x) := by
  have hall (k) (hk : C.BaseKey s(a,x) k) : C.AllowedKey ∅ a x k := by
    obtain ⟨_,_,_,hw,hr⟩ := hk.option
    exact hw.allow hr (by simp)
  obtain ⟨k,l,hk,hl,hne⟩ := A.bases
  exact A.three_allowed h hs (by intro u d r w; simp) ⟨k,l,hall _ hk,hall _ hl,hne⟩

include h hs A hi hc sep in
theorem MediumFirst.sizes : Two (C.ShortOption R a x) ∧
    (Three (C.ShortOption R a x) ∨ Three (C.HasBasicTip b x)) := by
  obtain ⟨t,ht⟩ := A.short
  have hw := (ht t).mpr rfl
  obtain ⟨_,hk⟩ := A.bases.allowed h hi hc
  obtain ⟨u,hu,_,_,w,_⟩ := hk.use sep
  refine ⟨⟨t,u,.inl hw,.inr hu,fun heq => w.tip.not_basic h hs (tip_edge _ _ _) (heq ▸ hw)⟩,?_⟩
  rcases A.large with hl|hb
  · exact .inr hl
  · exact .inl (A.three_allowed h hs sep (hb.allowed h hi hc))

end Tuza.ColorPlan
