import Tuza.PairInput

/-! # Preselecting a usable base at a short demand (§5) -/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S E : Finset (Sym2 V)}
    {a b c x y u v z p : V} {r d k : Sym2 V} (h : IsOptimal (triangles G) F)
    (hinj : C.DistinctInputs)

include h hinj in
theorem select_base_pair (hs : {S} ∈ F) (he : s(p, x) ∈ S)
    (hb : Two (C.BaseKey s(p, x))) :
    ∃ u v d e r s, C.BaseOption p x u d r ∧ C.BaseOption p x v e s ∧ u ≠ v ∧ Apart d e := by
  obtain ⟨i,j,hi,hj,hne⟩ := hb
  obtain ⟨u,d,r,wu,hr⟩ := hi.option
  obtain ⟨v,e,s,wv,hz⟩ := hj.option
  have huv := wu.ne h wv hs he hr hz hne
  exact ⟨u,v,d,e,r,s,wu,wv,huv,wu.apart h wv hinj huv⟩

include h hinj in
theorem select_off_vertex (hs : {S} ∈ F) (he : s(p, x) ∈ S)
    (hb : Two (C.BaseKey s(p, x))) (y : V) :
    ∃ u d r, C.BaseOption p x u d r ∧ y ∉ d := by
  obtain ⟨u,v,d,e,r,s,wu,wv,_,hap⟩ := select_base_pair h hinj hs he hb
  by_cases hy : y ∈ d
  · exact ⟨v,e,s,wv,hap y hy⟩
  exact ⟨u,d,r,wu,hy⟩

include h hinj in
theorem select_off_vertex_tip (hs : {S} ∈ F) (he : s(p, x) ∈ S)
    (hb : Three (C.BaseKey s(p, x))) (y z : V) :
    ∃ u d r, C.BaseOption p x u d r ∧ y ∉ d ∧ u ≠ z := by
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := hb
  obtain ⟨u,d,r,wu,hr⟩ := hi.option
  obtain ⟨v,e,s,wv,hz⟩ := hj.option
  obtain ⟨w,f,t,ww,ht⟩ := hk.option
  have huv := wu.ne h wv hs he hr hz hij
  have huw := wu.ne h ww hs he hr ht hik
  have hvw := wv.ne h ww hs he hz ht hjk
  have hde := wu.apart h wv hinj huv
  have hdf := wu.apart h ww hinj huw
  have hef := wv.apart h ww hinj hvw
  by_cases hy : y ∈ d
  · by_cases hv : v = z
    · exact ⟨_,_,_,ww,hdf _ hy,hv ▸ hvw.symm⟩
    exact ⟨_,_,_,wv,hde _ hy,hv⟩
  by_cases hu : u = z
  · by_cases hye : y ∈ e
    · exact ⟨_,_,_,ww,hef _ hye,hu ▸ huw.symm⟩
    exact ⟨_,_,_,wv,hye,hu ▸ huv.symm⟩
  exact ⟨_,_,_,wu,hy,hu⟩

namespace PairFrame
variable (M : C.PairFrame E a b c x y)
include M h

theorem external_base (hp : p = a ∨ p = b) (W : C.BaseOption p x u d r)
    (hn : ∀ k, C.Tag r k → r ∈ G.edgeSet →
      r ∈ ({s(c, x),s(b, y),s(x, y)} : Finset (Sym2 V)) → C.BasicKey s(p, x) k) :
    u ∉ ({a,b,c,x,y} : Finset V) := by
  intro hu
  obtain ⟨f,hf,heq⟩ := W.data
  obtain ⟨k,hk⟩ := W.tag
  have he : s(p, x) ∈ tri a b x := by rcases hp with rfl|rfl <;> simp [book_sides]
  have ht : {s(p, x),f,r} ∈ triangles G := heq ▸ W.triangle
  have hed : r ∈ G.edgeSet := triangle_subset_edges G ht (by simp)
  have hm : r ∈ ({s(c, x),s(b, y),s(x, y)} : Finset (Sym2 V)) := by
    rcases W.ends_data heq with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact M.internal_pair h.feasible (by simp) hu hed hk
    exact M.internal_pair h.feasible (by simp; grind only) hu hed hk
  exact C.basic_not_base h M.abx he (hn k hk hed hm) ⟨f,d,r,hf,hk,W.red,ht⟩

include hinj in
/-- Choosing the input off the page that avoids bc suffices, whether
or not this book is the source. -/
theorem chord_selection (hb : Two (C.BaseKey s(b, x))) :
    ∃ u d r, C.BaseOption b x u d r ∧ ∃ i ∈ F \ C.B, s(b, c) ∈ support i ∧
      ∃ P ∈ i, s(b, c) ∉ P ∧ d ∉ P := by
  obtain ⟨i,hi,hwi,hn⟩ := M.bc
  have hiO := (mem_filter.mp hi).1
  obtain ⟨P,hP,hclear⟩ := (h.feasible.mono sdiff_subset).avoid_noncore hn i hiO
  have hw := disjoint_singleton_left.mp hclear
  obtain ⟨u,v,d,e,r,s,wu,wv,_,hap⟩ := select_base_pair h hinj M.abx (by simp [tri]) hb
  by_cases hm : d ∈ P
  · refine ⟨_,_,_,wv,i,hiO,hwi,P,hP,hw,fun he => ?_⟩
    obtain ⟨t,htd,hte⟩ := common_vertex_in_triangle
      ((h.feasible.valid _ (mem_sdiff.mp hiO).1).subset hP) hm he
    exact hap t htd hte
  exact ⟨_,_,_,wu,i,hiO,hwi,P,hP,hw,hm⟩

end PairFrame
end Tuza.ColorPlan
