import Tuza.PairMediumClear

/-! # A medium single and a loose cross pair (§5)

The base contact must be at bx. Avoid y with its input. In case
the long list has just two tips, use the third base choice to
avoid its other tip as well as making the input restriction.
-/

namespace Tuza.ColorPlan.PairFrame
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y u v t : V} {d r k : Sym2 V}
    (M : C.PairFrame E a b c x y) (h : IsOptimal (triangles G) F)
    (hinj : C.DistinctInputs) (L : C.OmittedSet E)
    (hcx : s(c, x) ∈ G.edgeSet) (hr : C.Tag s(c, x) k)
include M h hinj L hcx hr

theorem cross_base_trade (W : C.BaseOption b x u d r) (hdy : y ∉ d)
    (wv : C.HasBasicTip a x v) (hvc : v ≠ c) (huv : u ≠ v) : False := by
  obtain ⟨hw,hlong⟩ := M.right_fan h hinj L hcx hr
  have hd := M.nodup
  simp at hd
  have hu : u ∉ ({a,b,c,x,y} : Finset V) := by
    refine M.external_base h (.inr rfl) W ?_
    intro l hl he hm
    rw [mem_insert,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · have hkey := (M.cross_tips h hinj L hcx hr).2.basic
      rw [← C.tag_exterior hkey.1 hl]
      exact hkey
    · exact False.elim (M.no_second_cross h hinj L hcx hr he l hl)
    have hxy := (M.xy_partner hw).1
    exact False.elim (C.tag_out h.feasible hl (mem_sdiff.mp hxy).1)
  have hv : v ∉ ({a,b,c,x,y} : Finset V) := by
    obtain ⟨_,kv⟩ := wv
    intro hm
    rcases M.sole_cross h hinj L hcx hr (by simp [book_sides]) kv.openTip hm with hh|hh
    · exact hvc hh.1
    have := hh.2
    rw [Sym2.mem_iff] at this
    grind only
  obtain ⟨t,wt,htv,htx⟩ := hlong.avoid v x
  have ht : t ∉ ({a,b,c,x,y} : Finset V) := by
    obtain ⟨_,kt⟩ := wt
    intro hm
    rcases M.sole_cross h hinj L hcx hr (by simp [book_sides]) kt.openTip hm with hh|hh
    · have := hh.2
      rw [Sym2.mem_iff] at this
      grind only
    exact htx hh.1
  exact M.base_trade h hinj L (.inl ⟨rfl,rfl⟩) W hdy wv wt (.inr ⟨rfl,hw⟩)
    hu hv ht huv (.inl (by grind only)) (.inr htv.symm) htx

theorem no_cross_all (A : C.AllPair a b x) : False := by
  rcases A.cases with A|A|A
  · exact M.no_cross_nonbase h hinj L hcx hr A
  · obtain ⟨_,_,hb,_⟩ := A.bases
    exact M.cross_no_base h hinj L hcx hr hb
  have hb : s(b, x) ∈ tri a b x := by simp [tri]
  rcases A.large with hlong|hbases
  · obtain ⟨u,d,r,W,hdy⟩ := select_off_vertex h hinj M.abx hb A.bases y
    obtain ⟨v,wv,hvc,hvu⟩ := hlong.avoid c u
    exact M.cross_base_trade h hinj L hcx hr W hdy wv hvc hvu.symm
  obtain ⟨v,wv,hvc⟩ := A.long.avoid c
  obtain ⟨u,d,r,W,hdy,huv⟩ := select_off_vertex_tip h hinj M.abx hb hbases y v
  exact M.cross_base_trade h hinj L hcx hr W hdy wv hvc huv

end Tuza.ColorPlan.PairFrame
