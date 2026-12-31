import Tuza.PairFan
import Tuza.SingleMark

/-! # Restrictions forced by a loose cross pair (§5)

At bx the tip c uses the ordinary spoke bc. Thus ax cannot have a
base contact. If both basic lists have at least two tips, their only
possible form before considering reserves is an identical pair.
-/

namespace Tuza.ColorPlan.PairFrame
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {E : Finset (Sym2 V)} {a b c x y u v t : V} {k l : Sym2 V}
    (M : C.PairFrame E a b c x y) (h : IsOptimal (triangles G) F)
    (hinj : C.DistinctInputs) (L : C.OmittedSet E)
    (hcx : s(c, x) ∈ G.edgeSet) (hr : C.Tag s(c, x) k)
    (hbx : Two (C.HasBasicTip b x)) (hax : Two (C.HasBasicTip a x))

include M h hinj L hcx hr in
theorem cross_no_base : ¬ C.BaseKey s(a, x) l := by
  intro hb
  obtain ⟨ha,hb'⟩ := M.cross_tips h hinj L hcx hr
  have hd := M.nodup
  simp at hd
  have hne : s(a, x) ≠ s(b, x) := by rw [ne_eq,Sym2.eq_iff]; grind only
  have ht : {s(b, x),s(b, c),s(c, x)} ∈ triangles G := by
    rw [Sym2.eq_swap (a := c) (b := x),← book_sides]
    exact hb'.1
  have heq : l = s(c, x) := by
    obtain ⟨_,_,_,hcall,htag,hred,hu⟩ := hb
    obtain ⟨_,_,_,hsp⟩ := M.bc
    exact C.base_spoke_class h M.abx (tip_edge _ _ _) (by simp [tri]) hne
      hu ht rfl rfl hcall hred htag (.inl ⟨ha.2.1,rfl⟩) M.bc_occupied hsp
  exact C.basic_not_base h M.abx (tip_edge _ _ _) ha.basic (heq ▸ hb)

include M h hinj L hcx hr hbx hax in
theorem cross_lists :
    ∃ t, t ≠ c ∧ (∀ v, C.HasBasicTip a x v ↔ v = c ∨ v = t) ∧
      (∀ v, C.HasBasicTip b x v ↔ v = c ∨ v = t) := by
  obtain ⟨ha,hb⟩ := M.cross_tips h hinj L hcx hr
  obtain ⟨u,hu,huc⟩ := hbx.avoid c
  obtain ⟨v,hv,hvc⟩ := hax.avoid c
  have same {i j} (hi : C.HasBasicTip b x i) (hj : C.HasBasicTip a x j)
      (hic : i ≠ c) (hjc : j ≠ c) : i = j :=
    by_contra fun hn => M.cross_choices h hinj L hcx hr hbx hax hi hj hic hjc hn
  obtain rfl := same hu hv huc hvc
  refine ⟨u,huc,fun z => ⟨fun hz => or_iff_not_imp_left.mpr
    (fun hn => (same hu hz huc hn).symm),?_⟩,fun z => ⟨fun hz => or_iff_not_imp_left.mpr
      (fun hn => same hz hv hn huc),?_⟩⟩
  · rintro (rfl|rfl)
    · exact ⟨_,ha⟩
    · exact hv
  · rintro (rfl|rfl)
    · exact ⟨_,hb⟩
    · exact hu

end Tuza.ColorPlan.PairFrame
