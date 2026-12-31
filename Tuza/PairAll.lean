import Tuza.PairMediumCross
import Tuza.PairMediumChord

/-! # Two omissions and an ordinary spoke for every single type (§5) -/

namespace Tuza.ColorPlan.PairFrame
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y : V} {k : Sym2 V}
    (M : C.PairFrame E a b c x y) (h : IsOptimal (triangles G) F)
    (hinj : C.DistinctInputs) (L : C.OmittedSet E)
include M h hinj

theorem no_all_chord (A : C.AllPair a b x) (B : C.AllPair a c y)
    (hc : C.NoCross b c x y) (hxy : s(x, y) ∈ G.edgeSet) (hk : C.Tag s(x, y) k) : False := by
  rcases A.end_or_base h M.abx hxy with ⟨u,r,wu,hr,hrk⟩|⟨q,hb,h2⟩
  · rcases B.end_or_base h M.acy (show s(y, x) ∈ G.edgeSet by rw [Sym2.eq_swap]; exact hxy)
      with ⟨v,s,wv,hs,hsk⟩|⟨q,hb,h2⟩
    · rw [Sym2.eq_swap (a := y) (b := x)] at hs hsk
      have hrs := M.end_blocks h hc wu wv hrk
      obtain ⟨_,hru⟩ := wu.classed
      obtain ⟨_,hsv⟩ := wv.classed
      obtain ⟨H,ho,hsub,_,hu,hv,hk'⟩ := C.expose_separate_three h hru hsv hk hrs hrk hsk
      exact M.chord_open h hc ho hsub hxy hk' wu hr hu wv hs hv
    have hc' : C.NoCross c b y x := by
      intro e he
      exact hc e (by simp at he ⊢; grind only)
    exact M.swap.chord_base h hinj hc' q hb h2
  exact M.chord_base h hinj hc q hb h2

include L in
/-- Lemma 5.1, second configuration, with a spoke at bc. -/
theorem no_all_pair (A : C.AllPair a b x) (B : C.AllPair a c y) : False := by
  have hc : C.NoCross b c x y := by
    intro r hr he l ht
    rw [mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl
    · exact M.no_cross_all h hinj L he ht A
    · exact M.swap.no_cross_all h hinj L he ht B
  have hn : C.PairClear b c x y := by
    intro r hr he l ht
    rw [mem_insert,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl
    · exact hc _ (by simp) he l ht
    · exact hc _ (by simp) he l ht
    · exact M.no_all_chord h hinj A B hc he ht
  exact M.no_all_clear h hinj L hn A B

end Tuza.ColorPlan.PairFrame
