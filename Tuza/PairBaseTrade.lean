import Tuza.PairSelect
import Tuza.PairFour

/-! # Using a selected base contact on the four-demand path -/

namespace Tuza.ColorPlan.PairFrame
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y u v t w p q : V} {d r : Sym2 V}
    (M : C.PairFrame E a b c x y) (h : IsOptimal (triangles G) F)
    (hinj : C.DistinctInputs) (L : C.OmittedSet E)
include M h hinj L

theorem base_trade (hpq : (p = b ∧ q = a) ∨ (p = a ∧ q = b))
    (W : C.BaseOption p x u d r) (hdy : y ∉ d)
    (wv : C.HasBasicTip q x v) (wt : C.HasBasicTip a y t)
    (ww : (w ∉ ({a,b,c,x,y} : Finset V) ∧ C.HasBasicTip c y w) ∨
      (w = x ∧ C.BasicKey s(c, y) s(c, x)))
    (hu : u ∉ ({a,b,c,x,y} : Finset V)) (hv : v ∉ ({a,b,c,x,y} : Finset V))
    (ht : t ∉ ({a,b,c,x,y} : Finset V))
    (huv : u ≠ v) (hut : p ≠ a ∨ u ≠ t) (hvt : q ≠ a ∨ v ≠ t) (htw : t ≠ w) :
    False := by
  have hp : p = a ∨ p = b := by grind only
  have hq : q = a ∨ q = b := by grind only
  have he : s(p, x) ∈ tri a b x := by rcases hp with rfl|rfl <;> simp [book_sides]
  obtain ⟨H,U,f,ho,hsub,hback,R,hi,hfi,heq⟩ := W.open_source h M.abx he
  have prep {i j z : V} (hz : z ∉ ({a,b,c,x,y} : Finset V)) (wz : C.HasBasicTip i j z)
      (he : s(i, j) ∈ tri a b x ∪ tri a c y) :
      AtDemand G H (pairGroups a b c x y) i j z := by
    obtain ⟨_,hw,hfree⟩ := wz.freed_of_subset hback
    exact hw.ready ho.feasible hsub (M.pair_deleted hsub).1 removed_within hz
      (by rw [removed_support]; exact he) hfree
  have h₁ := prep hv wv (by rcases hq with rfl|rfl <;> simp [book_sides])
  have h₂ := prep ht wt (by simp [book_sides])
  have h₃ : AtDemand G H (pairGroups a b c x y) c y w := by
    rcases ww with ⟨hw,wh⟩|⟨hw,wh⟩
    · exact prep hw wh (by simp [tri])
    rw [hw]
    exact M.freed_cyx ho.feasible hsub hback wh
  obtain ⟨hd,hprep⟩ := M.prepare_four hpq hu hv ht (ww.imp And.left And.left)
    h₁ h₂ h₃ huv hut hvt htw
  obtain ⟨ha,hb,hx⟩ := M.input_left h.feasible hp W
  refine M.four_score ho hsub R (by rw [removed_support]; exact mem_union_left _ he)
    hd (fun hh => hb (by rw [hh]; simp)) hprep ?_
  intro hdq
  apply M.input_c_source h hinj L hp W hi hfi R.closing heq
  simp only [biUnion_insert,singleton_biUnion,id_eq,mem_union] at hdq
  have miss {i j z : V} (hi : i ∉ d) (hj : j ∉ d) : d ∉ tri i j z := by
    rw [tri_edges,mem_insert,mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl) <;> simp at hi hj
  have hq' : q ∉ d := by rcases hq with rfl|rfl <;> assumption
  exact by_contra fun hc => miss hc hdy (hdq.resolve_right (not_or.mpr ⟨miss ha hdy,miss hq' hx⟩))

/-- For the chordless case each basic witness and the base witness
are automatically external. -/
theorem clear_base_trade (hn : C.PairClear b c x y)
    (hpq : (p = b ∧ q = a) ∨ (p = a ∧ q = b))
    (W : C.BaseOption p x u d r) (hdy : y ∉ d)
    (wv : C.HasBasicTip q x v) (wt : C.HasBasicTip a y t) (ww : C.HasBasicTip c y w)
    (huv : u ≠ v) (hut : p ≠ a ∨ u ≠ t) (hvt : q ≠ a ∨ v ≠ t) (htw : t ≠ w) :
    False := by
  have hq : q = a ∨ q = b := by grind only
  have out {i j z : V} (wz : C.HasBasicTip i j z) (he : s(i, j) ∈ tri a b x ∪ tri a c y) :
      z ∉ ({a,b,c,x,y} : Finset V) := by
    obtain ⟨_,hh⟩ := wz
    exact M.external_tip h.feasible hn he hh.openTip
  have hu := M.external_base h (by grind only) W
    (fun k hk he hm => False.elim (hn _ hm he k hk))
  exact M.base_trade h hinj L hpq W hdy wv wt (.inl ⟨out ww (by simp [tri]),ww⟩) hu
    (out wv (by rcases hq with rfl|rfl <;> simp [book_sides])) (out wt (by simp [book_sides]))
    huv hut hvt htw

end Tuza.ColorPlan.PairFrame
