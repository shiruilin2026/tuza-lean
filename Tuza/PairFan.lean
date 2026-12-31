import Tuza.PairCrossPack
import Tuza.PairBasic
import Tuza.AllChords

/-! # Two omissions with basic lists including fans, for arbitrary cross pairs -/
namespace Tuza.ColorPlan.PairFrame
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {E : Finset (Sym2 V)} {a b c x y : V} {k : Sym2 V}
    (M : C.PairFrame E a b c x y)

include M
theorem swap : C.PairFrame E a c b y x := by
  have hd := M.nodup
  simp at hd
  refine ⟨by rw [tri_swap_last]; exact M.abc,M.acy,M.abx,M.ac,M.ab,?_,?_⟩
  · rw [Sym2.eq_swap]
    exact M.bc
  · simp
    grind only

variable (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs) (L : C.OmittedSet E)
    (hcx : s(c, x) ∈ G.edgeSet) (hr : C.Tag s(c, x) k)

include h hinj L hcx hr

/-- Both left lists have tip c. Its partner at bx is the spoke bc. -/
theorem cross_tips :
    C.BasicTipKey a x c s(c, x) ∧ C.BasicTipKey b x c s(c, x) := by
  have hext := (M.right_fan h hinj L hcx hr).1.1
  have hbc : s(b, c) ∈ occupied (F \ C.B) \ bases (F \ C.B) := by
    refine mem_sdiff.mpr ⟨M.bc_occupied,?_⟩
    intro hm
    obtain ⟨i,hi,hei⟩ := mem_biUnion.mp hm
    obtain ⟨_,_,_,hn⟩ := M.bc
    exact hn (mem_biUnion.mpr ⟨_,(mem_filter.mp hi).1,hei⟩)
  have hS := (h.feasible.valid _ M.abx).subset (mem_singleton_self _)
  have at_tip {u : V} (hu : s(u, x) ∈ tri a b x) (hv : s(u, c) ∈ tri a b c)
      (hp : s(u, c) ∈ occupied (F \ C.B) \ bases (F \ C.B)) :
      C.BasicTipKey u x c s(c, x) := by
    have huc : G.Adj u c := triangle_subset_edges G M.abc hv
    have hxc : G.Adj x c := (show G.Adj c x from hcx).symm
    exact ⟨triangle_mem G (triangle_subset_edges G hS hu) hxc huc.symm,hext,_,hp,
      by rw [book_sides,Sym2.eq_swap (a := x) (b := c)]⟩
  exact ⟨at_tip (tip_edge _ _ _) (tip_edge _ _ _)
    (C.single_nonbase h.feasible M.acy (by simp [tri])),at_tip (by simp [tri]) (by simp [tri]) hbc⟩

/-- No fan on abx is possible since its short demand must be able
to avoid c while cx is exterior. -/
theorem no_cross_basic (A : C.BasicPair a b x) : False := by
  obtain ⟨ha,hb⟩ := M.cross_tips h hinj L hcx hr
  obtain ⟨hax,hbx,_⟩ := A.ends h M.abx
  have q : OuterEdge G F x c := OuterEdge.flip (show OuterEdge G F c x from ⟨hcx,ha.2.1⟩)
  have avoid {u v : V} (hw : C.AvoidsExtra u x) (ht : C.HasBasicTip u x c)
      (fixed : FixedTip (C.HasBasicTip u x) v) : False := by
    obtain ⟨z,hz,hn⟩ := hw c
    have heq := ((fixed z).mp hz).trans ((fixed c).mp ht).symm
    exact (hn.resolve_left (not_not.mpr heq)) (heq.symm ▸ q)
  rcases A with ⟨pa,pb,hthree⟩|⟨_,fixed,_⟩|⟨_,fixed,_⟩
  · exact M.no_pair_cross h hinj L hcx hr pb pa hthree.symm
  · exact avoid hax ⟨_,ha⟩ fixed
  · exact avoid hbx ⟨_,hb⟩ fixed

omit hcx hr in
/-- The complete two-omission exclusion for basic list pairs, allowing
fans on either side and arbitrary chords and cross pairs. -/
theorem no_basic_pair (A : C.BasicPair a b x) (B : C.BasicPair a c y) : False := by
  have hn : C.NoCross b c x y := by
    intro r hm he l ht
    rw [mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl
    · exact M.no_cross_basic h hinj L he ht A
    · exact M.swap.no_cross_basic h hinj L he ht B
  have hL := (A.lists h M.abx).swap
  have hR := B.lists h M.acy
  have hba : s(b, a) ∈ E := by rw [Sym2.eq_swap]; exact M.ab
  exact M.no_pair_lists h hn hL.lists hR.lists
    (hL.adjacent hR L hba M.ac (tri_distinct M.abc).2.1)
    (A.ends h M.abx).second (B.ends h M.acy).second

end Tuza.ColorPlan.PairFrame
