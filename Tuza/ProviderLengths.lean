import Tuza.SupplyDouble
import Tuza.WeakPartition

/-! # Shape of non-scarce providers with a long list -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable {d p q l m a : Sym2 V}



include h hi

theorem provider_shape (hw : C.Weak S) (hn : S ∉ C.scarceSites)
    (hd : C.Dispensable S T) (hl : ∃ e ∈ S, 2 ≤ (C.basicTriangles e).card) :
    ∃ e f g r, C.ThirdGrowth S e f g r := by
  obtain ⟨a,x,y,rfl,D⟩ := hw.ordered h
  obtain ⟨e,he,hl⟩ := hl
  have ha := D.long
  have hb := D.short
  have he' : 2 ≤ C.basicSize s(x,y) := by
    change 2 ≤ C.basicSize e at hl
    rw [tri,mem_insert,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl <;> first | omega | (rw [Sym2.eq_swap] at hl; omega)
  obtain ⟨ht,P,κ,hP,j,hj⟩ := hd
  have hm : C.basicSize s(a,x) < 2 := by
    by_contra! hm
    exact D.empty_full h hi hm ⟨_,_,hP.2 ⟨_,tip_edge _ _ _⟩⟩
  have hp : C.basicSize s(a,x) ≠ 0 := by
    intro hp
    obtain ⟨_,_,_,A,_⟩ := D.scarce_cases h hi hp
    exact hn (A.in_table h hw)
  have hg : C.basicSize s(a,y) = 0 := by
    by_contra hg
    obtain ⟨k,l,A⟩ := D.three h he' (by omega)
    obtain ⟨φ,hφ,hbase⟩ := dispense_bases h hi D.single (hP.2 j)
      (show C.Dispensable (tri a x y) (P j) by rw [hj]; exact ⟨ht,P,κ,hP,j,hj⟩)
    have impossible {f g k l} (B : C.ThreeLists (tri a x y) s(x,y) f g k l) :
        f = j.val := by
      by_contra hf
      have H := hbase ⟨_,B.first⟩ hf
      exact C.basic_not_base h B.single B.first B.left ((B.short_only h (.inr H)) ▸ H)
    exact A.fg ((impossible A).trans (impossible A.flip).symm)
  have ha' : tri a x y = tri y x a := by rw [tri_rotate,tri_swap x y a]
  have hs : {tri y x a} ∈ F := ha' ▸ D.single
  have hl' : 2 ≤ (C.basicTriangles s(y,x)).card := by rw [Sym2.eq_swap]; exact he'
  have hf' : (C.basicTriangles s(x,a)).card = 1 := by rw [Sym2.eq_swap]; change C.basicSize _ = 1; omega
  have hg' : C.basicTriangles s(y,a) = ∅ := by rw [Sym2.eq_swap]; exact card_eq_zero.mp hg
  obtain ⟨r,A⟩ := ThirdGrowth.of_lengths h hs hl' hf' hg' D.not_strong
  rw [← ha'] at A
  exact ⟨_,_,_,_,A⟩

end
end Tuza.ColorPlan.RegularIndex
