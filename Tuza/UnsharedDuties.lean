import Tuza.UnsharedThreshold

/-! # On heads, only exterior bases and regular or delegated basic contacts can be fixed tests -/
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

open Credits (halfPow bit)
variable (Q : X.Orders)
    {b : Bool} {w : JointDraw V} {s : Draw (ContactIndex V)} {p : Sym2 V}

def extraLong (C : ColorPlan G F) (f : Sym2 V) (coin : Bool) :=
  if coin then C.exteriorBases f else C.fullTriangles f \ C.basicTriangles f

def reservedLong (i : Fin (singleCount F)) (f : Sym2 V) (w : JointDraw V) (coin : Bool) :=
  (C.basicTriangles f).filter fun T => ¬ C.Dispensable (X.entry i) T ∧
    ((X.ToRegular i T ∧ ¬ X.fulfills i T Q coin) ∨
      (¬X.ToRegular i T ∧ coin = true ∧ X.Delegates D (L w) i T))

set_option maxHeartbeats 400000 in
theorem fixed_reserved : X.fixedLong D L Q i f w b ⊆
      extraLong C f b ∪ X.reservedLong D L Q i f w b := by
  intro T hT'
  obtain ⟨ht,hs,hd,⟨p,r,hp,hr,hm,rfl⟩,s,hL⟩ := mem_filter.mp hT'
  by_cases hb : {f,p,r} ∈ C.basicTriangles f
  case pos =>
    refine mem_union_right _ (mem_filter.mpr ⟨hb,hd,?_⟩)
    by_cases hR : X.ToRegular i {f,p,r}
    · exact .inl ⟨hR,fun hF => hL ⟨hb,hF,fun h => (h hR).elim⟩⟩
    have hn : X.Near D i {f,p,r} := by_contra fun hn =>
      hs (mem_filter.mpr ⟨hb,hR,hn,hd⟩)
    have hh : ¬ (b = false ∨ ¬X.Delegates D (L w) i {f,p,r}) := by
      intro h
      exact hL ⟨hb,fun z e l k H => False.elim (hR ⟨_,_,_,_,H⟩),
        fun _ => by rw [ite_eq_left hn];exact h⟩
    exact .inr ⟨hR,Bool.eq_true_of_not_eq_false (not_or.mp hh).1,
      by_contra (not_or.mp hh).2⟩
  apply mem_union_left
  cases b
  · exact mem_sdiff.mpr ⟨ht,hb⟩
  have ho := hm.resolve_right fun hx => (by decide : true ≠ false) hx.1
  have hT := (C.mem_fullTriangles.mp ht).1
  have hp' : p ∈ bases (F \ C.B) := by_contra fun hn =>
    hb (C.mem_basicTriangles.mpr ⟨hT,p,mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1,hn⟩,r,ho,rfl⟩)
  obtain ⟨j,hj,hpj⟩ := mem_biUnion.mp hp'
  have hrel := C.released_base hj hp hpj
  obtain ⟨d,hd,_⟩ := C.input _ hrel
  exact mem_exteriorBases.mpr ⟨C.mem_baseTriangles.mpr
    ⟨hT,p,d,r,⟨_,hrel,hpj,hd⟩,hr,rfl⟩,r,by simp,ho⟩

theorem reserved_floor (i : Fin (singleCount F)) (f : Sym2 V) (b : Bool) :
    halfPow (extraLong C f b).card *
      (𝔼 w, halfPow (X.reservedLong D L Q i f w b).card) ≤ X.retained D L Q i f b := by
  rw [mul_expect]
  refine expect_le_expect fun w _ => ?_
  rw [← Credits.halfPow_add]
  exact Credits.halfPow_anti ((card_le_card (X.fixed_reserved D L Q)).trans (card_union_le _ _))

end
end Tuza.ColorPlan.RegularIndex
