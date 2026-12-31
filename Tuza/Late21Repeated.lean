import Tuza.Late21Team

/-! # Grouped G/Z sites with the main correction, without residual requests -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open Tuza.Requests (act buy mem_buy Gpayment Gsecond twoRed)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {e f g r t k l p q : Sym2 V}
    {a x y u v w z : V} {K : C.BlockKit} {b : Bool} {c : V → Bool} {σ : C.B → Fin 3}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


namespace LatePair

variable {E : Finset (Edges V)}

include h in
theorem outside (A : C.LatePair S e r) : S ∉ C.scarceSites := by
  have aux {a x y u : V} (hs : {tri a x y} ∈ F)
      (hx : C.basicTips a x = {u}) (hy : C.basicTips a y = {u}) :
      tri a x y ∉ C.scarceSites := by
    intro ht
    have hn := (tri_distinct ((h.feasible.valid _ hs).subset (mem_singleton_self _))).2.1
    have hh := (mem_filter.mp ht).2.2 s(a,x) (by simp [tri]) s(a,y) (tip_edge _ _ _)
      (by rw [ne_eq,Sym2.eq_iff]; grind only)
    rw [←card_eq_zero,←card_eq_zero,←C.card_basicTips,←C.card_basicTips,hx,hy] at hh
    simp at hh
  cases A with
  | grows G => exact aux G.one.single (G.first_tips h) (G.second_tips h)
  | fan Z => exact aux Z.single Z.lengths.first Z.lengths.second

include h hi in
theorem repeated_team [Nonempty V] (X : C.RegularIndex) (P : X.Plans) (K : C.BlockKit)
    (L : C.KLabels X.shortMembers) (e r : Edges V → Sym2 V)
    (H : ∀ S ∈ E, C.LatePair S (e S) (r S)) :
    X.LocalPageTeam P K (X.mainGroup ∪ repeatedSet r E) (X.selectedRule L)
      (169/2 * X.fanMembers.card +
        (86 * C.scarceSites.card + 14 * C.release.card + 86 * X.shortMembers.card) +
        86 * (repeatedSet r E).card)
      19 (X.fanMembers.card +
        (packingNumber G + 3/2 * (repeatedSet r E).card + 2 * X.shortMembers.card)) := by
  have hh := (pay_repeated h hi e r H).closed
  have hd : Disjoint (repeatedSet r E) C.scarceSites :=
    disjoint_left.mpr fun _ hs => (H _ (mem_filter.mp hs).1).outside h
  simpa only [Fintype.card_empty,Nat.cast_zero,mul_zero,add_zero] using
    X.settle21 h hi P K (fun j : Empty => j.elim) hh hd
      (fun T hT => False.elim (notMem_empty _ hT)) L

end LatePair
end
end Tuza.ColorPlan
