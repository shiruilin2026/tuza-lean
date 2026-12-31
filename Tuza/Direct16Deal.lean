import Tuza.Direct15Groups
import Tuza.Direct17Individual
import Tuza.Direct16Short

/-! ## §22. Pairing the actual active ends of each individual contact -/
namespace Tuza.ColorPlan.RegularIndex.Direct22
open Finset Sym2 FullCut Tuza.Requests Tickets
open Draft14 (Coin)
open MultipleRow (Head16 chance16 trigger16 billed16 heads16 total16 price16 triggered16)
open Credits (bit)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T R W : Edges V}
    {f g m a p e l r : Sym2 V} {X : C.RegularIndex}
    {i : Fin (singleCount F)} {K : C.BlockKit}


open Draft14 Draft14.Direct20 Draft19
namespace Groups
open Credits.Priority (key)
open Tuza.Requests (Offer)
variable {o o' : Offer} {q : ℚ} {t d k u l' n : Sym2 V}
    {i' : Fin (singleCount F)} {w : JointDraw V} {s : Coin V}
    {E : Finset (Fin (singleCount F))} {N : Edges V → Tuza.Requests.Neighbor}
    {W₀ : Wire X} {long : Fin (singleCount F) → Edges V → Prop}
    {v₀ : JointDraw V → Supply F}



open MultipleRow


theorem deal (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    {A : Port X i T} {B : Port X i' T} (hl : i ∈ late X) (hl' : i' ∈ late X)
    (J : C.PriorityJoin (X.entry i) (X.entry i') f g r) (he : T = {f,g,r})
    (ha : A.active) (hb : B.active) : Deal A B := by
  have he' := he.trans (insert_comm _ _ _)
  by_cases ha16 : A.is16
  · exact deal16 h hi hl hl' J he ha16 hb
  by_cases hb16 : B.is16
  · exact (deal16 h hi hl' hl J.flip he' hb16 ha).swap
  by_cases ha15 : A.is15
  · exact deal15 h hi hl hl' J he ha15 hb hb16
  by_cases hb15 : B.is15
  · exact (deal15 h hi hl' hl J.flip he' hb15 ha ha16).swap
  by_cases ha17 : A.is17
  · exact deal17 h hi hl hl' J he ha17 hb hb15 hb16
  by_cases hb17 : B.is17
  · exact (deal17 h hi hl' hl J.flip he' hb17 ha ha15 ha16).swap
  exact deal21 h hi hl hl' J he ha hb ha15 ha16 ha17 hb15 hb16 hb17

theorem closed_legal (A : Port X i T) (ha : ¬A.active) : A.legal blank := by
  cases A with
  | closed => rfl
  | _ => exact False.elim (ha trivial)

/-- An empty external move still pays the regular order when one is needed. -/
theorem Port.blank_legal (_h : IsOptimal (triangles G) F) (_hi : C.DistinctInputs)
    (A : Port X i T) : A.legal blank := by
  cases A with
  | closed => rfl
  | quote o _ _ =>
    have hz : chance16 (blank (V := V)).gate = 0 := MultipleRow.noGate16 (fun _ _ => id)
    change blank.quote X i T o
    rw [Move.quote,hz]
    have hc : 4 ≤ o.price := by cases o <;> norm_num [Offer.price,Offer.units]
    apply le_trans _ hc
    unfold designationFee
    split <;> norm_num [blank]
  | ask A _ _ =>
    change blank.ask A T
    unfold Move.ask
    exact MultipleRow.Offer16.ordered (by norm_num [blank]) (fun _ _ => id)
  | intake | spare => exact .inr ⟨rfl,fun _ _ => id⟩
  | special _ _ q H _ =>
    change blank.exceptional X i T q
    refine .inr ⟨?_,fun _ _ => id⟩
    split <;> simp [blank,H.nonneg]
  | giant =>
    refine .inr ⟨rfl,?_⟩
    intro _ _ _ _ _ _ _ _ hh
    exact False.elim hh
  | double =>
    refine ⟨rfl,.inr ?_⟩
    intro _ _ hh
    exact False.elim hh

end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22

