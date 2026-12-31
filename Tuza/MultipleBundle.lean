import Tuza.MultipleHome

/-! # Combining actual heads offers without treating separate draw costs as independent -/
namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {o u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open FullCut
variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
  {U : Bool → Edges V → Prop} {P Q : ℚ} {N M : ℕ}


namespace RegularIndex
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) {i : Fin (singleCount F)} {E : Finset (Edges V)}


def headSet (E : Finset (Edges V)) (coin : Bool) (T : Edges V) := coin = true ∧ T ∈ E

def AllowedHeads (i : Fin (singleCount F)) (E : Finset (Edges V)) :=
  ∀ T ∈ E, X.Cleared ∅ i T

def headCost (i : Fin (singleCount F)) (E : Finset (Edges V)) :=
  ∑ T ∈ E, X.headRate D L i T

theorem head_bound (hp : ∀ T ∈ E, X.OpenHalf D L i T) :
    X.headCost D L i E ≤ 9 * E.card := by
  have hh := sum_le_sum (s := E) (fun T ht => X.head_half D L (hp T ht))
  simpa [headCost,mul_comm] using hh

include h hinj in
theorem set_bill (ha : ∀ T ∈ E, SinglePartner F (X.entry i) T ∧
    ∃ e ∈ X.entry i, T ∈ C.basicTriangles e) (hc : X.AllowedHeads i E) :
    X.PartialBill K P D L i (headSet E) (↑(X.headCost D L i E) : ℝ) := by
  induction E using Finset.induction_on with
  | empty =>
    have heq : headSet (∅ : Finset (Edges V)) = fun _ _ => False := by
      funext b T; simp [headSet]
    rw [heq]
    simpa [headCost] using X.empty_bill K P D L i
  | @insert T E ht ih =>
    obtain ⟨hp,e,he,ht'⟩ := ha _ (mem_insert_self _ _)
    have hA := X.head_estimate h hinj K P D L ht' he hp (hc _ (mem_insert_self _ _))
      (show (X.headRate D L i T : ℝ) ≤ _ from le_rfl)
    have hB := ih (fun U hu => ha _ (mem_insert_of_mem hu))
        (fun U hu => hc _ (mem_insert_of_mem hu))
    have hv := X.join_bill K P D L hA hB
    have heq : headSet (insert T E) = fun b U => (b = true ∧ U = T) ∨ headSet E b U := by
      funext b U
      exact propext (by simp only [headSet,mem_insert,and_or_left])
    rw [heq,headCost,sum_insert ht,Rat.cast_add]
    exact hv

theorem finish_set {S : Edges V} {T : Finset (Edges V)} {q : ℚ} (he : X.entry i = S)
    (H : K.DuoPlan S (headSet T) q)
    (B : X.PartialBill K P D L i (headSet T) (↑q : ℝ)) : X.MarkPageBill K P D L i 86 := by
  rw [←he] at H
  exact X.finish_duo K P D L H B

end RegularIndex
end
end Tuza.ColorPlan
