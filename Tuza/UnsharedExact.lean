import Tuza.UnsharedRate

/-! # Exact probability of a prescribed set of refused basic permissions -/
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

def pattern (i : Fin (singleCount F)) (E R : Finset (Edges V))
    (s : Draw (ContactIndex V)) :=
  ∀ T ∈ E, X.grants i T true s ↔ T ∉ R

theorem pattern_mean (i : Fin (singleCount F)) (E R : Finset (Edges V)) :
    (𝔼 s, bit (X.pattern i E R s)) = halfPow E.card := by
  induction E using Finset.induction_on with
  | empty => simp [pattern,halfPow,bit]
  | @insert T E hT ih =>
    let f : Fin 72 → ℚ := fun t => bit (allow .mutual (X.splitSide i T) true t ↔ T ∉ R)
    let g : Draw (ContactIndex V) → ℚ := fun s => bit (X.pattern i E R s)
    have he (s : Draw (ContactIndex V)) :
        bit (X.pattern i (insert T E) R s) = f (s T) * g s := by
      have h : X.pattern i (insert T E) R s ↔
          (X.grants i T true s ↔ T ∉ R) ∧ X.pattern i E R s := by
        simp only [pattern,forall_mem_insert]
      rw [h]
      change _ = bit (X.grants i T true s ↔ T ∉ R) * bit (X.pattern i E R s)
      by_cases hn : X.grants i T true s ↔ T ∉ R <;> simp [hn]
    have hf : (𝔼 t, f t) = 1/2 := by
      by_cases hh : T ∈ R
      · simp only [f,hh,not_true_eq_false,iff_false,bit_inverse,expect_sub_distrib,
          Fintype.expect_const,allow_mean,fraction]
        norm_num
      simp only [f,hh,not_false_eq_true,iff_true,allow_mean,fraction]
    have hg (s t : Draw (ContactIndex V)) (hh : ∀ U, U ≠ T → s U = t U) : g s = g t := by
      have hw : X.pattern i E R s ↔ X.pattern i E R t := by
        apply forall_congr'
        intro U
        apply forall_congr'
        intro hu
        simp only [grants,splitRule,issued,hh U (ne_of_mem_of_not_mem hu hT)]
      simp only [g,hw]
    simp only [he,card_insert_of_notMem hT]
    rw [fresh_test T f g hg,hf,show (𝔼 s, g s) = _ from ih,Credits.halfPow_succ]
    ring

theorem pattern_declined {E R : Finset (Edges V)} {s : Draw (ContactIndex V)}
    (hR : R ⊆ E) (hp : X.pattern i E R s) : X.declined i true E s = R := by
  ext T
  rw [declined,mem_filter]
  by_cases ht : T ∈ E
  · simp [ht,hp T ht]
  simp [ht,show T ∉ R from fun hh => ht (hR hh)]

end
end Tuza.ColorPlan.RegularIndex
