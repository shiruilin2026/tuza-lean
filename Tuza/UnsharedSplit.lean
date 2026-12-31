import Tuza.UnsharedUniform

/-! # Independent contact draws on a long demand of arbitrary size -/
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

def declined (i : Fin (singleCount F)) (b : Bool) (E : Finset (Edges V))
    (s : Draw (ContactIndex V)) :=
  E.filter fun T => ¬ X.grants i T b s

theorem decline_factor (i : Fin (singleCount F)) (b : Bool) (E : Finset (Edges V)) :
    (𝔼 s, halfPow (X.declined i b E s).card) = (3/4)^E.card := by
  induction E using Finset.induction_on with
  | empty => simp [declined,halfPow]
  | @insert T E hT ih =>
    let f : Fin 72 → ℚ := fun t => (1 + bit (allow .mutual (X.splitSide i T) b t)) / 2
    let g : Draw (ContactIndex V) → ℚ := fun s => halfPow (X.declined i b E s).card
    have he (s : Draw (ContactIndex V)) :
        halfPow (X.declined i b (insert T E) s).card = f (s T) * g s := by
      have hn : T ∉ X.declined i b E s := fun h => hT (mem_filter.mp h).1
      have hfilter : X.declined i b (insert T E) s =
          if ¬X.grants i T b s then insert T (X.declined i b E s) else X.declined i b E s :=
        filter_insert _ _ _
      rw [hfilter]
      have hf : f (s T) = (1 + bit (X.grants i T b s))/2 := rfl
      rw [hf]
      by_cases hh : X.grants i T b s
      · simp [g,hh]
      rw [ite_eq_left hh,card_insert_of_notMem hn,Credits.halfPow_succ,Credits.bit_no hh]
      unfold g
      ring
    have hf : (𝔼 t, f t) = 3/4 := by
      unfold f
      rw [←expect_div,expect_add_distrib,Fintype.expect_const,allow_mean]
      norm_num [fraction]
    have hg (s t : Draw (ContactIndex V)) (hh : ∀ U, U ≠ T → s U = t U) : g s = g t := by
      have heq : X.declined i b E s = X.declined i b E t := by
        ext U
        rw [declined,declined,mem_filter,mem_filter]
        by_cases hu : U ∈ E
        · simp only [grants,splitRule,issued,hh U (ne_of_mem_of_not_mem hu hT)]
        simp [hu]
      simp only [g,heq]
    simp only [he,card_insert_of_notMem hT]
    rw [fresh_test T f g hg,hf,show (𝔼 s, g s) = _ from ih,pow_succ,mul_comm]

end
end Tuza.ColorPlan.RegularIndex
