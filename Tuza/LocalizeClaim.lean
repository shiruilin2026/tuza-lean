import Tuza.LocalTicketRegion

/-! # Choosing a cheapest heads purchase with the same contact bits -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests
open Tuza.Credits (Permission)
variable (P : X.Plans)
open Credits (bit)
variable (K : C.BlockKit) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable (H : GroupLaw V)





variable {p : ℝ}

theorem tallyPrice_exact (Q : JointDraw V → X.Orders)
    (A : JointDraw V → Draw (ContactIndex V) → C.MarkBuy) (w : JointDraw V) :
    X.claimTallyPrice P Q (fun w s b σ c => (A w s b σ c).card) w =
      X.totalOrders P (Q w) + (↑(𝔼 s, markBill (C := C) (A w s)) : ℝ) := by
  unfold claimTallyPrice
  simp_rw [C.tally_exact]
  rw [expect_add_distrib,Fintype.expect_const,add_comm]
  simp [Fintype.expect_eq_sum_div_card]

theorem LocalMarkClaim.forget {X : C.RegularIndex} {P : X.Plans} {K : C.BlockKit}
    {D : Finset (Edges V)} {L : JointDraw V → GroupLaw V}
    (B : X.LocalMarkClaim P K D L i p) : X.MarkClaim K P D L i p := by
  obtain ⟨R,Q,A,t,hl,hp,ha,hf⟩ := B
  refine ⟨R,Q,A,le_trans (add_le_add ?_ le_rfl) hp,ha,hf⟩
  refine expect_le_expect fun w _ => ?_
  rw [← X.tallyPrice_exact P Q A]
  refine expect_le_expect fun s _ => add_le_add ?_ le_rfl
  rw [C.tally_exact]
  exact C.tally_bound _ _ (hl w s)

include h in
theorem localize_claim (B : X.MarkClaim K P D L i p)
    (hs : (contactVertices G (X.entry i)).card ≤ 21) :
    X.LocalMarkClaim P K D L i p := by
  obtain ⟨R,Q,A,hp,ha,hf⟩ := B
  let U := contactVertices G (X.entry i)
  have hx : Cut.Reads 21 (fun c : V → Bool => fun j : U => c j) :=
    ⟨U,hs,fun c d hh => funext fun j => hh j j.property⟩
  choose Y hy hY using fun w s σ => hx.cheapest (A w s true σ)
  let B : JointDraw V → Draw (ContactIndex V) → C.MarkBuy :=
    fun w s b σ => if b then Y w s σ else A w s false σ
  refine ⟨R,Q,B,(fun w s b σ c => (B w s b σ c).card),?_,?_,?_,hf⟩
  · intro w s
    exact (MarkBound.exact_size (A := B w s) (C := C)
      (fun σ => (hy w s σ).map Finset.card)).relax le_rfl (by norm_num)
  · refine le_trans (add_le_add ?_ le_rfl) hp
    refine expect_le_expect fun w _ => ?_
    rw [← X.tallyPrice_exact P Q A]
    refine expect_le_expect fun s _ => add_le_add ?_ le_rfl
    unfold tallyWeight
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl
    exact expect_le_expect fun c _ => expect_le_expect fun σ _ =>
      Nat.cast_le.mpr (hY w s σ c).1
  intro w b σ c s T e k I hd hn hu
  cases b
  · exact ha w false σ c s T e k I hd hn hu
  obtain ⟨d,he,hb⟩ := (hY w s σ c).2
  have hc : ∀ v ∈ U, d v = c v := fun v hv => congrFun he ⟨v,hv⟩
  have ht := I.same_marks hc K σ
  have hu' : Disjoint T (A w s true σ d) := hb ▸ (show Disjoint T (Y w s σ c) from hu)
  rw [← R.due_contact h.feasible hc]
  exact ha w true σ d s T e k I hd (fun h => hn (ht.mp h)) hu'

end
end Tuza.ColorPlan.RegularIndex

