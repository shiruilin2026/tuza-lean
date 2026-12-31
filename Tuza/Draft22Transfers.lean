import Tuza.Draft22Mixed

/-! # §22. Summing the prices for the remaining singles

Groups of clients can pay jointly. The sum of the local upper counts is
taken after substitutions at released bases. Auxiliary choices such as
additional sharing coins may be averaged after the priority, page
and contact draws are fixed.
-/
namespace Tuza.ColorPlan.RegularIndex.Draft14
open Finset Sym2 FullCut Draft22
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    (K : C.BlockKit) (P : X.Plans)
    {I J Ω : Type*} [Fintype I] [Fintype J] [Fintype Ω] [Nonempty Ω]
    {d : ℕ} {p : ℝ} {long : Fin (singleCount F) → Edges V → Prop}

theorem mixed_size : (mixed X).card = (team X).card + (late X).card := by
  exact card_union_of_disjoint (disjoint_sdiff_self_right)

theorem mixed_transfers (U : JointDraw V → Supply F)
    (owner : mixed X → I) (book : C.release → I)
    (T : Transfers J I) (q : JointDraw V → Coin V → Ω → I → X.Orders)
    (a : JointDraw V → Coin V → Ω → I → C.MarkTally) (A : JointDraw V → Coin V → Ω → C.MarkBuy)
    (localPrice : ∀ i, (𝔼 w, 𝔼 s, row X P (q w s) (a w s) i) + subtotal T.sender T.debit i ≤
      subtotal owner (fun _ => 86) i + subtotal book (fun _ => 14) i +
        subtotal T.recipient T.credit i)
    (localCount : ∀ w s, Draft22.Joint (a w s) (A w s) d p)
    (cover : ∀ w s t, protects X K long (U w) s (X.combineOrders (q w s t)) (A w s t)) :
    ∃ (R : JointDraw V → Coin V → X.Orders) (B : JointDraw V → Coin V → C.MarkBuy)
      (u : JointDraw V → Coin V → C.MarkTally),
      (∀ w s, protects X K long (U w) s (R w s) (B w s)) ∧
      (∀ w s, C.MarkBound (B w s) (u w s) d (p * packingNumber G)) ∧
      (𝔼 w, 𝔼 s, (C.tallyWeight (u w s) + X.totalOrders P (R w s))) + T.unused ≤
        86 * (team X).card + 86 * (late X).card + 14 * C.release.card := by
  have ht := sum_le_sum (s := univ) (fun i _ => localPrice i)
  simp only [sum_add_distrib, total, sum_const, nsmul_eq_mul, card_univ,
    Fintype.card_coe, mixed_size, Nat.cast_add] at ht
  let cost (w : JointDraw V) (s : Coin V) (t : Ω) :=
    ∑ i, (C.tallyWeight (a w s t i) + X.totalOrders P (q w s t i))
  have hmean : (𝔼 w, 𝔼 s, 𝔼 t, cost w s t) + T.unused ≤
      86 * (team X).card + 86 * (late X).card + 14 * C.release.card := by
    unfold cost Transfers.unused
    rw [sum_sub_distrib]
    simp only [expect_sum_comm]
    unfold row at ht
    linarith only [ht]
  choose t _ ht' using fun w s => exists_le_of_expect_le univ_nonempty
    (show (𝔼 t, cost w s t) ≤ 𝔼 t, cost w s t from le_rfl)
  refine ⟨fun w s => X.combineOrders (q w s (t w s)),fun w s => A w s (t w s),
    fun w s b σ c => ∑ i, a w s (t w s) i b σ c,fun w s => cover w s (t w s),
    fun w s => localCount w s (t w s),le_trans (add_le_add ?_ le_rfl) hmean⟩
  refine expect_le_expect fun w _ => expect_le_expect fun s _ => le_trans ?_ (ht' w s)
  unfold cost
  rw [C.tally_sum (a w s (t w s)),sum_add_distrib]
  exact add_le_add le_rfl (X.combineOrders_price P _)

end
end Tuza.ColorPlan.RegularIndex.Draft14
