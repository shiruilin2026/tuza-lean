import Tuza.SharedOrders

/-! # The additional credit for repeated K recipients and for extra requests -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (X : C.RegularIndex) [Nonempty V]
open MixedReceipts


def requestsK := (KRequest19.books X.jointOrders).card
def recipientsK := (KRequest19.pre X.jointOrders).card
def requestsY := (fans X.requests21).card + (fans X.fanRequests21).card +
  (fans (X.freshOrder19 X.fullMixed21)).card
def compulsory := X.extraG21.card + X.extraZ21.card + (X.freshD19 X.fullMixed21).card
def jointBonus := 52 * X.requestsK + 56 * (X.requestsK - X.recipientsK) +
  36 * (X.requestsY + X.requestsK - X.compulsory)

theorem requestsK_add :
    X.requestsK = (KRequest19.books (book X.requests21)).card +
      (KRequest19.books (book X.fanRequests21)).card +
      (KRequest19.books (book (X.freshOrder19 X.fullMixed21))).card := by
  simp only [requestsK,jointOrders,KRequest19.books_sum,card_disjSum]

theorem compulsory_le : X.compulsory ≤ X.requestsY + X.requestsK := by
  have hg := X.mixed_external21.trans (MixedReceipts.outside_count X.requests21)
  have hz := X.fan_external21.trans (MixedReceipts.outside_count X.fanRequests21)
  rw [X.extra_cardZ21] at hz
  let A := X.freshOrder19 X.fullMixed21
  have hh : univ ⊆ MixedReceipts.outside A :=
    fun i _ => mem_filter.mpr ⟨mem_univ _,X.fresh_external19 _ i⟩
  have hd := (card_le_card hh).trans (MixedReceipts.outside_count A)
  rw [card_univ,Fintype.card_coe,X.fresh_card19] at hd
  dsimp only [A] at hd
  rw [compulsory,requestsY,X.requestsK_add]
  omega

theorem jointBonus_ge : 52 * X.kCount21 ≤ X.jointBonus := by
  rw [jointBonus,X.requestsK_add,kCount21]
  omega

theorem sharedCredit_exact :
    54 * (X.gSites21.card : ℝ) + 90 * X.extraG21.card + 84 * X.extraZ21.card +
      96 * (X.freshD19 X.fullMixed21).card + X.jointBonus = 12 * X.sharedCredit := by
  have hp : X.recipientsK ≤ X.requestsK := card_image_le
  rw [jointBonus]
  push_cast [Nat.cast_sub hp,Nat.cast_sub X.compulsory_le]
  rw [sharedCredit,quoteG,quoteZ,quoteD,KRequest19.refund,requestsK,recipientsK,
    requestsY,compulsory,X.solo_card21,X.extra_cardZ21,X.cardG21]
  push_cast
  ring

end
end Tuza.ColorPlan.RegularIndex

