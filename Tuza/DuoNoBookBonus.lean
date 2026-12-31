import Tuza.DuoNoBookLocal

/-! # The page estimate with no residual gap when extended books are absent -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


variable {α x y z w u v : V}



open Tuza.Requests
open scoped Classical

namespace RegularIndex
variable (X : C.RegularIndex) (P : X.Plans)

def noBookPrice (i : Fin (singleCount F)) : ℝ :=
  if i ∈ X.pagePending then 76 else X.pagePrice i

include h hi
theorem no_book_prices (hn : ∀ f d, ¬ExtendedBook G f d) (L : C.KLabels X.shortMembers)
    (hu : i ∈ X.outsiders X.paidSitesAll) :
    X.LocalPageBill P X.paidSitesAll (X.selectedRule L) i (X.noBookPrice i) 21 2 := by
  rw [noBookPrice]
  split
  · exact (X.no_book_local h hi P _ _ hn (by assumption)).relax le_rfl (by decide) (by norm_num)
  exact (X.selected_prices_local h hi P L hu).relax le_rfl le_rfl (by norm_num)

theorem no_book_shortfall :
    X.balanceGap X.paidSitesAll X.noBookPrice + 10 * X.pagePending.card ≤ X.extraCredit := by
  have ha := X.page_pending_sub.trans X.pending_smaller
  have hd : X.pageGap + 10 * X.pagePending.card =
      X.balanceGap X.paidSitesAll X.pagePrice - X.balanceGap X.paidSitesAll X.noBookPrice := by
    have hc : 10 * (X.pagePending.card : ℝ) = ∑ _i ∈ X.pagePending, (10 : ℝ) := by
      simp [mul_comm]
    rw [hc,pageGap,← sum_add_distrib,balanceGap,balanceGap,← sum_sub_distrib]
    rw [← inter_eq_right.mpr ha,← sum_ite_mem]
    apply sum_congr rfl
    intro i _
    by_cases hh : i ∈ X.pagePending
    · rw [ite_eq_left hh,noBookPrice,ite_eq_left hh,pagePrice,ite_eq_right (mem_filter.mp hh).2]
      ring
    rw [ite_eq_right hh,noBookPrice,ite_eq_right hh]
    ring
  linarith only [hd,X.page_shortfall h hi]

end RegularIndex
end
end Tuza.ColorPlan

namespace Tuza.NormalBlocks
open Finset Components
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {O B : GroupFamily (Sym2 V)} (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
    (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
    (hi : C.DistinctInputs) (X : C.RegularIndex)
    (hr : C.release.card = (supplement G O).card)
include N hb hm hi hr

theorem selected_page_bonus_no_book_strong (hn : ∀ f d, ¬ExtendedBook G f d) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3 / 2 * X.fanMembers.card +
      36 * bonus G (B ∪ O) 21 11 + 10 * X.pagePending.card ≤
    392 * (packingNumber G : ℝ) := by
  have hx := N.page_total_local hb hm X hi hr X.noBookPrice
    (fun P L _ hu => X.no_book_prices N.optimal hi P hn L hu)
  linarith only [hx,X.no_book_shortfall N.optimal hi]

theorem selected_page_bonus_no_book (hn : ∀ f d, ¬ExtendedBook G f d) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3 / 2 * X.fanMembers.card +
      36 * bonus G (B ∪ O) 21 11 ≤
    392 * (packingNumber G : ℝ) := by
  linarith only [N.selected_page_bonus_no_book_strong hb hm hi X hr hn,
    Nat.cast_nonneg (α := ℝ) X.pagePending.card]

end
end Tuza.NormalBlocks
