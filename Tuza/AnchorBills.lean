import Tuza.AnchorLocal
import Tuza.CorrectionBills

/-! # Lemma 23.1 from local page purchases, with the exact remaining excess -/
namespace Tuza
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F B O J : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {e f r : Sym2 V} {T E P : Edges V} {c : V → Bool}


open Components
namespace NormalBlocks
variable (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
   (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
   (K : C.BlockKit) {σ : C.B → Fin 3}
include N hb

variable (X : C.RegularIndex) (hi : C.DistinctInputs)
    (hr : C.release.card = (supplement G O).card)
include hm hi hr



variable [Nonempty V]

theorem page_bills (q : Fin (singleCount (B ∪ O)) → ℝ)
    (Hq : ∀ P (L : C.KLabels X.shortMembers), ∀ i ∈ X.outsiders X.paidSitesAll,
      X.LocalPageBill P X.paidSitesAll (X.selectedRule L) i (q i) 21 2) :
    PaperBills G (B ∪ O) (X.balanceGap X.paidSitesAll q - X.extraCredit -
      (X.sites.card : ℝ)/4 - 6 * X.moveSites.card - 3/2 * X.fanMembers.card) := by
  obtain ⟨K⟩ := C.blockKit N.optimal.feasible
  obtain ⟨P⟩ := X.plan_exists
  obtain ⟨J⟩ := X.choose_K
  let L : C.KLabels X.shortMembers :=
    ⟨J.red, J.spoke, J.short, J.long, fun S hs => J.valid S (mem_sdiff.mp hs).1⟩
  obtain ⟨A,R,hA,hl,hp⟩ := X.page_solution_local N.optimal hi P K X.paidSitesAll
    (X.selectedRule L) (q := q) X.all_sub (X.combined_pages_local N.optimal hi P K L)
    (Hq P L) le_rfl le_rfl
  apply N.correction_bills hb hm K X hi A R hA hl
  · rw [X.all_card,X.main_card] at hp
    simp only [Nat.cast_add] at hp
    linarith only [hp]
  rw [hr]
  exact N.supplement_bound

theorem residual_page_bills :
    PaperBills G (B ∪ O) (X.pageGap - (X.sites.card : ℝ)/4 -
      6 * X.moveSites.card - 3/2 * X.fanMembers.card) := by
  exact (N.page_bills hb hm X hi hr X.pagePrice
    (fun P L _ ho => (X.selected_prices_local N.optimal hi P L ho).relax le_rfl le_rfl
      (by norm_num))).mono (by linarith only [X.page_shortfall N.optimal hi])

include X in
theorem anchor_bills (hn : ∀ f d, ¬AnchoredBook G f d) :
    PaperBills G (B ∪ O) 0 := by
  refine (N.page_bills hb hm X hi hr X.noBookPrice
    (fun P L _ ho => X.no_anchor_prices N.optimal hi hn P L ho)).mono ?_
  linarith only [X.no_book_shortfall N.optimal hi,
    Nat.cast_nonneg (α := ℝ) X.pagePending.card, Nat.cast_nonneg (α := ℝ) X.sites.card,
    Nat.cast_nonneg (α := ℝ) X.moveSites.card, Nat.cast_nonneg (α := ℝ) X.fanMembers.card]

end NormalBlocks
end
end Tuza
