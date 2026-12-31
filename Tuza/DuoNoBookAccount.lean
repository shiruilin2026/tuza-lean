import Tuza.DuoNoBookGain

/-! # The final comparison retaining the two explicit savings and both analytic gains -/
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

variable (hi : C.DistinctInputs) (X : C.RegularIndex)
    (A : C.Corrections K) (H : A.Buys X.moveReds) {d : ℕ} {L : ℝ}
include hm hi H

theorem sharp_moved_bonus (ht₀ : 20 * coveringNumber G ≤ 49 * packingNumber G)
    (Y : Repairs G (B ∪ O))
    (hl : Cut.IntegerBill d (L * packingNumber G) (fun x => A.count true (Cut.color x))) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      58 * C.release.card + 44 * (inputless G O B).card + 36 * C.specialSingles.card +
      36 * X.moveSites.card + 44 * ((Y.omitEdges.card : ℝ) - Y.buy.card) +
      72 * bonus G (B ∪ O) (max 2 d) (6 + L) ≤
    392 * (packingNumber G : ℝ) + 44 * (supplement G (B ∪ O)).card +
      A.weight - 86 * singleCount (B ∪ O) := by
  have hd := (Nat.cast_le (α := ℝ)).mpr (Y.six N.optimal)
  have hp : (B ∪ O).card ≤ packingNumber G :=
    N.optimal.feasible.card_le_nu (triangles_triple G)
  have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.sub_add_cancel hp)
  have hs := congrArg (Nat.cast : ℕ → ℝ) (singleCount_add (B ∪ O))
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hd he hs
  have hh : (coveringNumber G : ℝ) + bonus G (B ∪ O) (max 2 d) (6 + L) ≤
      meanBill (a := 0) (N.reconfigured_bill hb hm X.moves hi A H true) := by
    refine le_expect univ_nonempty ?_
    intro i _
    exact (N.reconfigured_local hb hm K hi X A H hl).sharp_gain N.optimal ht₀
  have ht : (coveringNumber G : ℝ) ≤
      meanBill (a := 0) (N.reconfigured_bill hb hm X.moves hi A H false) := meanBill_lower _
  have hw := N.weighted_reconfigured hb hm K X.moves hi A H
  rw [X.changed_count N.optimal] at hw
  rw [deficit_eq N.optimal]
  change 160 * (coveringNumber G : ℝ) + 128 * ((packingNumber G - (B ∪ O).card : ℕ) : ℝ)
    + _ + _ + _ + _ + _ + _ ≤ _
  linarith only [hd,he,hs,hh,ht,hw]


omit H in
theorem no_book_account [Nonempty V] (hn : ∀ f d, ¬ExtendedBook G f d) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      44 * ((C.release.card : ℝ) + (inputless G O B).card - (supplement G (B ∪ O)).card) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card +
      10 * X.pagePending.card + 72 * bonus G (B ∪ O) 21 11 ≤
    392 * (packingNumber G : ℝ) := by
  obtain ⟨K⟩ := C.blockKit N.optimal.feasible
  obtain ⟨P⟩ := X.plan_exists
  obtain ⟨J⟩ := X.choose_K
  let L : C.KLabels X.shortMembers :=
    ⟨J.red, J.spoke, J.short, J.long, fun S hs => J.valid S (mem_sdiff.mp hs).1⟩
  obtain ⟨A,R,hA,hl,hp⟩ := X.page_solution_local N.optimal hi P K X.paidSitesAll
    (X.selectedRule L) (q := X.noBookPrice) X.all_sub (X.combined_pages_local N.optimal hi P K L)
    (fun _ ho => X.no_book_prices N.optimal hi P hn L ho) le_rfl le_rfl
  have hc := N.sharp_moved_bonus hb hm K hi X A hA
    (le_trans (Nat.le_add_right _ _) (without_extended_book hn)) R hl
  rw [X.all_card,X.main_card] at hp
  simp only [Nat.cast_add] at hp
  norm_num at hc
  linarith only [hp,hc,X.no_book_shortfall N.optimal hi]

omit H in
theorem no_book_retained [Nonempty V] (hn : ∀ f d, ¬ExtendedBook G f d) :
    20 * (coveringNumber G : ℝ) + 16 * (deficit (triangles G) : ℝ) +
      11/2 * ((C.release.card : ℝ) + (inputless G O B).card - (supplement G (B ∪ O)).card) +
      (X.sites.card : ℝ)/32 +
      max (9 * eta 21 * Real.sqrt (packingNumber G))
        (spreadConstant 21 11 * supportRadius G (B ∪ O)) ≤ 49 * (packingNumber G : ℝ) := by
  have hp := N.no_book_account hb hm hi X hn
  have hb' : 9 * bonus G (B ∪ O) 21 11 = max (9 * eta 21 * Real.sqrt (packingNumber G))
      (spreadConstant 21 11 * supportRadius G (B ∪ O)) := by
    unfold bonus spreadConstant
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 9),← mul_assoc,← mul_assoc]
  rw [← hb']
  linarith only [hp,Nat.cast_nonneg (α := ℝ) X.moveSites.card,
    Nat.cast_nonneg (α := ℝ) X.fanMembers.card,Nat.cast_nonneg (α := ℝ) X.pagePending.card]

end NormalBlocks
end
end Tuza
