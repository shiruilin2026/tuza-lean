import Tuza.LocalPageSelection
import Tuza.PageEstimate

/-! # The extra gain from bounded page charges for alternative outside prices -/
namespace Tuza.NormalBlocks
open Finset Components FullCut ColorPlan.RegularIndex
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {O B : GroupFamily (Sym2 V)} (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
    (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
    (X : C.RegularIndex) (hi : C.DistinctInputs)
    (hr : C.release.card = (supplement G O).card)
include N hb hm hi hr

theorem draw_estimate_local (D : Finset (Edges V)) (q : Fin (singleCount (B ∪ O)) → ℝ)
    {L : JointDraw V → GroupLaw V} {p n : ℝ}
    (hd : D ⊆ X.further.image X.entry) (H : ∀ K P, X.LocalPageTeam P K D L p 21 n)
    (Hq : ∀ P, ∀ i ∈ X.outsiders D, X.LocalPageBill P D L i (q i) 21 2)
    (hn : n ≤ packingNumber G + 2 * D.card) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      14 * C.release.card + (X.sites.card : ℝ) / 4 + X.extraCredit + 6 * X.moveSites.card +
      36 * bonus G (B ∪ O) 21 11 ≤
    392 * (packingNumber G : ℝ) + X.balanceGap D q + p - 86 * D.card := by
  obtain ⟨K⟩ := C.blockKit N.optimal.feasible
  obtain ⟨P⟩ := X.plan_exists
  obtain ⟨A, R, hA, hl, hw⟩ := X.page_solution_local N.optimal hi P K D L
    (q := q) hd (H K P) (Hq P) hn le_rfl
  have hc := N.moved_bonus hb hm K hi X A hA R hl
  have hs := (Nat.cast_le (α := ℝ)).mpr N.supplement_bound
  rw [← hr, Nat.cast_add] at hs
  norm_num at hc
  linarith only [hc, hw, hs]

variable [Nonempty V]

theorem page_total_local (q : Fin (singleCount (B ∪ O)) → ℝ)
    (Hq : ∀ P (L : C.KLabels X.shortMembers), ∀ i ∈ X.outsiders X.paidSitesAll,
      X.LocalPageBill P X.paidSitesAll (X.selectedRule L) i (q i) 21 2) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ) / 4 + X.extraCredit + 6 * X.moveSites.card +
      3 / 2 * X.fanMembers.card + 36 * bonus G (B ∪ O) 21 11 ≤
    392 * (packingNumber G : ℝ) + X.balanceGap X.paidSitesAll q := by
  obtain ⟨L⟩ := X.choose_K
  let J : C.KLabels X.shortMembers :=
    ⟨L.red, L.spoke, L.short, L.long, fun S hs => L.valid S (mem_sdiff.mp hs).1⟩
  have H (K : C.BlockKit) (P : X.Plans) := X.combined_pages_local N.optimal hi P K J
  have ht := N.draw_estimate_local hb hm X hi hr X.paidSitesAll q X.all_sub
    (L := X.selectedRule J)
    (p := 169 / 2 * X.fanMembers.card + (86 * C.scarceSites.card + 14 * C.release.card +
      86 * X.shortMembers.card) + 86 * X.independentSites.card)
    (n := packingNumber G + 2 * X.paidSitesAll.card)
    (fun K P => by
      obtain ⟨v, hv, ha⟩ := H K P
      exact ⟨v, hv, fun w => (ha w).relax le_rfl (by decide) le_rfl⟩)
    (fun P => Hq P J) le_rfl
  rw [X.all_card, X.main_card] at ht
  simp only [Nat.cast_add] at ht
  linarith only [ht]

theorem page_criterion_local (h : X.pageGap ≤ (X.sites.card : ℝ) / 4 +
    6 * X.moveSites.card + 3 / 2 * X.fanMembers.card + 36 * bonus G (B ∪ O) 21 11) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  apply (Nat.cast_le (α := ℝ)).mp
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [h, N.selected_page_bonus hb hm hi X hr]

end
end Tuza.NormalBlocks
