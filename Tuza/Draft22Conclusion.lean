import Tuza.Draft22Sum
import Tuza.PaperBills

/-! # §§22–23. Two cover rows from the same assignments

H is `A.rule.weight`, L is 36 times the number of further releases and
b is the actual deterministic net saving. The quarter-unit regular saving
is retained. The bound on how many bits a single charge can inspect is
a parameter throughout.
-/
namespace Tuza
open Finset Components Sym2
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {O B F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {K : C.BlockKit} {P : X.Plans}

namespace ColorPlan.RegularIndex.Balanced
variable (A : X.Balanced K P)

def netOmissions : ℝ := (A.repair.omitEdges.card : ℝ) - A.repair.buy.card

def furtherReleases (X : C.RegularIndex) : ℝ :=
  36 * C.specialSingles.card + 36 * X.moveSites.card

theorem summation22 :
    A.rule.weight - furtherReleases X - 44 * A.netOmissions + (X.sites.card : ℝ)/4 ≤
      86 * (singleCount F : ℝ) + 14 * C.release.card := by
  have hb := A.balance
  have hs := A.saving
  rw [X.net_total P] at hb
  rw [X.net_saving P] at hs
  unfold netOmissions furtherReleases
  linarith only [hb,hs]

/-- F in the paper is the saving against one correction per single. -/
def saving22 : ℝ :=
  (116 * (singleCount F : ℝ) - A.rule.weight + furtherReleases X) / 116

theorem overlap_target22 :
    30 * (singleCount F : ℝ) + (X.sites.card : ℝ)/4 ≤
      44 * A.netOmissions + 116 * A.saving22 + 14 * C.release.card := by
  unfold saving22
  linarith only [A.summation22]

end ColorPlan.RegularIndex.Balanced

def LocalBills23 (G : SimpleGraph V) (F : GroupFamily (Sym2 V)) (d : ℕ) (L z : ℝ) : Prop :=
  ∃ (D : PaidCover (triangles G))
    (U : Bool → Fin 1 → Signs.Cube (Fintype.card V) → PaidCover (triangles G)),
    (∀ i, PaidHeads F d L (U true i)) ∧
    (∀ i b, 3 * (packingNumber G : ℝ) ≤ (U true i (fun _ => b)).bill) ∧
    44 * D.bill + 72 * meanBill (a := 0) (U true) + 44 * meanBill (a := 0) (U false) +
      128 * (deficit (triangles G) : ℝ) + z ≤ 392 * (packingNumber G : ℝ)

namespace NormalBlocks
variable (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
    (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
    (hr : C.release.card = (supplement G O).card) (hi : C.DistinctInputs)
    (K : C.BlockKit) (X : C.RegularIndex) (P : X.Plans)
    {d : ℕ} {L : ℝ}

def retained22 (O B : GroupFamily (Sym2 V)) {C : ColorPlan G (B ∪ O)} (X : C.RegularIndex) : ℝ :=
  44 * ((C.release.card : ℝ) + (inputless G O B).card - (supplement G (B ∪ O)).card) +
    (X.sites.card : ℝ)/4

include N hr in
theorem retained22_nonneg : 0 ≤ retained22 O B X := by
  have hc := N.supplement_bound
  rw [← hr] at hc
  unfold retained22
  have he : ((supplement G (B ∪ O)).card : ℝ) ≤ C.release.card + (inputless G O B).card :=
    by exact_mod_cast hc
  exact add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr he)) (by positivity)

include N hb hm hi in
theorem local_bills23 (A : X.Balanced K P)
    (hl : Cut.IntegerBill d (L * packingNumber G) (fun x => A.rule.count true (Cut.color x))) :
    LocalBills23 G (B ∪ O) (max 2 d) (6+L) (retained22 O B X) := by
  have hw := A.summation22
  unfold ColorPlan.RegularIndex.Balanced.furtherReleases
    ColorPlan.RegularIndex.Balanced.netOmissions at hw
  obtain ⟨D,hD⟩ := A.repair.cover N.optimal C.sub C.closes (N.optimal.residual_cases sdiff_subset)
  let U := N.reconfigured_bill hb hm X.moves hi A.rule A.buys
  refine ⟨D,U,?_,?_,?_⟩
  · intro i
    have hh := N.reconfigured_local hb hm K hi X A.rule A.buys hl
    exact hh
  · intro i b
    have hs : occupied (B ∪ O) ⊆ (U true i (fun _ => b)).edges := by
      intro e he
      apply mem_union_left
      change e ∈ Cut.purchase G (extended G (B ∪ O)) _ _ _ (Cut.color (fun _ => b))
      refine (Cut.mem_purchase (N.optimal.feasible.occupied_edges he) _).mpr
        (.inr (.inl ⟨mem_union_left _ he,?_⟩))
      induction e using Sym2.ind with | h u v => simp [Cut.color]
    have ht : 3 * packingNumber G ≤ (U true i (fun _ => b)).edges.card :=
      (Nat.le_add_right _ _).trans (N.optimal.support_size.trans (card_le_card hs))
    exact le_trans (by exact_mod_cast ht) (U true i (fun _ => b)).pays
  have hp : (B ∪ O).card ≤ packingNumber G :=
    N.optimal.feasible.card_le_nu (triangles_triple G)
  have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.sub_add_cancel hp)
  have hs := congrArg (Nat.cast : ℕ → ℝ) (singleCount_add (B ∪ O))
  simp only [Nat.cast_add] at he hs
  have hcut := N.weighted_reconfigured hb hm K X.moves hi A.rule A.buys
  rw [X.changed_count N.optimal] at hcut
  rw [deficit_eq N.optimal]
  change 44 * D.bill + _ + _ +
    128 * ((packingNumber G - (B ∪ O).card : ℕ) : ℝ) + _ ≤ _
  unfold U retained22
  unfold packingNumber at *
  linarith only [hD,he,hs,hcut,hw]

end NormalBlocks

namespace LocalBills23
variable {d : ℕ} {L z : ℝ}

theorem estimate (H : LocalBills23 G F d L z) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) + z ≤
      392 * (packingNumber G : ℝ) := by
  obtain ⟨D,U,_,_,ht⟩ := H
  rw [coveringNumber]
  linarith only [ht,D.lower,meanBill_lower (a := 0) (U true),meanBill_lower (a := 0) (U false)]

theorem target (H : LocalBills23 G F d L z) (hz : 0 ≤ z) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  linarith only [H.estimate,hz]

theorem combined (h : IsOptimal (triangles G) F) (H : LocalBills23 G F d L z) (hz : 0 ≤ z) :
    20 * (coveringNumber G : ℝ) + 16 * (deficit (triangles G) : ℝ) + z/8 +
      max (9 * eta d * Real.sqrt (packingNumber G))
        (spreadConstant d L * supportRadius G F) ≤ 49 * (packingNumber G : ℝ) := by
  have ha : 20 * coveringNumber G ≤ 49 * packingNumber G :=
    (Nat.le_add_right _ _).trans (H.target hz)
  obtain ⟨D,U,hl,_,ht⟩ := H
  have hg : (coveringNumber G : ℝ) + bonus G F d L ≤ meanBill (a := 0) (U true) :=
    le_expect univ_nonempty fun i _ => (hl i).sharp_gain h ha
  have hb : 9 * bonus G F d L = max (9 * eta d * Real.sqrt (packingNumber G))
      (spreadConstant d L * supportRadius G F) := by
    unfold bonus spreadConstant
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 9),← mul_assoc,← mul_assoc]
  rw [← hb]
  have hd : (coveringNumber G : ℝ) ≤ D.bill := D.lower
  have hy : (coveringNumber G : ℝ) ≤ meanBill (a := 0) (U false) := meanBill_lower _
  linarith only [ht,hg,hd,hy]
end LocalBills23
end
end Tuza

