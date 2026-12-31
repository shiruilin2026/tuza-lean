import Tuza.ShortPool

/-! # The U receiver lists, regular orders and matched K prepayments (§15)
Prepay every eligible K recipient and issue all regular orders. What
remains in the slots can be decided by a single uniform permutation.
-/

namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)


namespace KLabels
variable {D : Finset (Finset (Sym2 V))} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (prepaid : Finset (Finset (Sym2 V)))
    (X : C.RegularIndex) (P : X.Plans)
    (hd : ∀ T ∈ D, ∀ z, T ≠ X.single z)
    (A : C.Giant S f e m a r i) (U : C.SideBase S f p q d l) (hl : l ∉ extended G F)

def paidSites (S : Finset (Sym2 V)) (f r d l : Sym2 V) :=
  X.regSlots S f r d l ∪ L.ask M prepaid S f ∩ C.slotSites S f r d l

def outstanding (S : Finset (Sym2 V)) (f r d l : Sym2 V) :=
  C.slotSites S f r d l \ L.paidSites M prepaid X S f r d l

theorem paid_sub :
    L.paidSites M prepaid X S f r d l ⊆ C.slotSites S f r d l := by
  unfold paidSites
  exact union_subset inter_subset_left inter_subset_right

include h hinj A U hl

theorem remaining {T : Finset (Sym2 V)} (J : C.PriorityJoin S T f g t)
    (B : C.ShortSpoke T g k b s j) (H : C.LongEndpoint T g k b s t j)
    (hn : ¬ C.OriginalShort T g k)
    (hk : T ∉ L.ask M prepaid S f) (hr : ∀ z, T ≠ X.single z) :
    T ∈ L.outstanding M prepaid X S f r d l := by
  have hm := (J.slot_or_original h hinj A U B hl H).resolve_right fun h => hn h.1
  refine mem_sdiff.mpr ⟨J.slot_site h.feasible hm,?_⟩
  rintro he
  rcases mem_union.mp he with he|he
  · obtain ⟨z,hz,hh⟩ := mem_image.mp (mem_inter.mp he).2
    exact hr z hh.symm
  exact hk (mem_inter.mp he).1

include hd

theorem assigned_charge :
    X.totalOrders P (X.headOrders S f (X.outerNeighbors S f) h.feasible) +
      (L.pay M prepaid S f : ℝ) ≤
    5 * (((L.paidSites M prepaid X S f r d l).card : ℝ) +
      (X.enabledUnshared P S f r l).card) + 1 := by
  have hsep : Disjoint (X.regSlots S f r d l) (L.ask M prepaid S f ∩ C.slotSites S f r d l) := by
    apply disjoint_left.mpr
    intro T ht hs
    obtain ⟨z,hz,hh⟩ := mem_image.mp (mem_inter.mp ht).2
    exact hd _ (L.ask_sub M prepaid (mem_inter.mp hs).1) z hh.symm
  rw [paidSites,card_union_of_disjoint hsep,Nat.cast_add]
  have hc := X.outerOrders_cost (S := S) (f := f) (r := r) (d := d) (l := l) h hinj P
  have hh := (Rat.cast_le (K := ℝ)).mpr (L.pay_bound h hinj M prepaid A U hl)
  push_cast at hh
  linarith only [hc,hh]

/-- No long base. The result chooses explicit tests on every
outstanding site and pays for requests at all the other sites. -/
theorem assigned_price {ticket : ℚ} (ht : ticket ≤ 15/2) :
    ∃ B, C.Tests f B ∧ f ∉ B ∧
      (∀ T ∈ L.outstanding M prepaid X S f r d l, ∀ g t, C.PriorityJoin S T f g t → g ∈ B) ∧
      ((22 + 116 * (𝔼 c, ((oneShort e a r p q c).card : ℚ)) + ticket +
        72 * (𝔼 π, 𝔼 c, ((priorityTake f B π c).card : ℚ)) : ℚ) : ℝ) +
        X.totalOrders P (X.headOrders S f (X.outerNeighbors S f) h.feasible) +
        (L.pay M prepaid S f : ℝ) ≤ 86 := by
  let Z := L.outstanding M prepaid X S f r d l
  let B := L.paidSites M prepaid X S f r d l
  have hsub : Z ⊆ C.slotSites S f r d l := sdiff_subset
  obtain ⟨R,hR,hf,hb,hc⟩ := slotTests h hsub
  refine ⟨R,hR,hf,hc,?_⟩
  have hh : R.card + B.card ≤ C.longSlots f r d l := by
    refine le_trans (Nat.add_le_add_right hb _) ?_
    change (C.slotSites S f r d l \ B).card + B.card ≤ _
    rw [card_sdiff_add_card_eq_card (L.paid_sub M prepaid X)]
    exact slotSites_count h
  have h₁ := (Rat.cast_le (K := ℝ)).mpr (A.priority_price h hinj U hl X P hR hf _ hh ht)
  push_cast at h₁ ⊢
  unfold B at h₁
  linarith only [h₁,L.assigned_charge h hinj M prepaid X P hd A U hl]

end KLabels
end
end Tuza.ColorPlan
