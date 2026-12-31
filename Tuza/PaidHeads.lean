import Tuza.PaymentComparison
import Tuza.Assign

/-! # Local counts before the final price comparison (§23)

The preliminary estimate 5τ ≤ 13ν suffices if the counts are doubled.
This gives an absolute saving even in estimates with a nonzero remaining
cost. No hypothesis on the relative sizes of the remaining classes is used.
-/
namespace Tuza
open Finset Signs Spread
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {d : ℕ} {L : ℝ}
    {U : Cube (Fintype.card V) → PaidCover (triangles G)}

structure PaidHeads (F : GroupFamily (Sym2 V)) (d : ℕ) (L : ℝ)
    (U : Cube (Fintype.card V) → PaidCover (triangles G)) : Prop where
  counts : Cut.IntegerBill d (L * packingNumber G) (fun x => (U x).bill)
  buys : ∀ x, ∀ e ∈ occupied F, (∀ v ∈ e, x (Fintype.equivFin V v) = true) → e ∈ (U x).edges

namespace PaidHeads
variable (H : PaidHeads F d L U) (h : IsOptimal (triangles G) F)
include H

theorem double_sum : LocalSum d (fun x => 2 * (U x).bill) := by
  obtain ⟨k,s,g,_,hs,hg,hc⟩ := H.counts
  refine ⟨k,s,fun j x => 2 * g j x,hs,fun j x y he => congrArg (2 * ·) (hg j x y he),?_⟩
  intro x
  simp only [hc,Int.cast_mul,Int.cast_ofNat,mul_sum]

theorem double_terms :
    LocalTerms d (L * packingNumber G) (fun x => 2 * (U x).bill) := by
  obtain ⟨k,s,g,hk,hs,hg,hc⟩ := H.counts
  refine ⟨k,s,fun j x => 2 * (g j x : ℝ),hk,hs,?_,fun x => by simp only [hc,mul_sum]⟩
  intro j x y he
  simp only [hg j x y he]

include h

theorem constant : 3 * (packingNumber G : ℝ) ≤ (U (fun _ => true)).bill := by
  have he : occupied F ⊆ (U (fun _ => true)).edges := fun e he => H.buys _ e he (fun _ _ => rfl)
  have hh : 3 * packingNumber G ≤ (U (fun _ => true)).edges.card :=
    (Nat.le_add_right _ _).trans (h.support_size.trans (card_le_card he))
  exact le_trans (by exact_mod_cast hh) (U _).pays

theorem inside {X : Finset (Fin (Fintype.card V))} (hx : X.card < supportRadius G F)
    (x : Cube (Fintype.card V)) (he : ∀ i, i ∉ X → x i = true) :
    2 * (coveringNumber G : ℝ) + (packingNumber G : ℝ)/4 ≤ 2 * (U x).bill := by
  let Y := univ.filter fun v => Fintype.equivFin V v ∈ X
  have hcard : Y.card ≤ X.card := card_le_card_of_injOn (Fintype.equivFin V)
    (fun _ hv => (mem_filter.mp hv).2) (Fintype.equivFin V).injective.injOn
  have hs : occupied F \ incidentSupport F Y ⊆ (U x).edges := by
    intro e hh
    obtain ⟨hh,hn⟩ := mem_sdiff.mp hh
    apply H.buys x e hh
    exact fun v hv => he _ fun hx => hn (mem_filter.mpr ⟨hh,v,mem_filter.mpr ⟨mem_univ _,hx⟩,hv⟩)
  have hc := card_le_card hs
  have hi := incidentSupport_small (hcard.trans_lt hx)
  have hd := card_sdiff_add_card_eq_card
    (show incidentSupport F Y ⊆ occupied F from filter_subset _ _)
  have ho := h.support_size
  have ht := thirteen_fifths G
  change 3 * packingNumber G + _ ≤ _ at ho
  have hh : 8 * coveringNumber G + packingNumber G ≤ 8 * (U x).edges.card := by omega
  have hv := (Nat.cast_le (α := ℝ)).mpr hh
  push_cast at hv
  linarith only [hv,(U x).pays]

end PaidHeads
end
end Tuza
