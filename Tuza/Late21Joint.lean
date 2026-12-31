import Tuza.Late21Residual

/-! # Combining repeated-red groups with the solo G installation

A group may contain many late nominations. The singles are disjoint
from the clients with two scarce recipients, even when both collections
use the same released book. All their nominations are pooled. -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open Tuza.Requests (act buy mem_buy Gpayment Gsecond twoRed)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {e f g r t k l p q : Sym2 V}
    {a x y u v w z : V} {K : C.BlockKit} {b : Bool} {c : V → Bool} {σ : C.B → Fin 3}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


namespace LatePair
variable {E U D : Finset (Edges V)} {q n : ℝ}

theorem RequestAccount.extend_closed (A : RequestAccount C E U q n) (B : Account C D)
    (hd : Disjoint E D) :
    RequestAccount C (E ∪ D) U (q + 86 * D.card) (n + 3/2 * D.card) := by
  obtain ⟨P,Y,v,hP,hY,hv,hE⟩ := A
  obtain ⟨Q,Z,w,hQ,hZ,hw,hD⟩ := B
  let charge (S : Edges V) := if hs : S ∈ E then (P ⟨S,hs⟩).fee
    else if hs : S ∈ D then (Q ⟨S,hs⟩).fee else 0
  have hp : ∀ i : ↥(E ∪ D), ∃ H : C.TicketSite i.val,
      (∀ j, (H.request j).role = .late ∧ (H.request j).paired = false) ∧
      H.fee = charge i.val ∧
      ∀ (K : C.BlockKit) b σ c T f k, C.Incidence i.val T f k → ¬K.secured b σ c T →
        Disjoint T (Y b σ c ∪ Z b σ c) → H.Due T b c ∨ T ∈ U := by
    intro i
    rcases mem_union.mp i.property with hi|hi
    · refine ⟨_, hP ⟨_,hi⟩, by simp [charge,hi],?_⟩
      exact fun K b σ c T f k I hn hx =>
        hE K b σ c ⟨_,hi⟩ T f k I hn (hx.mono_right subset_union_left)
    refine ⟨_, hQ ⟨_,hi⟩, by simp [charge,hi,disjoint_left.mp hd.symm hi],?_⟩
    exact fun K b σ c T f k I hn hx =>
      .inl (hD K b σ c ⟨_,hi⟩ T f k I hn (hx.mono_right subset_union_right))
  choose H hh hr hc using hp
  refine ⟨H,_,_,hh,hY.union hZ,?_,fun K b σ c i => hc i K b σ c⟩
  have he : (∑ S ∈ E, charge S) = ∑ i, (P i).fee := by
    rw [← sum_coe_sort E charge]
    exact sum_congr rfl fun i _ => by simp [charge,i.property]
  have ht : (∑ S ∈ D, charge S) = ∑ i, (Q i).fee := by
    rw [← sum_coe_sort D charge]
    exact sum_congr rfl fun i _ => by simp [charge,i.property,disjoint_left.mp hd.symm i.property]
  rw [C.tally_add,sum_congr rfl (fun i _ => hr i),sum_coe_sort _ charge,sum_union hd,he,ht,
    Rat.cast_add]
  linarith only [hv,hw]

end LatePair

namespace RegularIndex
variable (X : C.RegularIndex) (P : X.Plans) (K : C.BlockKit)
    {E : Finset (Edges V)} (he : E ⊆ X.residual21.image X.entry)

include he in
theorem post_disjoint21 : Disjoint X.gGroup21 E := by
  refine disjoint_left.mpr fun S hs hS => ?_
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (he hS)
  exact (mem_filter.mp hi).2 hs

include h hi P he in
theorem joint_solution21 [Nonempty V] (B : LatePair.Account C E)
    (ho : Disjoint E C.scarceSites) :
    ∃ (A : C.Corrections K) (R : Repairs G F), A.Buys X.moveReds ∧
      Cut.IntegerBill 21 (5 * packingNumber G) (fun x => A.count true (Cut.color x)) ∧
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 +
        3 / 2 * X.fanMembers.card + 4 * X.zGroup19.card + 21/2 * X.dGroup19.card +
        9/2 * X.gGroup21.card ≤
       86 * (singleCount F : ℝ) + (X.debt21 (X.gGroup21 ∪ E) + 14 * C.release.card +
         30 * X.moveSites.card) + 44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  obtain ⟨U,hu,hr⟩ := G21Site.submit h hi X.gChoice21
  let R (j : X.gGroup21 × Bool) := (X.gChoice21 j.1).request j.2
  have hd := X.post_disjoint21 he
  have ht : X.gGroup21 ∪ E ⊆ X.residual19.image X.entry :=
    union_subset X.gSub21 (he.trans (image_mono _ (filter_subset _ _)))
  refine X.extend21 h hi P K R (hu.extend_closed B hd)
    (disjoint_union_left.mpr ⟨G21Site.disjoint h X.gChoice21,ho⟩) ?_ ht ?_ ?_
  · intro T ht
    obtain ⟨i,b,hb⟩ := hr T ht
    exact ⟨(i,b),hb⟩
  · rw [card_union_of_disjoint hd,Nat.cast_add]
    linarith only [Nat.cast_nonneg (α := ℝ) X.gGroup21.card,Nat.cast_nonneg (α := ℝ) E.card]
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,Nat.cast_mul,Nat.cast_ofNat,
    card_union_of_disjoint hd,Nat.cast_add]
  linarith

end RegularIndex
end
end Tuza.ColorPlan
