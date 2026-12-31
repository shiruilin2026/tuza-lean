import Tuza.Unified21Estimate

/-! # Additional Z clients outside the mixed G installation

A fan in the pending set with two main-group destinations has a local
long purchase of cost 58. Previously selected Z clients are left in
their original batch. At every new client at least one of the two
recipients is a Y or K member, giving cost at most 79 in total. -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (X : C.RegularIndex)

theorem MainZ21.external (A : X.MainZ21 S) (hn : ¬Nonempty (C.Z19Site S)) :
    ∃ b, (A.request b).dest.val ∉ C.scarceSites := by
  by_contra! hp
  exact hn ⟨A.a,A.x,A.y,A.u,A.shape,A.fan,
    ⟨_,hp false⟩,A.left.second,⟨_,hp true⟩,A.right.second⟩

def extraZ21 := (X.pending \ (X.zSites19 ∪ X.dSites19)).filter fun i =>
  Nonempty (X.MainZ21 (X.entry i))
def fanGroup21 := X.extraZ21.image X.entry

theorem extra_cardZ21 : X.fanGroup21.card = X.extraZ21.card :=
  card_image_of_injective _ X.entry.injective

theorem extra_subZ21 : X.extraZ21 ⊆ X.pending \ (X.zSites19 ∪ X.dSites19) := filter_subset _ _

def fanChoice21 (i : X.fanGroup21) : X.MainZ21 i.val := by
  apply Classical.choice
  obtain ⟨j,hj,hji⟩ := mem_image.mp i.property
  rw [← hji]
  exact (mem_filter.mp hj).2

def fanSenders21 (i : X.fanGroup21) := (X.fanChoice21 i).toMainPair21
def fanRequests21 := MainPair21.orders X.fanSenders21

theorem no_scarceZ21 (hi : S ∈ X.fanGroup21) : ¬Nonempty (C.Z19Site S) := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  obtain ⟨hh,hn⟩ := mem_sdiff.mp (X.extra_subZ21 hj)
  exact fun hZ => hn (mem_union_left _ (mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨hh,fun hd => hn (mem_union_right _ hd)⟩,hZ⟩))

open MixedReceipts

theorem fan_external21 : X.fanGroup21.card ≤ (MixedReceipts.outside X.fanRequests21).card := by
  refine MainPair21.count_external X.fanSenders21 (Subset.refl _) ?_
  intro i hi
  exact (X.fanChoice21 i).external X (X.no_scarceZ21 hi)

theorem fan_rate21 :
    58 * X.fanGroup21.card + 9 * Fintype.card (fans X.fanRequests21) +
      12 * Fintype.card (rest X.fanRequests21) - KRequest19.refund (book X.fanRequests21) +
      7 * X.fanGroup21.card ≤ 86 * (X.fanGroup21.card : ℝ) := by
  have hh := receipt_bound X.fanRequests21
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe (s := X.fanGroup21),
    Nat.cast_mul,Nat.cast_ofNat] at hh
  linarith only [hh,(Nat.cast_le (α := ℝ)).mpr X.fan_external21]

include h in
theorem fan_account21 :
    ∃ U, LatePair.RequestAccount C X.fanGroup21 U (58 * X.fanGroup21.card) X.fanGroup21.card ∧
      ∀ T ∈ U, (∃ i, (y X.fanRequests21 i).contact = T) ∨
        ∃ j, (book X.fanRequests21 j).contact = T := by
  obtain ⟨U,hU,hr⟩ := MainPair21.submit X.fanSenders21 (q := 58)
    (fun i => (X.fanChoice21 i).local_payment h)
  refine ⟨U,hU,?_⟩
  intro T hT
  obtain ⟨j,rfl⟩ := hr T hT
  exact MixedReceipts.routed X.fanRequests21 j

include h hi in
theorem fan_not_pending21 (hj : i ∈ X.extraZ21) : i ∉ X.pagePending := by
  obtain ⟨A⟩ := (mem_filter.mp hj).2
  exact fun hp => (mem_filter.mp hp).2 (X.fan_kept h hi A.shape A.fan)

variable [Nonempty V]
def fullMixed21 := X.mixedGroup21 ∪ X.fanGroup21

include h hi in
theorem fan_disjoint21 : Disjoint X.mixedGroup21 X.fanGroup21 := by
  refine disjoint_left.mpr fun S hs hS => ?_
  obtain ⟨i,hi',rfl⟩ := mem_image.mp (X.mixed_sub21 hs)
  obtain ⟨j,hj,he⟩ := mem_image.mp hS
  obtain rfl := X.entry.injective he
  exact X.fan_not_pending21 h hi hj (mem_sdiff.mp hi').1

include h hi in
theorem full_sub21 :
    X.fullMixed21 ⊆ (X.pending \ (X.zSites19 ∪ X.dSites19)).image X.entry := by
  refine union_subset (X.mixed_sub21.trans (image_mono X.entry ?_))
    (image_mono X.entry X.extra_subZ21)
  intro i hi'
  have hm := X.residual_out19 h hi hi'
  rw [X.otherSites19] at hm
  exact mem_sdiff.mpr ⟨X.page_pending_sub (mem_sdiff.mp hi').1,(mem_sdiff.mp hm).2⟩

end
end Tuza.ColorPlan.RegularIndex
