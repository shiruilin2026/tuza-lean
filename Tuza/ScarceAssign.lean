import Tuza.ScarceEligible
import Tuza.ScarceLocal

/-! # Joint order and prepayment charges at the priority sites (§20) -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t u v : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


namespace RegularIndex
variable (I : C.RegularIndex) (P : I.Plans)
    (hv : IsFeasible (triangles G) F)

def priorityFee (S : Finset (Sym2 V)) (f : Sym2 V) :=
  I.totalOrders P (I.headOrders S f (I.outerNeighbors S f) hv)

def sharedOrders (S : Finset (Sym2 V)) (f g : Sym2 V) :=
  (C.sharedDuties S f g).filter fun p => ∃ n ∈ I.enabledBasic P S f, p ∈ I.single n

include h hi

theorem fee_bound :
    I.priorityFee P hv S f ≤ 4 * ∑ z ∈ I.enabledBasic P S f, P.p z := by
  rw [priorityFee,I.headOrders_total h hi P S f _ hv (fun _ hz => I.outerNeighbor_site hz hv)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [outerNeighbors,enabledBasic,sum_filter,sum_filter]
  apply sum_le_sum
  intro n _
  split
  · rename_i H
    obtain ⟨_,_,J⟩ := H
    split
    · exact le_rfl
    rename_i hn
    exact le_of_not_gt fun hp => hn ⟨hp,_,_,J.common hv,J.outer⟩
  split
  · exact (P.p_bounds n).1
  exact le_rfl

theorem fee_count :
    I.priorityFee P hv S f ≤ 4 * (I.enabledBasic P S f).card := by
  refine le_trans (I.fee_bound h hi P hv) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  simpa using sum_le_sum (s := I.enabledBasic P S f) (fun z _ => (P.p_bounds z).2)

omit hi in
theorem shared_count :
    (I.enabledBasic P S f).card ≤
      (I.sharedOrders P S f g).card + (I.unshared P S f g).card := by
  let N := I.enabledBasic P S f \ I.unshared P S f g
  have H (n) (hn : n ∈ N) :
      ∃ p ∈ I.sharedOrders P S f g, p ∈ I.single n := by
    obtain ⟨he,hu⟩ := mem_sdiff.mp hn
    have hf : ¬∀ t ∈ C.exteriorOptions g, ¬I.usesKey S f n t :=
      fun hh => hu (mem_filter.mpr ⟨he,hh⟩)
    push Not at hf
    obtain ⟨t,ht,p,J,ho⟩ := hf
    exact ⟨p,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,_,_,J.join ho,
      mem_exteriorOptions.mp ht⟩,n,he,J.right⟩,J.right⟩
  let : Nonempty (Sym2 V) := ⟨f⟩
  choose! p hp hmem using H
  have hc : N.card ≤ (I.sharedOrders P S f g).card := by
    refine card_le_card_of_injOn p hp ?_
    intro n hn m hm he
    exact I.single_inj (singleton_injective (h.feasible.owner (I.site n).single (I.site m).single
      (show p n ∈ support {I.single n} by simpa using hmem n hn)
      (by rw [he]; simpa using hmem m hm)))
  unfold N at hc
  rw [card_sdiff_of_subset (show I.unshared P S f g ⊆ I.enabledBasic P S f from filter_subset _ _)] at hc
  omega

end RegularIndex

namespace KLabels
variable {D : Finset (Finset (Sym2 V))} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (pre : Finset (Finset (Sym2 V)))
    (I : C.RegularIndex) (P : I.Plans)
    (hd : ∀ T ∈ D, ∀ z, T ≠ I.single z)

def splitB (S : Finset (Sym2 V)) (f g : Sym2 V) :=
  C.sharedDuties S f g \ (I.sharedOrders P S f g ∪ L.sharedK M pre S f g)

theorem splitB_sub : L.splitB M pre I P S f g ⊆ C.sharedDuties S f g := sdiff_subset

include h hd

theorem shared_disjoint :
    Disjoint (I.sharedOrders P S f g) (L.sharedK M pre S f g) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨n,_,hm⟩ := (mem_filter.mp hp).2
  obtain ⟨T,ht,rfl⟩ := mem_image.mp (mem_inter.mp hq).1
  obtain ⟨_,_,B⟩ := L.valid T (L.ask_sub M pre ht)
  exact hd _ (L.ask_sub M pre ht) n (singleton_injective
    (h.feasible.owner B.single (I.site n).single
      (show L.long T ∈ support {T} by simpa using B.first) (by simpa using hm)))

include hi

theorem assigned_B (A : C.Scarce S f g m) (K : C.BlockKit)
    (hg : (C.exteriorOptions g).card = 2) (hm : C.fullTriangles m = ∅) :
    ∃ q : ℚ, K.WeakPlan S f
        (splitDuty f (L.splitB M pre I P S f g ∪ C.matchB S f g)) q ∧
      (q : ℝ) + I.priorityFee P h.feasible S f + (L.pay M pre S f : ℝ) ≤ 86 := by
  let Q := L.splitB M pre I P S f g
  have W := OptionSide.of_count A.second A.single A.fg.symm A.blank
    (by rw [← card_exteriorOptions A.single A.second]; exact hg.ge)
  have hc : (C.sharedDuties S f g \ Q).card =
      (I.sharedOrders P S f g).card + (L.sharedK M pre S f g).card := by
    have hs : I.sharedOrders P S f g ∪ L.sharedK M pre S f g ⊆ C.sharedDuties S f g :=
      union_subset (filter_subset _ _) inter_subset_right
    rw [← card_union_of_disjoint (L.shared_disjoint h M pre I P hd)]
    exact congrArg Finset.card (Finset.sdiff_sdiff_eq_self hs)
  have hk := (Rat.cast_le (K := ℝ)).mpr (L.B_pay h hi M pre W)
  have hh : ((I.enabledBasic P S f).card : ℝ) ≤
      (I.sharedOrders P S f g).card + (I.unshared P S f g).card := by
    exact_mod_cast I.shared_count h P
  refine ⟨_,A.B_plan h hi K I P hg hm (L.splitB_sub M pre I P),?_⟩
  rw [show L.splitB M pre I P S f g = Q from rfl,hc]
  push_cast at hk ⊢
  have hu : 0 ≤ ((L.sharedK M pre S f g).card : ℝ) := by positivity
  linarith only [hk,hh,hu,I.fee_count h hi P h.feasible (S := S) (f := f)]

end KLabels


end
end Tuza.ColorPlan

