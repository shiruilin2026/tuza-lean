import Tuza.ScarceMatching

/-! # Shared-red duties and the net bill at the two-option class

The set of priority comparisons may be any subset of the shared-red
contacts. Every other shared contact has a four-unit allowance.
-/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t u v : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


def sharedDuties (C : ColorPlan G F) (S : Finset (Sym2 V)) (f g : Sym2 V) :=
  univ.filter fun p => ∃ T r, C.PriorityJoin S T f p r ∧ C.ExteriorOption g r

theorem PriorityJoin.basic (W : C.PriorityJoin S T f p r) (hf : IsFeasible (triangles G) F) :
    C.BasicKey f r := ⟨W.outer,p,C.single_nonbase hf W.right W.second,W.contact⟩

include h in
theorem shared_tests (C : ColorPlan G F) (S : Finset (Sym2 V)) (f g : Sym2 V) :
    C.Tests f (C.sharedDuties S f g) := by
  intro p hp
  obtain ⟨_,_,J,_⟩ := (mem_filter.mp hp).2
  exact ⟨C.single_edge_blue h.feasible J.right J.second,_,.inl J.outer,J.contact⟩

theorem shared_disjoint (C : ColorPlan G F) (S : Finset (Sym2 V)) (f g : Sym2 V) :
    Disjoint (C.sharedDuties S f g) (C.matchB S f g) := by
  refine disjoint_left.mpr fun _ hp hq => ?_
  obtain ⟨_,_,J,H⟩ := (mem_filter.mp hp).2
  obtain ⟨_,_,_,J',_,hn⟩ := (mem_filter.mp hq).2
  have ht := J.contact
  have ht' := J'.contact
  rw [pair_comm] at ht ht'
  exact hn (partner_of_same_red ht ht' ▸ H)

variable {Q R : Finset (Sym2 V)}

omit [DecidableEq V] in
theorem split_protect (π : Order V) (hfg : f ≠ g) (hf : f ∈ Q) (hg : g ∈ R)
    (hT : f ∈ T) (hU : g ∈ T) : splitDuty f R π T k ∨ splitDuty g Q π T k := by
  rcases lt_or_gt_of_ne (fun he => hfg (Credits.Priority.key_injective π he)) with h|h
  · exact .inr ⟨_,mem_filter.mpr ⟨hf,h⟩,hT⟩
  exact .inl ⟨_,mem_filter.mpr ⟨hg,h⟩,hU⟩

include h in
theorem shared_count (C : ColorPlan G F) (S : Finset (Sym2 V)) (f g : Sym2 V) :
    (C.sharedDuties S f g).card ≤ (C.exteriorOptions g \ C.exteriorOptions f).card := by
  let : Nonempty (Sym2 V) := ⟨f⟩
  have H p (hp : p ∈ C.sharedDuties S f g) := (mem_filter.mp hp).2
  choose! T r J H' using H
  refine card_le_card_of_injOn r ?_ ?_
  · intro p hp
    refine mem_sdiff.mpr ⟨mem_exteriorOptions.mpr (H' p hp),?_⟩
    intro hq
    exact C.basic_not_base h (J p hp).left (J p hp).first ((J p hp).basic h.feasible)
      (mem_exteriorOptions.mp hq).2
  intro p hp q hq he
  have H₁ := (J p hp).contact
  rw [he] at H₁
  exact partner_of_same_red H₁ (J q hq).contact

include h hi

theorem Scarce.B_counts (A : C.Scarce S f g m) (hg : (C.exteriorOptions g).card = 2) :
    (C.exteriorOptions f).card + (C.sharedDuties S f g).card ≤ 2 := by
  obtain ⟨k,l,hne,heq⟩ := card_eq_two.mp hg
  have hk := mem_exteriorOptions.mp (show k ∈ C.exteriorOptions g by simp [heq])
  have hl := mem_exteriorOptions.mp (show l ∈ C.exteriorOptions g by simp [heq])
  have hs : C.exteriorOptions f ⊆ C.exteriorOptions g := by
    intro r hr
    rw [heq,mem_insert,mem_singleton]
    exact C.base_pair_limit h hi A.single A.first A.second A.fg
      (mem_exteriorOptions.mp hr).2 hk.2 hl.2 hne
  have hc := C.shared_count h S f g
  rw [card_sdiff_of_subset hs] at hc
  have := card_le_card hs
  omega

theorem Scarce.B_plan (A : C.Scarce S f g m) (K : C.BlockKit) (I : C.RegularIndex) (P : I.Plans)
    (hg : (C.exteriorOptions g).card = 2) (hm : C.fullTriangles m = ∅)
    (hQ : Q ⊆ C.sharedDuties S f g) :
    K.WeakPlan S f (splitDuty f (Q ∪ C.matchB S f g))
      (86 - (4 * (((C.sharedDuties S f g \ Q).card : ℚ) + (I.unshared P S f g).card) + 2)) := by
  have W := OptionSide.of_count A.second A.single A.fg.symm A.blank
    (by rw [← card_exteriorOptions A.single A.second]; exact hg.ge)
  have ht : C.Tests f (Q ∪ C.matchB S f g) :=
    Tests.union (fun q hq => C.shared_tests h S f g q (hQ hq)) (C.matchB_tests h S f g)
  have hc := A.B_counts h hi hg
  have hz := W.match_bound h hi
  have hn := W.combined_bound h hi I P
  have hu := card_le_card hQ
  have hj := card_union_le Q (C.matchB S f g)
  apply (A.B_priority h hi K hg hm ht (by omega)).restrict
  · have hd : (((C.sharedDuties S f g \ Q).card : ℚ) + (I.unshared P S f g).card) +
        (C.exteriorOptions f).card + (Q ∪ C.matchB S f g).card ≤ 4 := by
      exact_mod_cast (show ((C.sharedDuties S f g \ Q).card + (I.unshared P S f g).card) +
        (C.exteriorOptions f).card + (Q ∪ C.matchB S f g).card ≤ 4 by
          rw [card_sdiff_of_subset hQ]; omega)
    linarith only [hd]
  exact fun _ _ _ _ _ hh => hh

theorem Scarce.L_plan (A : C.Scarce S f g m) (K : C.BlockKit)
    (hg : (C.exteriorOptions g).card = 1) (hm : C.fullTriangles m = ∅)
    (L : C.PriorityL S f g r) :
    K.WeakPlan S f (splitDuty f (C.matchL S f)) (86 - 5*4) :=
  A.L_priority h hi K hg hm L (C.matchL_tests h S f) (L.match_bound h hi)


end
end Tuza.ColorPlan

