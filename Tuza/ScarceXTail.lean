import Tuza.ScarceTail
import Tuza.CreditsPrices

/-! # Tail budgets at the two side demands of type X -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t u v : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

open Credits (halfPow boundedNet)
open Tickets (mass)

namespace SplitBases
variable (A : C.SplitBases S f g m k l)
    (B : C.BasicKey f p) (hk : p ≠ k) (hl : p ≠ l)
include A h hi B hk hl

theorem closed_tail (K : C.BlockKit) (hg : C.exteriorOptions g = ∅)
    (hm : C.exteriorOptions m = ∅) : K.TailCost S {g,m} (55/2) := by
  have hg' := card_exteriorOptions (C := C) A.single A.second
  have hm' := card_exteriorOptions (C := C) A.single A.last
  rw [hg,card_empty] at hg'
  rw [hm,card_empty] at hm'
  have H := tail_full K S h.feasible (A.blank g A.second A.fg.symm)
  have J := tail_full K S h.feasible (A.blank m A.last A.fm.symm)
  rw [← hg',Nat.cast_zero,add_zero] at H
  rw [← hm',Nat.cast_zero,add_zero] at J
  have hv := A.toScarce.active h
  rcases A.side_counts h hi B hk hl with ⟨hg,hm⟩|hg|hm
  · exact (H.union J).weaken (by
      have h₁ : ((C.fullTriangles g).card : ℚ) ≤ 2 := by exact_mod_cast hg
      have h₂ : ((C.fullTriangles m).card : ℚ) ≤ 2 := by exact_mod_cast hm
      linarith only [h₁,h₂])
  · exact (H.union (tail_crossing K S hv.2.2)).weaken (by norm_num [hg])
  · exact ((tail_crossing K S hv.2.1).union J).weaken (by norm_num [hm])

theorem open_tail (K : C.BlockKit) (ho : k ∉ extended G F) (hp : l ∉ extended G F) :
    K.TailCost S {g,m} (33/2 + 11/4 *
      ((C.exteriorOptions g).card + (C.exteriorOptions m).card : ℚ)) := by
  have hg := mem_exteriorOptions.mpr (show C.ExteriorOption g k from ⟨ho,A.left⟩)
  have hm := mem_exteriorOptions.mpr (show C.ExteriorOption m l from ⟨hp,A.right⟩)
  have hu : C.exteriorOptions g ∪ C.exteriorOptions m = {k,l} := by
    refine Subset.antisymm (union_subset (A.option_subset h hi) ?_)
      (insert_subset (mem_union_left _ hg) (singleton_subset_iff.mpr (mem_union_right _ hm)))
    rw [pair_comm]
    exact A.swap.option_subset h hi
  apply (A.toScarce.tail_shared h K (A.two_outer h hi B hl ho hp)
    (A.swap.two_outer h hi B hk hp ho)).weaken
  rw [hu]
  have he : (∑ r ∈ C.exteriorOptions g ∩ C.exteriorOptions m, mass (sharedOnly g m {k,l} r)) =
      ((C.exteriorOptions g ∩ C.exteriorOptions m).card : ℚ) * (1/16) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun r hr => ?_
    obtain ⟨hr,hr'⟩ := mem_inter.mp hr
    have H := mem_exteriorOptions.mp hr
    have J := mem_exteriorOptions.mp hr'
    rcases A.classes h hi H.2 with rfl|rfl
    · exact A.toScarce.only_mass h H J (.inr ⟨hp,A.right⟩) A.diff
    rw [pair_comm]
    exact A.toScarce.only_mass h H J (.inl ⟨ho,A.left⟩) A.diff.symm
  rw [he]
  have hc := card_union_add_card_inter (C.exteriorOptions g) (C.exteriorOptions m)
  rw [hu,card_pair A.diff] at hc
  have h₁ := A.option_small h hi
  have h₂ := A.swap.option_small h hi
  have h₃ := card_pos.mpr (show (C.exteriorOptions g).Nonempty from ⟨_,hg⟩)
  have h₄ := card_pos.mpr (show (C.exteriorOptions m).Nonempty from ⟨_,hm⟩)
  have ht : (2 : ℚ) + (C.exteriorOptions g ∩ C.exteriorOptions m).card =
      (C.exteriorOptions g).card + (C.exteriorOptions m).card := by exact_mod_cast hc
  interval_cases (C.exteriorOptions g).card <;> interval_cases (C.exteriorOptions m).card <;>
    norm_num [halfPow] at ht ⊢ <;> linarith only [ht]

omit hl in
theorem mixed_tail (K : C.BlockKit) (ho : k ∉ extended G F) (hp : l ∈ extended G F) :
    K.TailCost S {g,m} (22 + 11/2 *
      ((C.exteriorOptions g).card + (C.exteriorOptions m).card : ℚ)) := by
  have hg := mem_exteriorOptions.mpr (show C.ExteriorOption g k from ⟨ho,A.left⟩)
  have J := tail_full K S h.feasible (A.blank m A.last A.fm.symm)
  rw [← card_exteriorOptions (C := C) A.single A.last] at J
  by_cases hm : (C.exteriorOptions m).Nonempty
  · obtain ⟨q,hq⟩ := hm
    have M := mem_exteriorOptions.mp hq
    obtain rfl := (A.swap.classes h hi M.2).resolve_left (ne_of_mem_of_not_mem hp M.1).symm
    have H := tail_full K S h.feasible (A.blank g A.second A.fg.symm)
    rw [← card_exteriorOptions (C := C) A.single A.second] at H
    apply (H.union J).weaken
    rw [full_of_no_plain h.feasible (A.toScarce.no_plain h B M hk),A.swap.off_outer h B hk ho]
    have h₁ : ((C.baseTriangles g).card : ℚ) ≤ 2 := by exact_mod_cast A.base_small h hi
    have h₂ : ((C.baseTriangles m).card : ℚ) ≤ 2 := by exact_mod_cast A.swap.base_small h hi
    linarith only [h₁,h₂]
  obtain ⟨h₁,h₂⟩ := A.mixed_single h hi B hk ho (not_nonempty_iff_eq_empty.mp hm)
  apply ((tail_crossing K S (A.toScarce.active h).2.1).union J).weaken
  rw [h₁,h₂,Nat.cast_one]
  have h₃ : (1 : ℚ) ≤ (C.exteriorOptions g).card := by
    exact_mod_cast card_pos.mpr (show (C.exteriorOptions g).Nonempty from ⟨_,hg⟩)
  linarith only [h₃]

omit h hi A B hk hl in
private theorem mixed_budget {a b : ℕ} (hb : 1 ≤ b) (hu : b + a ≤ 2) (j : ℕ) :
    22 + boundedNet (halfPow a) (39/4) j + 27/4 * b + (22 + 11/2 * b) ≤ 86 := by
  have H := Credits.class_X a j (by omega)
  have ha : a ≤ 1 := by omega
  have h₁ : b ≤ 2 := by omega
  interval_cases a <;> interval_cases b <;> first | omega | (norm_num at H ⊢; linarith only [H])

omit h hi A B hk hl in
private theorem open_budget {a b : ℕ} (hb : 2 ≤ b) (hu : b + a ≤ 4) (j : ℕ) :
    22 + boundedNet (halfPow a) (39/4) j + 27/4 * b + (33/2 + 11/4 * b) ≤ 86 := by
  have H := Credits.class_X a j (by omega)
  have ha : a ≤ 2 := by omega
  have h₁ : b ≤ 4 := by omega
  interval_cases a <;> interval_cases b <;> first | omega | (norm_num at H ⊢; linarith only [H])

/-- With a dispensable basic contact, all the off-f demands can
be bought on tails within the head budget net of incoming requests. -/
theorem side_price (K : C.BlockKit) (j : ℕ)
    (hb : 1 ≤ (C.exteriorOptions g).card + (C.exteriorOptions m).card) :
    ∃ q, K.TailCost S {g,m} q ∧
      22 + boundedNet (halfPow (C.sharedKeys f k l).card) (39/4) j +
        27/4 * ((C.exteriorOptions g).card + (C.exteriorOptions m).card : ℚ) + q ≤ 86 := by
  by_cases ho : k ∉ extended G F
  · by_cases hp : l ∉ extended G F
    · have hg : 0 < (C.exteriorOptions g).card :=
        card_pos.mpr ⟨k,mem_exteriorOptions.mpr ⟨ho,A.left⟩⟩
      have hm : 0 < (C.exteriorOptions m).card :=
        card_pos.mpr ⟨l,mem_exteriorOptions.mpr ⟨hp,A.right⟩⟩
      exact ⟨_,A.open_tail h hi B hk hl K ho hp,by
        simpa only [Nat.cast_add] using open_budget (by omega) (A.four h hi) j⟩
    push Not at hp
    exact ⟨_,A.mixed_tail h hi B hk K ho hp,by
      simpa only [Nat.cast_add] using mixed_budget hb (A.one_outer h hi hp) j⟩
  push Not at ho
  have hp : l ∉ extended G F := by
    intro hn
    have hg : C.exteriorOptions g = ∅ := by
      refine eq_empty_of_forall_notMem fun r hr => ?_
      obtain ⟨ht,hr⟩ := mem_exteriorOptions.mp hr
      rcases A.classes h hi hr with rfl|rfl <;> contradiction
    have hm : C.exteriorOptions m = ∅ := by
      refine eq_empty_of_forall_notMem fun r hr => ?_
      obtain ⟨ht,hr⟩ := mem_exteriorOptions.mp hr
      rcases A.swap.classes h hi hr with rfl|rfl <;> contradiction
    simp [hg,hm] at hb
  have H := A.swap.mixed_tail h hi B hl K hp ho
  rw [pair_comm m g,add_comm ((C.exteriorOptions m).card : ℚ)] at H
  have J := A.swap.one_outer h hi ho
  rw [add_comm (C.exteriorOptions m).card,sharedKeys,pair_comm l k] at J
  exact ⟨_,H,by simpa only [Nat.cast_add,sharedKeys] using mixed_budget hb J j⟩

end SplitBases


end
end Tuza.ColorPlan

