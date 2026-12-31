import Tuza.LateHall
import Tuza.LateFourCharge

/-! # Actual full-list costs with one to three exterior options (§21) -/
namespace Tuza.ColorPlan.BlockKit
open Finset Sym2
open Credits (bit)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k r s t a b p q d l j m : Sym2 V}
    {u v w x y z α : V} (h : IsFeasible (triangles G) F) (K : C.BlockKit)


open Tuza.Requests (anyAct demand_rate)
open Tuza.Credits (halfPow)
open Tuza.Tickets (mass)

theorem full_tests (C : ColorPlan G F) (e : Sym2 V) :
    ∃ A : Finset (Sym2 V), C.Tests e A ∧ A.card ≤ (C.fullTriangles e).card ∧
      ∀ T ∈ C.fullTriangles e, ∃ p ∈ A, p ∈ T := by
  have hu (T : C.fullTriangles e) : ∃ p ∈ T.val, C.Trial e p := by
    obtain ⟨T, ht⟩ := T
    obtain ⟨ht, p, hp, r, hr, rfl⟩ := C.mem_fullTriangles.mp ht
    exact ⟨p, by simp, hp, _, hr, ht⟩
  choose p hm hp using hu
  refine ⟨univ.image p, ?_, ?_, fun T ht =>
    ⟨_, mem_image_of_mem _ (mem_univ ⟨T, ht⟩), hm ⟨T, ht⟩⟩⟩
  · intro a ha
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    exact hp x
  exact card_image_le.trans (by simp)

include h in
theorem by_length (hs : {S} ∈ F) (he : e ∈ S) {n : ℕ} (hn : (C.fullTriangles e).card ≤ n) :
    K.TailBudget S (fun d _ _ => d = e) (22 * (1 - halfPow n)) := by
  classical
  obtain ⟨A, D, hA, hall⟩ := full_tests C e
  refine ⟨fun c _ => if anyAct e A c then {e} else ∅, ?_, ?_⟩
  · intro c σ T d k I hd hu
    subst d
    obtain ⟨p, hp, ht⟩ := hall _ I.full
    have ha : anyAct e A c := ⟨p, hp, (I.unpaid hu).1, Bool.eq_false_iff.mpr
      (fun hh => hu ⟨_, ht, .inl ⟨(D p hp).blue, hh⟩⟩)⟩
    exact not_disjoint_iff.mpr ⟨_, I.demand_mem, by simp [ha]⟩
  have heq (c) : ((if anyAct e A c then ({e} : Finset _) else ∅).card : ℚ) =
      bit (anyAct e A c) := by by_cases ha : anyAct e A c <;> simp [ha]
  simp only [heq, Fintype.expect_const]
  have hu := demand_rate h (h.occupied_edges (IsFeasible.single_sub hs he)) D
  unfold mass at hu
  linarith only [hu, Credits.halfPow_anti (hA.trans hn)]

end
end Tuza.ColorPlan.BlockKit

namespace Tuza.ColorPlan.ShortDuo
open Finset Sym2
open Tuza.Credits (halfPow)
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k r s a : Sym2 V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
    (K : C.BlockKit) (D : C.ShortDuo S e f g r s)
include D h

theorem empty_tail (hg : C.fullTriangles g = ∅) : K.TailCost S S 44 := by
  have he := K.one_demand (S := S) (h.feasible.occupied_edges
    (IsFeasible.single_sub D.single D.left))
  have hf := K.one_demand (S := S) (h.feasible.occupied_edges
    (IsFeasible.single_sub D.single D.right))
  apply (he.union hf).all _ (by norm_num)
  intro T p m I
  have hp := I.2.2.1
  by_contra! hn
  have hc : p = g := by
    have H := triangles_triple G _ ((h.feasible.valid _ D.single).subset (mem_singleton_self _))
    have hu : S = {e, f, g} := (eq_of_subset_of_card_le
      (insert_subset D.left (insert_subset D.right (singleton_subset_iff.mpr D.third)))
      (by simp [card_insert_of_notMem, D.ef, D.eg, D.fg, H])).symm
    rw [hu, mem_insert, mem_insert, mem_singleton] at hp
    exact (hp.resolve_left hn.1).resolve_left hn.2
  subst p
  exact notMem_empty _ (hg ▸ I.full)

omit D
variable (M : C.ShortDuo S e f g r r) (H : C.ExteriorOption g k) (A : C.BaseKey e a)
include M H A hinj

theorem one_tail : K.TailCost S S (209/4) := by
  have he := (card_le_card (M.third_option h H (M.old_ne h H.2))).trans (card_union_le _ _)
  rw [M.count_first] at he
  have ha := at_most_two h hinj M.single M.left M.third M.eg H.2
  have hf : (C.fullTriangles f).card = 1 := by
    rw [M.fixed_second h hinj H A, M.swap.count_first]
  have hu := (K.by_length h.feasible M.single M.left (show _ ≤ 3 by omega)).union
    ((K.by_length h.feasible M.single M.right hf.le).union
      (K.one_demand (h.feasible.occupied_edges (IsFeasible.single_sub M.single M.third))))
  apply hu.all _ (by decide +kernel)
  intro T p t I
  have hp := I.2.2.1
  rwa [M.face h, mem_insert, mem_insert, mem_singleton] at hp

theorem two_tail (hc : 2 ≤ (C.exteriorOptions e).card + (C.exteriorOptions g).card) :
    K.TailCost S S (187/4) := by
  obtain ⟨hg, he, hf⟩ := M.extra_length h hinj H A hc
  have hu := (K.by_length h.feasible M.single M.left he).union
    ((K.by_length h.feasible M.single M.right hf.le).union
      (K.by_length h.feasible M.single M.third hg))
  apply hu.all _ (by decide +kernel)
  intro T p t I
  have hp := I.2.2.1
  rwa [M.face h, mem_insert, mem_insert, mem_singleton] at hp

theorem three_tail (hc : (C.exteriorOptions e).card + (C.exteriorOptions g).card = 3) :
    K.TailCost S S 44 := by
  obtain ⟨hl, hg, he, hf⟩ := M.triple_length h hinj H A hc
  have use (i j : ℕ) (he : (C.fullTriangles e).card ≤ i) (hg : (C.fullTriangles g).card ≤ j)
      (hc : 22 * (1 - halfPow i) + (22 * (1 - halfPow 1) + 22 * (1 - halfPow j)) ≤ 44) :
      K.TailCost S S 44 := by
    have hu := (K.by_length h.feasible M.single M.left he).union
      ((K.by_length h.feasible M.single M.right hf.le).union
        (K.by_length h.feasible M.single M.third hg))
    apply hu.all _ hc
    intro T p t I
    have hp := I.2.2.1
    rwa [M.face h, mem_insert, mem_insert, mem_singleton] at hp
  by_cases hh : (C.fullTriangles g).card ≤ 1
  · exact use 3 1 he hh (by decide +kernel)
  exact use 2 2 (by omega) hg (by decide +kernel)

theorem few_total (n : ℕ) (hn : n = (C.exteriorOptions e).card + (C.exteriorOptions g).card)
    (hs : n ≤ 3) : K.TailCost S S (86 - (n * (27/4) + 2 * (43/4))) := by
  have hm : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hm with rfl|rfl|rfl|rfl
  · exact (M.one_tail h hinj K H A).weaken (by norm_num)
  · exact (M.one_tail h hinj K H A).weaken (by norm_num)
  · exact (M.two_tail h hinj K H A hn.le).weaken (by norm_num)
  exact (M.three_tail h hinj K H A hn.symm).weaken (by norm_num)

end Tuza.ColorPlan.ShortDuo
