import Tuza.LateSixContacts
import Tuza.ScarceOrdinary

/-! # Purchases for the third list at different old colors (§21) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k r s t a b p q d l j m : Sym2 V}
    {u v w x y z α : V} (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open Tuza.Credits (bit)
open Tuza.Tickets (mass)
open Tuza.Requests (act)
open scoped BigOperators
noncomputable section

include h in
theorem two_demands (K : C.BlockKit) (hs : {S} ∈ F)
    (he : e ∈ S) (hf : f ∈ S) (hne : e ≠ f)
    (hr : r ∉ extended G F) (ht : {e, a, r} ∈ triangles G) (hu : {f, b, r} ∈ triangles G) :
    K.TailBudget S (fun p t _ => (p = e ∨ p = f) ∧ t = r) (33/2) := by
  classical
  let R (c) := act e a c ∨ act f b c
  refine ⟨fun c _ => if R c then {r} else ∅, ?_, ?_⟩
  · intro c σ T p k I hh hn
    obtain ⟨hp, hk⟩ := hh
    subst k
    have htw : r ∈ T ∧ R c := by
      rcases hp with rfl|rfl
      · exact (I.old_hit ht hr hn).imp_right Or.inl
      exact (I.old_hit hu hr hn).imp_right Or.inr
    exact not_disjoint_iff.mpr ⟨_, htw.1, by simp [htw.2]⟩
  have heq (c) : ((if R c then ({r} : Finset _) else ∅).card : ℚ) = bit (R c) := by
    by_cases hc : R c <;> simp [hc]
  simp only [heq, Fintype.expect_const]
  have hh : mass R = 3/8 := common_red_cost h hs he hf hne ht hu (C := C) (.inl hr)
  unfold mass at hh
  linarith only [hh]

namespace ShortDuo
variable (K : C.BlockKit) (D : C.ShortDuo S e f g r s) (H : C.BaseKey g r)
include h D

theorem different_face : S = {e, f, g} := by
  have hc := triangles_triple G _ ((h.feasible.valid _ D.single).subset (mem_singleton_self _))
  exact (eq_of_subset_of_card_le
    (insert_subset D.left (insert_subset D.right (singleton_subset_iff.mpr D.third)))
    (by simp [card_insert_of_notMem, D.ef, D.eg, D.fg, hc])).symm

include H
theorem no_same : r ≠ s := fun he => D.misses h H (he.symm ▸ D.second.basic.any)

theorem red_pair :
    K.TailBudget S (fun p t _ => (p = e ∨ p = g) ∧ t = r) (33/2) := by
  obtain ⟨hr, _, _, ht⟩ := D.first.basic
  obtain ⟨_, _, _, hu⟩ := (show C.ExteriorOption g r from ⟨hr, H⟩).triangle
  exact two_demands h K D.single D.left D.third D.eg hr ht hu

theorem changed_left_color (I : C.Incidence S T e a) : a = r ∨ C.BaseKey e a := by
  rcases C.incidence_key I with P|A
  · have ho : a ∉ extended G F := by
      by_cases ha : a = s
      · exact ha.symm ▸ D.second.basic.1
      by_cases hr : a = r
      · exact hr.symm ▸ D.first.basic.1
      exact False.elim (C.no_list_triple h D.single D.left D.right D.third D.ef D.eg D.fg
        P D.second.basic.plain (.inr H) ha hr (D.no_same h H).symm)
    exact .inl (D.first.iff.mp (C.exterior_basic h.feasible P.loose ho))
  exact .inr A

theorem gap_color (I : C.Incidence S T g a) : C.BaseKey g a := by
  apply (C.incidence_key I).resolve_left
  intro hp
  have ho : a ∉ extended G F := (D.third_key h (D.no_same h H) hp.any).elim
    (fun he => he.symm ▸ D.first.basic.1) (fun he => he.symm ▸ D.second.basic.1)
  exact D.no_third (C.exterior_basic h.feasible hp.loose ho)

include hinj
theorem two_ends (J : C.BaseKey g s) : K.TailCost S S 33 := by
  apply ((D.red_pair h K H).union (D.swap.red_pair h K J)).all _ (by norm_num)
  intro T p t I
  have hp := I.2.2.1
  rw [D.different_face h, mem_insert, mem_insert, mem_singleton] at hp
  rcases hp with rfl|rfl|rfl
  · have ht := I.full
    rw [(D.both_third h hinj (D.no_same h H) H J).1] at ht
    obtain ⟨_, _, rfl⟩ := D.first.only ht
    exact .inl ⟨.inl rfl, (C.tag_exterior D.first.basic.1 (I.key_of_red h.feasible
      (by simp) (.inl D.first.basic.1))).symm⟩
  · have ht := I.full
    rw [(D.swap.both_third h hinj (D.no_same h H).symm J H).1] at ht
    obtain ⟨_, _, rfl⟩ := D.second.only ht
    exact .inr ⟨.inl rfl, (C.tag_exterior D.second.basic.1 (I.key_of_red h.feasible
      (by simp) (.inl D.second.basic.1))).symm⟩
  exact (D.third_key h (D.no_same h H) I.any).imp
    (fun he => ⟨.inr rfl, he⟩) (fun he => ⟨.inr rfl, he⟩)

variable (Q : C.BaseKey e k)
include Q

theorem third_r (I : C.Incidence S T g a) : a = r := by
  have ha := C.mem_baseKeys.mpr (D.gap_color h H I)
  rw [(D.unique_third h hinj H Q).1, mem_singleton] at ha
  exact ha

theorem left_rk (I : C.Incidence S T e a) : a = r ∨ a = k := by
  rcases D.changed_left_color h H I with he|P
  · exact .inl he
  have hh := (D.different_growth h hinj (D.no_same h H) H).2.1
  rw [← C.card_baseKeys h D.single D.left] at hh
  exact .inr (card_le_one.mp hh _ (C.mem_baseKeys.mpr P) _ (C.mem_baseKeys.mpr Q))

theorem right_required (I : C.Incidence S T f a) (hd : ¬C.Dispensable S T) : a = k := by
  obtain ⟨_, _, _, q, W, rfl, hq, _, hq'⟩ := D.remaining_contact h hinj H Q I.full
  have he := C.tag_unique h.feasible (I.key_of_red h.feasible (by simp) W.red) hq
  exact he.trans (hq'.resolve_right fun hh => hd hh.1)

theorem block_tail : K.HomeCost S (77/2) := by
  obtain ⟨A, hh, hc⟩ := (D.red_pair h K H).union (K.whole_class h.feasible D.single k)
  refine ⟨A, ?_, by linarith only [hc]⟩
  intro c σ T p a I hd
  apply hh _ _ _ _ _ I
  have hp := I.2.2.1
  rw [D.different_face h, mem_insert, mem_insert, mem_singleton] at hp
  rcases hp with rfl|rfl|rfl
  · exact (D.left_rk h hinj H Q I).imp_left fun he => ⟨.inl rfl, he⟩
  · exact .inr (D.right_required h hinj H Q I hd)
  exact .inl ⟨.inr rfl, D.third_r h hinj H Q I⟩

end ShortDuo
end
end Tuza.ColorPlan
