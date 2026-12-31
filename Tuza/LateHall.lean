import Tuza.LateClass
import Tuza.ThirdPrice

/-! # The two-choice tail payment and the paired exterior class (§21) -/
namespace Tuza.ColorPlan.BlockKit
open Finset Sym2
open Credits (bit)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k r s t a b p q d l j m : Sym2 V}
    {u v w x y z α : V} (h : IsFeasible (triangles G) F) (K : C.BlockKit)


include h in
theorem no_transversal (hs : {S} ∈ F)
    (hn : ¬ ∃ P κ, C.Transversal S P κ) : K.TailCost S S 44 := by
  let R := fun e k => ∃ T, C.Incidence S T e k
  have hu : ¬∃ f : S → Sym2 V, Function.Injective f ∧ ∀ i, R i.val (f i) := by
    rintro ⟨f, hf, hp⟩
    choose P hh using (show ∀ i, ∃ T, C.Incidence S T i.val (f i) from hp)
    exact hn ⟨_, _, hf, hh⟩
  have ht := (h.valid _ hs).subset (mem_singleton_self _)
  obtain ⟨L, B, hc, hl, _, hh⟩ := two_choices (triangles_triple G _ ht) R hu
  have ha := TailBudget.sum (K := K) (S := S) (i := 22) L (fun p e _ _ => e = p)
    (fun _ hp => K.one_demand (triangle_subset_edges G ht (hl hp)))
  have hb := TailBudget.sum (K := K) (S := S) (i := 22) B (fun p _ a _ => a = p)
    (fun p _ => K.whole_class h hs p)
  apply (ha.union hb).all
  · intro T e k I
    rcases hh _ I.2.2.1 k ⟨_, I⟩ with he|hk
    · exact .inl ⟨_, he, rfl⟩
    exact .inr ⟨_, hk, rfl⟩
  have hc' : (L.card : ℚ) + B.card ≤ 2 := by exact_mod_cast hc
  linarith only [hc']

end
end Tuza.ColorPlan.BlockKit

namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Credits (bit)
open Tuza.Tickets (mass)
open Tuza.Requests (act)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {K : C.BlockKit}
    {S T : Finset (Sym2 V)} {e f g k r a : Sym2 V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

theorem Incidence.old_hit {c : V → Bool} {σ : C.B → Fin 3} {coin : Bool}
    (I : C.Incidence S T e r) (ht : {e, a, r} ∈ triangles G)
    (hr : r ∉ extended G F) (hn : ¬ K.secured coin σ c T) : r ∈ T ∧ act e a c := by
  obtain ⟨hu, _, _, he, b, hb, s, _, hk, rfl⟩ := I
  obtain rfl := C.exterior_tag hk hr
  obtain rfl := partner_of_same_red ht hu
  exact ⟨by simp, Bool.eq_false_iff.mpr (fun hh => hn ⟨e, by simp, .inl ⟨he, hh⟩⟩),
    Bool.eq_false_iff.mpr (fun hh => hn ⟨a, by simp, .inl ⟨hb, hh⟩⟩)⟩

namespace ShortDuo
variable (K : C.BlockKit) (D : C.ShortDuo S e f g r r)
include D h

theorem paired_budget : K.TailBudget S (fun _ a _ => a = r) (33/2) := by
  classical
  obtain ⟨hr, a, _, ht⟩ := D.first.basic
  obtain ⟨_, b, _, hu⟩ := D.second.basic
  let R (c) := act e a c ∨ act f b c
  refine ⟨fun c _ => if R c then {r} else ∅, ?_, ?_⟩
  · rintro c σ T p k I he hn
    subst k
    have hp := I.2.2.1
    rw [D.face h, mem_insert, mem_insert, mem_singleton] at hp
    have htw : r ∈ T ∧ R c := by
      rcases hp with rfl|rfl|rfl
      · exact (I.old_hit ht hr hn).imp_right Or.inl
      · exact (I.old_hit hu hr hn).imp_right Or.inr
      exact False.elim (D.gap_excludes h I.any)
    exact not_disjoint_iff.mpr ⟨_, htw.1, by simp [htw.2]⟩
  have he (c) : ((if R c then ({r} : Finset _) else ∅).card : ℚ) = bit (R c) := by
    by_cases hc : R c <;> simp [hc]
  simp only [he, Fintype.expect_const]
  have hh : mass R = 3/8 :=
    common_red_cost h D.single D.left D.right D.ef ht hu (C := C) (.inl hr)
  unfold mass at hh
  linarith only [hh]

theorem off_old (ho : ∀ p ∈ S, ∀ a, ¬ C.ExteriorOption p a)
    (I : C.Incidence S T a k) (hn : k ≠ r) : k ∈ extended G F := by
  by_contra hu
  rcases C.incidence_key I with hp|hb
  · have h₁ := C.exterior_basic h.feasible hp.loose hu
    have ha := I.2.2.1
    rw [D.face h, mem_insert, mem_insert, mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact hn (D.first.iff.mp h₁)
    · exact hn (D.second.iff.mp h₁)
    exact D.no_third h₁
  exact ho _ I.2.2.1 k ⟨hu, hb⟩

include hinj
theorem marks_only (ho : ∀ p ∈ S, ∀ a, ¬ C.ExteriorOption p a) :
    K.TailCost S S (99/2) := by
  by_cases hp : ∃ P κ, C.Transversal S P κ
  case neg => exact (K.no_transversal h.feasible D.single hp).weaken (by norm_num)
  obtain ⟨P, κ, hp⟩ := hp
  obtain ⟨k, l, hkr, _, _, hc, hall⟩ := D.small_color h hinj hp
  have hk : K.TailBudget S (fun _ a _ => a = k) 11 := by
    by_cases hm : ∃ T e, C.Incidence S T e k
    · obtain ⟨T, e, I⟩ := hm
      exact K.small_class h.feasible (D.off_old h ho I hkr) hc
    exact ⟨fun _ _ => ∅, by rintro _ _ _ _ _ I rfl; exact False.elim (hm ⟨_, _, I⟩), by simp⟩
  apply ((D.paired_budget h K).union (hk.union (K.whole_class h.feasible D.single l))).all
  · exact hall
  norm_num

end ShortDuo
end
end Tuza.ColorPlan
