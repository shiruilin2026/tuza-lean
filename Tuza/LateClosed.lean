import Tuza.LateLengths

/-! # Actual local purchases when the third demand has only marks (§21)

When no exterior option occurs the budget covers every incidence.
With one exterior option the unique heads ticket is specified explicitly
as the exception still to be purchased by the common ticket system. -/
namespace Tuza.ColorPlan.BlockKit
open Finset Sym2
open Credits (bit)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k r s t a b p q d l j m : Sym2 V}
    {u v w x y z α : V} (h : IsFeasible (triangles G) F) (K : C.BlockKit)


def Scaled (K : C.BlockKit) (S : Finset (Sym2 V)) (E : Selects V) (p : ℚ) : Prop :=
  ∃ B : Bool → C.TailRule, (∀ b c σ T e k, C.Incidence S T e k →
    ¬ K.secured b σ c T → ¬ Disjoint T (B b c σ) ∨ (b = true ∧ E e k T)) ∧
    72 * (𝔼 c, 𝔼 σ, ((B true c σ).card : ℚ)) +
      44 * (𝔼 c, 𝔼 σ, ((B false c σ).card : ℚ)) ≤ p

theorem on_color (_he : e ∈ S) (ho : k ∉ extended G F)
    (ht : {e, a, k} ∈ triangles G) :
    K.TailBudget S (fun p q _ => p = e ∧ q = k) 11 := by
  classical
  refine ⟨fun c _ => if Requests.act e a c then {k} else ∅, ?_, ?_⟩
  · intro c σ T p q I hh hn
    obtain ⟨rfl, rfl⟩ := hh
    obtain ⟨hm, ha⟩ := I.old_hit ht ho hn
    exact not_disjoint_iff.mpr ⟨_, hm, by simp [ha]⟩
  have heq (c) : ((if Requests.act e a c then ({k} : Finset _) else ∅).card : ℚ) =
      bit (Requests.act e a c) := by by_cases h : Requests.act e a c <;> simp [h]
  simp only [heq, Fintype.expect_const]
  have hh := Requests.activation ht
  unfold Tickets.mass at hh
  linarith only [hh]

end
end Tuza.ColorPlan.BlockKit

namespace Tuza.ColorPlan.ShortDuo
open Finset Sym2
open Tuza.Credits (bit)
open Tuza.Tickets (mass)
open Tuza.Requests (act)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k r s t a b : Sym2 V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs) (K : C.BlockKit)

include h in
theorem basic_heads (D : C.ShortDuo S e f g r s)
    (ht : {e, a, r} ∈ triangles G) (hu : {f, b, s} ∈ triangles G)
    {c : V → Bool} {σ : C.B → Fin 3} (I : C.Incidence S T k t)
    (hn : ¬ K.secured true σ c T) :
    (r ∈ T ∧ act e a c) ∨ (s ∈ T ∧ act f b c) ∨ C.ExteriorOption k t := by
  rcases (I.at_outer h.feasible hn).1 with hb|hb
  · have hk := I.2.2.1
    have hc := triangles_triple G _ ((h.feasible.valid _ D.single).subset (mem_singleton_self _))
    have he : S = {e, f, g} := (eq_of_subset_of_card_le
      (insert_subset D.left (insert_subset D.right (singleton_subset_iff.mpr D.third)))
      (by simp [card_insert_of_notMem, D.ef, D.eg, D.fg, hc])).symm
    rw [he, mem_insert, mem_insert, mem_singleton] at hk
    rcases hk with h₁|h₂|h₃
    · subst k
      obtain rfl := D.first.iff.mp hb
      exact .inl (I.old_hit ht D.first.basic.1 hn)
    · subst k
      obtain rfl := D.second.iff.mp hb
      exact .inr (.inl (I.old_hit hu D.second.basic.1 hn))
    exact False.elim (D.no_third (h₃ ▸ hb))
  exact .inr (.inr hb)

include h in
theorem zero_options (D : C.ShortDuo S e f g r s) (hg : C.fullTriangles g = ∅)
    (ho : ∀ p ∈ S, ∀ a, ¬ C.ExteriorOption p a) :
    K.Scaled S (fun _ _ _ => False) 80 := by
  classical
  obtain ⟨_, a, _, ht⟩ := D.first.basic
  obtain ⟨_, b, _, hu⟩ := D.second.basic
  obtain ⟨B, hb, hc⟩ := D.empty_tail h K hg
  let H (c) := (if act e a c then ({r} : Finset _) else ∅) ∪ (if act f b c then {s} else ∅)
  refine ⟨fun coin c σ => if coin then H c else B c σ, ?_, ?_⟩
  · rintro (_|_) c σ T p t I hn
    · exact .inl (hb c σ T p t I.2.2.1 I hn)
    rcases D.basic_heads h K ht hu I hn with ⟨hr, ha⟩|⟨hr, ha⟩|ha
    · exact .inl (not_disjoint_iff.mpr ⟨_, hr, by simp [H, ha]⟩)
    · exact .inl (not_disjoint_iff.mpr ⟨_, hr, by simp [H, ha]⟩)
    exact False.elim (ho _ I.2.2.1 _ ha)
  have he (c) : ((H c).card : ℚ) ≤ bit (act e a c) + bit (act f b c) := by
    unfold H
    refine le_trans (Nat.cast_le.mpr (card_union_le _ _)) ?_
    by_cases ha : act e a c <;> by_cases hb : act f b c <;> norm_num [ha, hb]
  have hh := expect_le_expect (s := univ) fun c _ => he c
  rw [expect_add_distrib, show (𝔼 c, bit (act e a c)) = 1/4 from Requests.activation ht,
    show (𝔼 c, bit (act f b c)) = 1/4 from Requests.activation hu] at hh
  simp only [↓reduceIte, Bool.false_eq_true, Fintype.expect_const]
  linarith only [hh, hc]

variable (D : C.ShortDuo S e f g r r)
include h D

theorem common_heads {R : BlockKit.Selects V} {p : ℚ}
    (htail : K.TailCost S S p)
    (ho : ∀ T p a, C.Incidence S T p a → C.ExteriorOption p a → R p a T) :
    K.Scaled S R (27+p) := by
  classical
  obtain ⟨hr, a, _, ht⟩ := D.first.basic
  obtain ⟨_, b, _, hu⟩ := D.second.basic
  obtain ⟨B, hb, hc⟩ := htail
  let H (c) := act e a c ∨ act f b c
  refine ⟨fun coin c σ => if coin then (if H c then {r} else ∅) else B c σ, ?_, ?_⟩
  · rintro (_|_) c σ T p t I hn
    · exact .inl (hb c σ T p t I.2.2.1 I hn)
    rcases D.basic_heads h K ht hu I hn with ⟨hr, ha⟩|⟨hr, ha⟩|ha
    · exact .inl (not_disjoint_iff.mpr ⟨_, hr, by simp [H, ha]⟩)
    · exact .inl (not_disjoint_iff.mpr ⟨_, hr, by simp [H, ha]⟩)
    exact .inr ⟨rfl, ho _ _ _ I ha⟩
  have he (c) : ((if H c then ({r} : Finset _) else ∅).card : ℚ) = bit (H c) := by
    by_cases hc : H c <;> simp [hc]
  simp only [↓reduceIte, Bool.false_eq_true, he, Fintype.expect_const]
  have hh : mass H = 3/8 :=
    common_red_cost h D.single D.left D.right D.ef ht hu (C := C) (.inl hr)
  unfold mass at hh
  linarith only [hh, hc]

include hinj
theorem closed_total (ho : ∀ p ∈ S, ∀ a, ¬ C.ExteriorOption p a) :
    K.Scaled S (fun _ _ _ => False) (153/2) := by
  rw [show (153/2 : ℚ) = 27 + 99/2 by norm_num]
  exact D.common_heads h K (D.marks_only h hinj K ho) (fun _ _ _ I => ho _ I.2.2.1 _)

theorem marked_third (hg : (C.fullTriangles g).Nonempty)
    (ho : ∀ t, ¬ C.ExteriorOption g t) (A : C.ExteriorOption e a) :
    K.Scaled S (fun p t _ => p = e ∧ t = a) (153/2) := by
  obtain ⟨k, H⟩ := base_triangles_nonempty (hg.mono (D.gap_has_base h A))
  have hk : k ∈ extended G F := by_contra fun he => ho k ⟨he, H⟩
  have hn : k ≠ a := ne_of_mem_of_not_mem hk A.1
  have only {T p} (I : C.Incidence S T p a) : p = e := by
    have hp := I.2.2.1
    rw [D.face h, mem_insert, mem_insert, mem_singleton] at hp
    rcases hp with he|hf|hg
    · exact he
    · subst p
      exact False.elim ((D.right_key h hinj H A.2 hn I).elim
        (D.different h A.2).symm hn.symm)
    subst p
    rcases C.incidence_key I with h₁|h₂
    · exact False.elim (D.no_third (C.exterior_basic h.feasible h₁.loose A.1))
    exact False.elim (ho a ⟨A.1, h₂⟩)
  obtain ⟨_, _, _, ht⟩ := A.triangle
  have hh := (D.paired_budget h K).union ((K.whole_class h.feasible D.single k).union
    (K.on_color D.left A.1 ht))
  have hb : K.TailCost S S (99/2) := by
    apply hh.all _ (by norm_num)
    intro T p t I
    rcases D.all_keys h hinj H A.2 hn I with hr|hm|ha
    · exact .inl hr
    · exact .inr (.inl hm)
    subst t
    exact .inr (.inr ⟨only I, rfl⟩)
  rw [show (153/2 : ℚ) = 27 + 99/2 by norm_num]
  apply D.common_heads h K hb
  intro T p t I Q
  rcases D.all_keys h hinj H A.2 hn I with hr|hm|ha
  · subst t
    have hp := I.2.2.1
    rw [D.face h, mem_insert, mem_insert, mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact False.elim (D.different h Q.2 rfl)
    · exact False.elim (D.swap.different h Q.2 rfl)
    exact False.elim (ho _ Q)
  · exact False.elim (Q.1 (hm.symm ▸ hk))
  subst t
  exact ⟨only I, rfl⟩

end
end Tuza.ColorPlan.ShortDuo
