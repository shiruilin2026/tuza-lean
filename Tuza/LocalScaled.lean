import Tuza.LocalNamed
import Tuza.LocalK
import Tuza.ZPayment

/-! # Late and exceptional purchases with an explicit lottery -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open Tuza.Requests (act act_local crossing)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o u v w x y z : V}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


omit [Fintype V] in
theorem ZPolicy.local_short {I : Type*} (P : ZPolicy I) (s : Tuza.Requests.Draw I)
    (e p g q r : Sym2 V) :
    Cut.Reads 8 (short e p g q r P true s) := by
  cases P with
  | none N M i j =>
    exact (Tuza.Requests.direct_local _ i s e p r).binary (Tuza.Requests.direct_local _ j s g q r)
  | one N i => exact Tuza.Requests.oneRed_local N i _ _ _ _ _ s
  | both => exact Tuza.Requests.twoRed_local I _ _ _ _ _ s

omit [Fintype V] in
theorem ZPolicy.local_payment {I : Type*} (P : ZPolicy I) (s : Tuza.Requests.Draw I)
    (o x y u : V) :
    Cut.Reads 10 (P.payment o x y u true s) :=
  (Tuza.Requests.long_local I _ s).binary (P.local_short s _ _ _ _ _)

namespace BlockKit
variable {K : C.BlockKit} {E : Selects V} {p : ℚ} {d : ℕ}

/-- An external duty E may be discharged by another account on heads. -/
def LocalScaled (K : C.BlockKit) (S : Finset (Sym2 V)) (E : Selects V) (p : ℚ) (d : ℕ) :=
  ∃ B : Bool → C.TailRule, (∀ σ, Cut.Reads d (fun c => B true c σ)) ∧
    (∀ b c σ T e k, C.Incidence S T e k →
      ¬ K.secured b σ c T → ¬ Disjoint T (B b c σ) ∨ (b = true ∧ E e k T)) ∧
    72 * (𝔼 c, 𝔼 σ, ((B true c σ).card : ℚ)) +
      44 * (𝔼 c, 𝔼 σ, ((B false c σ).card : ℚ)) ≤ p

theorem Scaled.screen (H : K.Scaled S E p)
    (U : Finset (Finset (Sym2 V))) (hc : U.card * 3 ≤ d)
    (hu : ∀ σ c T e k, C.Incidence S T e k → ¬K.secured true σ c T → ¬ E e k T → T ∈ U) :
    K.LocalScaled S E p d := by
  obtain ⟨B, hb, hp⟩ := H
  choose M hM hm using fun σ => (trace_local G U).cheapest (fun c => B true c σ)
  let Q : Bool → C.TailRule := fun b c σ => if b then M σ c else B false c σ
  refine ⟨Q, fun σ => (hM σ).mono hc, ?_, ?_⟩
  · intro b c σ T e k I hn
    cases b
    · exact hb false c σ T e k I hn
    by_cases he : E e k T
    · exact .inr ⟨rfl, he⟩
    obtain ⟨t, ht, heq⟩ := (hm σ c).2
    have hs := trace_secured I.1 (hu σ c T e k I hn he) ht K σ
    refine .inl ?_
    change ¬ Disjoint T (M σ c)
    rw [heq]
    exact (hb true t σ T e k I (fun h => hn (hs.mp h))).resolve_right (fun h => he h.2)
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl) hp
  exact expect_le_expect fun c _ => expect_le_expect fun σ _ => Nat.cast_le.mpr (hm σ c).1

end BlockKit
namespace ShortDuo
variable {K : C.BlockKit} {E : BlockKit.Selects V} {p : ℚ}

include h
theorem bounded_local (D : C.ShortDuo S e f g r s)
    (hc : (C.exteriorOptions e).card + (C.exteriorOptions f).card +
      (C.exteriorOptions g).card ≤ 4) (H : K.Scaled S E p) :
    K.LocalScaled S E p 18 := by
  obtain ⟨U, hU, hc'⟩ := D.named h
  exact H.screen U (by omega) fun σ c T e k I hn _ => hU K σ c T e k I hn

theorem basic_local (D : C.ShortDuo S e f g r s)
    (H : K.Scaled S E p)
    (ha : ∀ T p t, C.Incidence S T p t → C.ExteriorOption p t → E p t T) :
    K.LocalScaled S E p 6 := by
  refine H.screen (C.basicTriangles e ∪ C.basicTriangles f) ?_ ?_
  · have hh := card_union_le (C.basicTriangles e) (C.basicTriangles f)
    rw [D.count_first, D.swap.count_first] at hh
    omega
  intro σ c T p k I hn he
  have hb := (I.at_outer h.feasible hn).1.resolve_right fun ho => he (ha T p k I ho)
  have hp := I.2.2.1
  rw [D.different_face h, mem_insert, mem_insert, mem_singleton] at hp
  rcases hp with rfl|rfl|rfl
  · exact mem_union_left _ (I.basic hb)
  · exact mem_union_right _ (I.basic hb)
  exact False.elim (D.no_third hb)

include hi
variable (D : C.ShortDuo S e f g r r) (hg : (C.fullTriangles g).Nonempty)
  (ho : ∀ t, ¬ C.ExteriorOption g t) (K : C.BlockKit)
include D hg ho

theorem mark_local (A : C.ExteriorOption e a) :
    K.LocalScaled S (fun p t _ => p = e ∧ t = a) (153 / 2) 6 := by
  refine D.basic_local h (D.marked_third h hi K hg ho A) ?_
  obtain ⟨k, H⟩ := base_triangles_nonempty (hg.mono (D.gap_has_base h A))
  have hk : k ∈ extended G F := by_contra fun he => ho k ⟨he, H⟩
  have hn := ne_of_mem_of_not_mem hk A.1
  intro T p t I he
  have hp := I.2.2.1
  rw [D.different_face h, mem_insert, mem_insert, mem_singleton] at hp
  rcases hp with hp|hp|hp
  · subst p
    refine ⟨rfl, ?_⟩
    rcases D.all_keys h hi H A.2 hn I with hr|hm|ha
    · exact False.elim (C.basic_not_base h D.single D.left (hr.symm ▸ D.first.basic) he.2)
    · exact False.elim (he.1 (hm.symm ▸ hk))
    exact ha
  · subst p
    rcases D.right_key h hi H A.2 hn I with hr|hm
    · exact False.elim (C.basic_not_base h D.single D.right (hr.symm ▸ D.second.basic) he.2)
    exact False.elim (he.1 (hm.symm ▸ hk))
  exact False.elim (ho _ (hp ▸ he))

theorem marks_local :
    K.LocalScaled S (fun _ _ _ => False) (153 / 2) 6 ∨
    ∃ p t, (p = e ∨ p = f) ∧ C.ExteriorOption p t ∧
      K.LocalScaled S (fun q k _ => q = p ∧ k = t) (153 / 2) 6 := by
  by_cases he : ∃ a, C.ExteriorOption e a
  · obtain ⟨a, A⟩ := he
    exact .inr ⟨_, _, .inl rfl, A, D.mark_local h hi hg ho K A⟩
  by_cases hf : ∃ a, C.ExteriorOption f a
  · obtain ⟨a, A⟩ := hf
    exact .inr ⟨_, _, .inr rfl, A, D.swap.mark_local h hi hg ho K A⟩
  have hx : ∀ p ∈ S, ∀ a, ¬ C.ExteriorOption p a := by
    intro p hp t ht
    rw [D.different_face h, mem_insert, mem_insert, mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact he ⟨_, ht⟩
    · exact hf ⟨_, ht⟩
    exact ho _ ht
  exact .inl (D.basic_local h (D.closed_total h hi K hx) (fun _ _ _ I => hx _ I.2.2.1 _))

end ShortDuo
end
end Tuza.ColorPlan
