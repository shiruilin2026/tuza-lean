import Tuza.LateDPrime
import Tuza.OrdinaryPayment

/-! # Local reduction of the two singleton cases (§21)

Quoting an option reserves its charge in the common ticket account.
The paired budget is a tail-purchase theorem. The head charge still
requires the two permissions and the quoted light users. -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k r s t a b p q d l j m : Sym2 V}
    {u v w x y z α : V} (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

noncomputable section

def pairedDebit (n : ℕ) : ℚ :=
  n * (27/4) + 2 * (if n = 4 then Requests.Offer.doubled.price else
    Requests.Offer.dispensableX.price)

open Classical in
/-- The full debit for an exterior third ticket includes a standard
price on f. With a marked addition allow the extra 11-unit tail
activation of the designated old partner as well. -/
def differentDebit (G : SimpleGraph V) (F : GroupFamily (Sym2 V)) (k : Sym2 V) : ℚ :=
  if k ∈ extended G F then 27 + 11 + Requests.Offer.standard.price
  else 27/4 + 27 + Requests.Offer.dispensableX.price

namespace ShortDuo
variable (K : C.BlockKit) (D : C.ShortDuo S e f g r s)
include D h hinj

theorem changed_total (H : C.BaseKey g r) (Q : C.BaseKey e k) :
    K.HomeCost S (86 - differentDebit G F k) := by
  obtain ⟨A, ha, hp⟩ := D.block_tail h hinj K H Q
  refine ⟨A, ha, hp.trans ?_⟩
  unfold differentDebit
  split <;> decide +kernel

theorem two_third_total (H : C.BaseKey g r) (J : C.BaseKey g s) :
    K.TailCost S S (86 - (2 * (27/4) + 18 + Requests.Offer.dispensableX.price)) :=
  (D.two_ends h hinj K H J).weaken (by decide +kernel)

omit D hinj
variable (M : C.ShortDuo S e f g r r) (H : C.ExteriorOption g k)
include M H

theorem pattern (he : C.fullTriangles e = C.basicTriangles e)
    (hf : C.fullTriangles f = C.basicTriangles f) : ∃ T U, C.PatternP S T U := by
  obtain ⟨a, A⟩ := M.first.basic.primary
  obtain ⟨b, B⟩ := M.second.basic.primary
  have ht := M.basic_common h H A.basic
  have hu := M.swap.basic_common h H B.basic
  have hg := h.feasible.occupied_edges (IsFeasible.single_sub M.single M.third)
  refine ⟨_, _, ht, hu, _, _, hg, ⟨_, _, A.payment h B M.single M.left M.right M.ef⟩, ?_⟩
  intro T p t I
  have hp := I.2.2.1
  rw [M.face h, mem_insert, mem_insert, mem_singleton] at hp
  rcases hp with hp|hp|hp
  · subst p
    exact .inr (.inl (A.singleton M.count_first (he ▸ I.full)))
  · subst p
    exact .inr (.inr (B.singleton M.swap.count_first (hf ▸ I.full)))
  exact .inl hp

theorem unchanged (hn : ¬∃ a, C.BaseKey e a) :
    C.fullTriangles e = C.basicTriangles e := by
  refine Subset.antisymm ?_ (C.basic_sub_full _)
  intro T ht
  apply (mem_union.mp (M.third_option h H (M.old_ne h H.2) ht)).resolve_right
  exact fun hm => hn (base_triangles_nonempty ⟨_, hm⟩)

include hinj
theorem shared_total (A : C.BaseKey e a) :
    let n := (C.exteriorOptions e).card + (C.exteriorOptions g).card
    n ≤ 4 ∧ C.fullTriangles f = C.basicTriangles f ∧ K.TailCost S S (86 - pairedDebit n) := by
  dsimp only
  obtain ⟨_, _, he, hg⟩ := M.limits h hinj H A
  refine ⟨by omega, M.fixed_second h hinj H A, ?_⟩
  by_cases hh : (C.exteriorOptions e).card + (C.exteriorOptions g).card = 4
  · rw [hh]
    exact (M.four_tail h hinj K H A hh.ge).weaken (by decide +kernel)
  unfold pairedDebit
  rw [ite_eq_right hh]
  exact M.few_total h hinj K H A _ rfl (by omega)

/-- Once an exterior option appears on the third list, either
both old lists remain unchanged (the existing P rule), or exactly
one side carries the new base contacts. -/
theorem shared_cases :
    (∃ T U, C.PatternP S T U) ∨
    ∃ p q, (p = e ∧ q = f ∨ p = f ∧ q = e) ∧
      (∃ a, C.BaseKey p a) ∧ C.fullTriangles q = C.basicTriangles q ∧
      C.OnlySingles S p ∧ C.OnlySingles S q ∧
      let n := (C.exteriorOptions p).card + (C.exteriorOptions g).card
      n ≤ 4 ∧ K.TailCost S S (86 - pairedDebit n) := by
  have he : C.OnlySingles S e := fun _ ht => M.basic_common h H ht
  have hf : C.OnlySingles S f := fun _ ht => M.swap.basic_common h H ht
  by_cases ha : ∃ a, C.BaseKey e a
  · obtain ⟨a, A⟩ := ha
    obtain ⟨hh, heq, ht⟩ := M.shared_total h hinj K H A
    exact .inr ⟨_, _, .inl ⟨rfl, rfl⟩, ⟨_, A⟩, heq, he, hf, hh, ht⟩
  by_cases hb : ∃ b, C.BaseKey f b
  · obtain ⟨b, B⟩ := hb
    obtain ⟨hh, heq, ht⟩ := M.swap.shared_total h hinj K H B
    exact .inr ⟨_, _, .inr ⟨rfl, rfl⟩, ⟨_, B⟩, heq, hf, he, hh, ht⟩
  exact .inl (M.pattern h H (M.unchanged h H ha) (M.swap.unchanged h H hb))

omit H in
theorem only_marks_cases (hg : (C.fullTriangles g).Nonempty)
    (ho : ∀ t, ¬ C.ExteriorOption g t) :
    K.Scaled S (fun _ _ _ => False) (153/2) ∨
    ∃ p t, (p = e ∨ p = f) ∧ C.ExteriorOption p t ∧
      K.Scaled S (fun q k _ => q = p ∧ k = t) (153/2) ∧
      (153/2 + 27/4 : ℚ) ≤ 86 := by
  by_cases he : ∃ a, C.ExteriorOption e a
  · obtain ⟨a, A⟩ := he
    exact .inr ⟨_, _, .inl rfl, A, M.marked_third h hinj K hg ho A, by norm_num⟩
  by_cases hf : ∃ b, C.ExteriorOption f b
  · obtain ⟨b, B⟩ := hf
    exact .inr ⟨_, _, .inr rfl, B, M.swap.marked_third h hinj K hg ho B, by norm_num⟩
  apply Or.inl
  apply M.closed_total h hinj K
  intro p hp t ht
  rw [M.face h, mem_insert, mem_insert, mem_singleton] at hp
  rcases hp with rfl|rfl|rfl
  · exact he ⟨_, ht⟩
  · exact hf ⟨_, ht⟩
  exact ho _ ht

end ShortDuo
end
end Tuza.ColorPlan
