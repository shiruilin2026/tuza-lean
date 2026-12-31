import Tuza.LateDifferentPay

/-! # Selecting the head quote for two singleton lists and a vacant third list (§21)

The two light/conditional tickets are recorded separately from the
purchases made on activation of a basic spoke. -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k r s t a b p q d l j m : Sym2 V}
    {u v w x y z α : V} (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open Tuza.Requests (act)
open Tuza.Tickets (mass)
open scoped BigOperators
noncomputable section

namespace ShortDuo
variable (K : C.BlockKit) (D : C.ShortDuo S e f g r s)
include D h

theorem shared_spoke (hb : C.BasicSpoke f T) (H : C.ExteriorOption e a)
    (J : C.ExteriorOption f b) :
    a = s ∧ r ≠ s ∧ b ≠ s ∧
    ∃ l m p, T = {f, l, s} ∧ C.OrdinarySpoke l ∧ {e, m, s} ∈ triangles G ∧
      {f, p, b} ∈ triangles G ∧
      mass (fun c => act f l c ∧ act f p c ∧ act e m c) = 1/16 ∧
      (∀ c, act f l c → shortCovered f l e m p s b c (shortSpoke f l e m p s c)) ∧
      2 * 5 + 9 + 72 * (𝔼 c, ((shortSpoke f l e m p s c).card : ℚ)) ≤ 83/2 := by
  have ha := D.spoke_red h hb H.2
  subst a
  have hn := D.swap.different h J.2
  obtain ⟨l, _, L, rfl⟩ := D.short_spoke hb
  obtain ⟨m, _, _, ht⟩ := H.triangle
  obtain ⟨p, _, _, hu⟩ := J.triangle
  have hh := (two_and_extra h D.single D.right D.left D.ef.symm L.triangle ht hu L.tag
    (l := b) (.inl ⟨J.1, rfl⟩) hn).2
  exact ⟨rfl, D.different h H.2, hn.symm, _, _, _, rfl, L.ordinary, ht, hu, hh, shortSpoke_hits,
    by linarith only [shortSpoke_cost L.triangle hh]⟩

include hinj in
theorem shared_guard (hb : C.BasicSpoke f T) (H : C.ExteriorOption e a)
    {U : Finset (Sym2 V)} (W : C.CommonContact S U e p r) :
    ¬ C.Dispensable U {e, p, r} := by
  obtain rfl := D.spoke_red h hb H.2
  obtain ⟨_, _, A, _⟩ := D.short_spoke hb
  intro hd
  exact D.different h H.2 (A.guard_red W h hinj D.first.basic.1 hd (D.swap.other_empty h.feasible))

theorem multi_second (H : 2 ≤ (C.exteriorBases e).card) (ht : T ∈ C.basicTriangles f) :
    SinglePartner F S T := by
  rw [←card_exteriorOptions D.single D.left] at H
  exact D.two_single h (option_two H) ht

include hinj

theorem both_grow (he : 2 ≤ (C.exteriorBases e).card)
    (hf : 1 ≤ (C.exteriorBases f).card) :
    (C.exteriorBases e).card = 2 ∧
    C.exteriorOptions f ⊆ C.exteriorOptions e ∧
    (∀ T ∈ C.basicTriangles e, SinglePartner F S T) ∧
    (∀ T ∈ C.basicTriangles f, SinglePartner F S T) := by
  have hb := fun T ht => D.multi_second (T := T) h he ht
  rw [←card_exteriorOptions D.single D.left] at he ⊢
  rw [←card_exteriorOptions D.single D.right] at hf
  obtain ⟨_, hA⟩ := card_pos.mp hf
  have A := mem_exteriorOptions.mp hA
  have hh := at_most_two h hinj D.single D.left D.right D.ef A.2
  rw [←C.card_baseKeys h D.single D.left] at hh
  have hopt := option_two he
  exact ⟨le_antisymm ((card_le_card (option_subset _ _)).trans hh) he,
    fun _ hq => mem_exteriorOptions.mpr (D.several h hinj hopt (mem_exteriorOptions.mp hq)).1,
    fun _ ht => D.also_single h hinj hopt A ht, hb⟩

theorem equal_two (he : 2 ≤ (C.exteriorBases e).card)
    (hf : 2 ≤ (C.exteriorBases f).card) :
    ∃ α x y u v, S = tri α x y ∧ e = s(α, x) ∧ f = s(α, y) ∧
      g = s(x, y) ∧ C.DoubleOption α x y u v := by
  rw [←card_exteriorOptions D.single D.left] at he
  rw [←card_exteriorOptions D.single D.right] at hf
  have hu := D.doubled h hinj (option_two he) (option_two hf)
  have hs := (h.feasible.valid _ D.single).subset (mem_singleton_self _)
  obtain ⟨α, x, y, rfl, rfl, rfl, rfl⟩ := named_contact hs (D.different_face h)
  obtain ⟨u, v, M⟩ := DoubleOption.of_two h.feasible D.single hu
  exact ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, M⟩

theorem three_side (he : 3 ≤ (C.exteriorBases e).card)
    (J : C.PriorityJoin S T f b t) (B : C.SideContact T b k a q)
    (hq : q ∉ extended G F) (partner : C.OrdinarySpoke a ∨ ∃ l, C.Calls a l) :
    q = t := by
  rw [←card_exteriorOptions D.single D.left] at he
  have hh : Three (C.ExteriorOption e) := by
    change 2 < _ at he
    simpa only [Three, two_lt_card_iff, mem_exteriorOptions] using he
  exact D.large h hinj hh J B hq partner

end ShortDuo
end
end Tuza.ColorPlan
