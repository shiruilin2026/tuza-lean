import Tuza.LateCorner

/-! # The first single-partner exclusion of §21

On a side with three exterior options and no basic contact on the
other short demand, any option or basic spoke on the opposite side
must use the joining red. The opposite incidence is indispensable. -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)}
    {e f g k r s t a b p q d l : Sym2 V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

namespace PriorityJoin
variable (J : C.PriorityJoin S T f g t) (B : C.SideContact T g k b s)
    (X : C.OtherEmpty S f e) (he : e ∈ S) (hef : e ≠ f) (hs : s ∉ extended G F)
    (hst : s ≠ t) (hb : C.OrdinarySpoke b)
include h J B X he hef hs hst hb

theorem kept_of_input (H : Two (C.BaseKey e))
    (A : C.SideBase S f e a b r) (P : C.SideBase S f e p l q) : Retained t b s p q := by
  obtain ⟨u, v, w, x, y, rfl, rfl, rfl, rfl, rfl, hn⟩ := J.shape h.feasible
  rcases A.contact.side with rfl|rfl
  · exact J.input_inner h B hn hb A P
  exact J.input_outer h B hn hs hst hb X H A P

include hinj

theorem three_vs_spoke (H : Three (C.ExteriorOption e)) : False := by
  have ht : Two (C.BaseKey e) := by
    obtain ⟨r, q, _, hr, hq, _, hne, _⟩ := H
    exact ⟨_, _, hr.2, hq.2, hne⟩
  let P (r : Sym2 V) := ∃ a d, C.SideBase S f e a d r ∧ Retained t b s a r ∧ d ≠ b
  have hh : Two (fun r => C.ExteriorOption e r ∧ P r) := by
    by_cases hex : ∃ a r, C.SideBase S f e a b r
    · obtain ⟨a, r, A⟩ := hex
      apply H.keep_two
      intro k m hk hm hn hn'
      obtain ⟨a₁, d₁, P₁⟩ := hk.side he hef
      obtain ⟨a₂, d₂, P₂⟩ := hm.side he hef
      have hd₁ : d₁ = b := by_contra fun hd => hn ⟨_, _, P₁,
        J.kept_of_input h B X he hef hs hst hb ht A P₁, hd⟩
      have hd₂ : d₂ = b := by_contra fun hd => hn' ⟨_, _, P₂,
        J.kept_of_input h B X he hef hs hst hb ht A P₂, hd⟩
      by_contra hne
      have hd := P₁.apart h hinj P₂ hk.1 hm.1 hne
      rw [hd₁, hd₂] at hd
      induction b using Sym2.ind with | h u v => exact hd u (by simp) (by simp)
    obtain ⟨k, m, ⟨hk, a₁, d₁, P₁, h₁⟩, ⟨hm, a₂, d₂, P₂, h₂⟩, hne⟩ :=
      J.three_keep h B X he hef hs hst H
    exact ⟨k, m, ⟨hk, _, _, P₁, h₁, fun h => hex ⟨_, _, h ▸ P₁⟩⟩,
      ⟨hm, _, _, P₂, h₂, fun h => hex ⟨_, _, h ▸ P₂⟩⟩, hne⟩
  obtain ⟨k, m, ⟨hk, a₁, d₁, P₁, h₁, hn₁⟩, ⟨hm, a₂, d₂, P₂, h₂, hn₂⟩, hne⟩ := hh
  have h₁' := (J.requests h P₁.contact B hs h₁.join hst h₁.fixed h₁.base).base_spoke h
    P₁.call hb (P₁.separate h J.left) hn₁
  have h₂' := (J.requests h P₂.contact B hs h₂.join hst h₂.fixed h₂.base).base_spoke h
    P₂.call hb (P₂.separate h J.left) hn₂
  exact Clashes.meet h.feasible hb.off_ordinary_core (.inl h₁'.flip) (.inl h₂'.flip)
    (P₁.apart h hinj P₂ hk.1 hm.1 hne)

omit hst hb in
theorem three_forces_red (H : Three (C.ExteriorOption e))
    (partner : C.OrdinarySpoke b ∨ ∃ l, C.Calls b l) : s = t := by
  by_contra hn
  rcases partner with hw|⟨l, hw⟩
  · exact J.three_vs_spoke h hinj B X he hef hs hn hw H
  exact J.three_vs_base h B X he hef hs hn hinj H hw

end PriorityJoin

include h hinj in
theorem CommonContact.three_guard (W : C.CommonContact S T f g t) (ht : t ∉ extended G F)
    (X : C.OtherEmpty S f e) (he : e ∈ S) (hef : e ≠ f)
    (H : Two (C.ExteriorOption e)) : ¬ C.Dispensable T {f, g, t} := by
  intro hd
  have hc := W.guard_options h hinj ht hd he hef X
  rw [← card_exteriorOptions W.first he] at hc
  obtain ⟨r, q, hr, hq, hn⟩ := H
  exact hn (card_le_one.mp hc r (mem_exteriorOptions.mpr hr) q (mem_exteriorOptions.mpr hq))

end Tuza.ColorPlan
