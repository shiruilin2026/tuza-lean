import Tuza.MixedChoice

/-! # The only possible opposite base contact in a mixed adjacency (§9.2) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ c : V}

theorem SideBase.reversed_join (Z : C.SideBase (tri u w y) s(u, w) p q l s(v, w))
    (hn : [u, v, w, x, y].Nodup) :
    p = s(w, y) ∧ q = s(y, v) ∧ {p, q, s(v, w)} = tri w y v := by
  have hn' : [u, w, v, y, x].Nodup := by simp at hn ⊢; grind only
  rw [Sym2.eq_swap (a := v) (b := w)] at Z ⊢
  obtain ⟨rfl, rfl⟩ := Z.join_red hn'
  rw [book_sides, pair_comm (s(y, v))]
  exact ⟨rfl, rfl, rfl⟩

theorem SideBase.align_red (U : C.SideBase (tri u v x) s(u, v) e a d r)
    (D : C.SideContact (tri u w y) s(u, w) k b r) (hn : [u, v, w, x, y].Nodup)
    (hk : k = s(α, β)) (hb : b = s(α, γ)) (hr : r = s(β, γ))
    (ho : γ ∉ [u, w, v, y, x]) :
    e = s(u, x) ∧ k = s(u, y) ∧ b = s(y, γ) ∧ a = s(x, γ) ∧ r = s(u, γ) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := U.other_red D hn hk hb hr ho
  refine ⟨h₁, h₂, h₃, h₄, ?_⟩
  have h₅ := hk.symm.trans h₂
  have h₆ := hb.symm.trans h₃
  rw [Sym2.eq_iff] at h₅ h₆
  simp at hn
  grind only

namespace PriorityJoin
variable (J : C.PriorityJoin (tri u v x) (tri u w y) s(u, v) s(u, w) s(v, w))
    (B : C.Giant (tri u w y) s(u, w) k n b s j)
    (hn : [u, v, w, x, y].Nodup) (hst : s ≠ s(v, w))
include J h hn

theorem mixed_align (U : C.SideBase (tri u v x) s(u, v) e a d s)
    (D : C.SideContact (tri u w y) s(u, w) k b s)
    (Q : QuietSides F G (tri u v x) s(u, v)) (hs : s ∉ extended G F)
    (hst : s ≠ s(v, w)) :
    ∃ c, c ∉ [u, v, w, x, y] ∧ e = s(u, x) ∧ k = s(u, y) ∧ b = s(y, c) ∧
      a = s(x, c) ∧ s = s(u, c) := by
  obtain ⟨α, β, γ, hk, hb, hl, _⟩ := named_contact D.triangle rfl
  have J' := J.flip
  rw [Sym2.eq_swap (a := v) (b := w)] at J'
  have hn' : [u, w, v, y, x].Nodup := by simp at hn ⊢; grind only
  have ho := D.outer_tip h J' Q hs (by rw [Sym2.eq_swap]; exact hst) hn' hk hb hl
  exact ⟨γ, by simp at ho ⊢; grind only, U.align_red D hn hk hb hl ho⟩

include B in
theorem mixed_opposite (U : C.SideBase (tri u v x) s(u, v) e a d r)
    (Z : C.SideBase (tri u w y) s(u, w) p q l r)
    (hr : r ∉ extended G F) (hrt : r ≠ s(v, w)) :
    ∃ c, c ∉ [u, v, w, x, y] ∧ p = s(u, y) ∧ e = s(u, x) ∧ a = s(x, c) ∧
      q = s(y, c) ∧ r = s(u, c) := by
  have J' := J.flip
  rw [Sym2.eq_swap (a := v) (b := w)] at J'
  have hn' : [u, w, v, y, x].Nodup := by simp at hn ⊢; grind only
  obtain ⟨c, hc, H⟩ := J'.mixed_align h hn' Z U.contact (B.quiet h) hr
    (by rw [Sym2.eq_swap]; exact hrt)
  exact ⟨c, by simp at hc ⊢; grind only, H⟩

include B hst hinj in
theorem mixed_unique (U : C.SideBase (tri u v x) s(u, v) s(v, x) a d r)
    (hr : r ∉ extended G F) (hrt : r ≠ s(v, w)) (hrs : r ≠ s) :
    k = s(w, y) ∧ ∃ X ∈ C.baseTriangles k, X = tri w y v ∧
      ∀ p ∈ tri u w y, p ≠ s(u, w) → ∀ Y ∈ C.baseTriangles p, p = k ∧ Y = X := by
  have hd := J.base_target h U B hrt hst hrs
  have only {p q l r'} (Z : C.SideBase (tri u w y) s(u, w) p q l r') :
      p = k ∧ p = s(w, y) ∧ {p, q, r'} = tri w y v := by
    rcases J.mixed_red h hinj B U hr hrt hd Z with rfl|rfl
    · obtain ⟨he, _, ht⟩ := Z.reversed_join hn
      exact ⟨B.side_on Z hst.symm, he, ht⟩
    obtain ⟨_, _, _, he, _⟩ := J.mixed_opposite h B hn U Z hr hrt
    rw [Sym2.eq_iff] at he
    simp at hn
    grind only
  obtain ⟨_, _, _, _, Z⟩ := B.side_exists h.feasible
  obtain ⟨rfl, he, ht⟩ := only Z
  refine ⟨he, _, Z.member, ht, ?_⟩
  intro p hp hne Y hY
  obtain ⟨_, _, _, Z', rfl⟩ := SideBase.of_member hp hne hY
  exact ⟨(only Z').1, (only Z').2.2.trans ht.symm⟩

end PriorityJoin
end Tuza.ColorPlan
