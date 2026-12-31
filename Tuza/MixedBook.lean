import Tuza.MixedRows

/-! # The two possible shapes of the receiving book in a mixed adjacency -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ c : V}

variable {δ : V}

theorem Corners.disjoint_spokes (K : C.Corners i α β γ δ)
    (h₁ : Rib α β γ δ y z) (hd : d ∈ support i) (hn : d ∉ core (F \ C.B))
    (hy : y ∉ d) (hz : z ∉ d) :
    ∃ a b, d = s(a, b) ∧ a ≠ b ∧
      (i = {tri y a z, tri y a b} ∨ i = {tri z a y, tri z a b}) := by
  induction d using Sym2.ind with | h u v =>
  have hr := K.rib hd hn
  have hc := K.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil] at hc
  rw [Sym2.mem_iff] at hy hz
  have choose {p q : V} (hp : p = α ∨ p = β) (hq : q = γ ∨ q = δ)
      (hpu : ¬(p = u ∨ p = v)) (hqu : ¬(q = u ∨ q = v)) :
      ∃ a b, s(u, v) = s(a, b) ∧ a ≠ b ∧ i = {tri p a q, tri p a b} := by
    rw [K.shape]
    unfold Rib at hr
    rcases hp with rfl|rfl <;> rcases hq with rfl|rfl
    · exact ⟨β, δ, by rw [Sym2.eq_iff]; grind only, by grind only, rfl⟩
    · exact ⟨β, γ, by rw [Sym2.eq_iff]; grind only, by grind only, pair_comm _ _⟩
    · exact ⟨α, δ, by rw [Sym2.eq_iff]; grind only, by grind only, by simp only [tri_swap p α]⟩
    · exact ⟨α, γ, by rw [Sym2.eq_iff]; grind only, by grind only,
        by simp only [tri_swap p α]; exact pair_comm _ _⟩
  rcases h₁ with ⟨h₁, h₂⟩|⟨h₁, h₂⟩
  · obtain ⟨a, b, hab, hne, heq⟩ := choose h₁ h₂ hy hz
    exact ⟨a, b, hab, hne, .inl heq⟩
  obtain ⟨a, b, hab, hne, heq⟩ := choose h₁ h₂ hz hy
  exact ⟨a, b, hab, hne, .inr heq⟩

include h in
theorem PriorityJoin.mixed_book
    (J : C.PriorityJoin (tri u v x) (tri u w y) s(u, v) s(u, w) s(v, w))
    (B : C.Giant (tri u w y) s(u, w) s(u, y) n s(y, z) s(u, z) j)
    (E : C.SideBase (tri u v x) s(u, v) s(u, x) s(x, z) l s(u, z))
    (R : C.SideBase (tri u v x) s(u, v) s(u, x) s(x, c) d s(u, c))
    (Z : C.SideBase (tri u w y) s(u, w) s(u, y) s(y, c) q s(u, c))
    (hc : s(u, c) ∉ extended G F) (hd : d ∈ support j)
    (hn : [u, v, w, x, y].Nodup) (hz : z ∉ [u, v, w, x, y])
    (hco : c ∉ [u, v, w, x, y]) : False := by
  have hy : y ∉ d := by
    intro hy
    have H := (R.call.leg h.feasible (by simp : c ∈ s(x, c)) hy).1
    rw [Sym2.eq_swap] at H
    exact Z.no_spoke H rfl
  have hz' : z ∉ d := by
    intro hz'
    have H := (R.call.leg h.feasible (by simp : x ∈ s(x, c)) hz').1
    exact E.no_spoke H rfl
  have hc' : ¬ OnGroup j c := R.call.ordinary_target h J.left R.edge R.red R.triangle
    B.book hd (.inr (.inl (by simp : c ∈ s(x, c))))
  have hcz : c ≠ z := fun he => hc' ⟨_, B.spoke, by simp [he]⟩
  have hwo : w ∉ d := by
    intro hw
    have hm := (B.book_meets h ⟨_, hd, hw⟩ ⟨_, by simpa using J.second, (by simp : w ∈ s(u, w))⟩).1
    rw [Sym2.mem_iff] at hm
    simp at hn
    grind only
  have hu : u ∉ d := fun hm => R.misses_single h.feasible J.left hm
    ⟨_, by simpa using J.first, by simp⟩
  have hv : v ∉ d := fun hm => R.misses_single h.feasible J.left hm
    ⟨_, by simpa using J.first, by simp⟩
  have hx : x ∉ d := fun hm => R.misses_single h.feasible J.left hm
    ⟨_, by simpa using R.edge, by simp⟩
  have hcd : c ∉ d := fun hm => hc' ⟨_, hd, hm⟩
  obtain ⟨_, _, _, _, K⟩ := corners_of_book h.feasible B.book
  obtain ⟨a, b, rfl, hne, hp⟩ := K.disjoint_spokes (K.rib B.spoke B.off) hd
    (C.calls_free h.feasible R.call) hy hz'
  refine J.mixed_rows h E R B.outer hc B.book hp ?_
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    Sym2.mem_iff] at hn hz hco hu hv hwo hx hy hz' hcd ⊢
  grind only

end Tuza.ColorPlan
