import Tuza.LateClosed

/-! # Realizing all six contacts in the four-option case (§21) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k r s t a b p q d l j m : Sym2 V}
    {u v w x y z α : V} (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open Tuza.Requests (Hits act)

theorem Incidence.hit_of_named {K : C.BlockKit} {c : V → Bool}
    {σ : C.B → Fin 3} {B : Finset (Sym2 V)}
    (I : C.Incidence S T e r) (hn : ¬ K.secured false σ c T)
    (ho : r ∉ extended G F) (ht : {e, a, r} ∈ triangles G)
    (hp : act e a c → Hits B {e, a, r}) : ¬ Disjoint T B := by
  have hu := hp (I.old_hit ht ho hn).2
  obtain ⟨hT, _, _, _, p, _, s, _, hk, rfl⟩ := I
  obtain rfl := C.exterior_tag hk ho
  obtain rfl := partner_of_same_red ht hT
  exact not_disjoint_iff.mpr ⟨_, hu.choose_spec.2, hu.choose_spec.1⟩

theorem DoubleOption.has_left (D : C.DoubleOption x z y v w)
    (hf : IsFeasible (triangles G) F) : C.ExteriorOption s(x, z) s(x, v) := by
  obtain ⟨_, hc⟩ := D.xu.base
  exact (D.left hf (D.different hf) hc).exterior D.xu.red.rev.out

namespace ShortDuo
variable (D : C.ShortDuo S e f g r r)
include D h

theorem common_shape : ∃ x y z u, S = tri x z y ∧ e = s(x, z) ∧ f = s(y, z) ∧
    g = s(x, y) ∧ r = s(z, u) ∧ TicketOuter G F z u ∧
    {s(x, z), s(x, u), s(z, u)} ∈ triangles G ∧ {s(y, z), s(y, u), s(z, u)} ∈ triangles G := by
  have hs := (h.feasible.valid _ D.single).subset (mem_singleton_self _)
  have hface := D.face h
  rw [pair_comm f g] at hface
  obtain ⟨x, z, y, rfl, rfl, rfl, rfl⟩ := named_contact hs hface
  obtain ⟨hr, _, _, ht⟩ := D.first.basic
  obtain ⟨_, _, _, hu⟩ := D.second.basic
  have ht' := ht
  rw [eq_swap (a := x) (b := z)] at ht'
  obtain ⟨u, rfl, rfl, rfl⟩ := two_red_sides (by rw [tri_swap]; exact D.single)
    hr ht' hu (tri_distinct hs).2.2.symm
  rw [eq_swap (a := z) (b := y)] at hu
  exact ⟨x, y, z, u, rfl, rfl, eq_swap, rfl, rfl,
    ⟨triangle_subset_edges G ht (by simp : s(z, u) ∈ _), hr⟩, ht, hu⟩

theorem partner_ticket {a} (H : C.ExteriorOption g k) (ha : a ∈ S) (hn : a ≠ g)
    (B : C.OneBasic a r) (ht : {a, s(x, u), r} ∈ triangles G) : TicketSingle F x u := by
  obtain ⟨hr, p, hp, hu⟩ := B.basic
  obtain rfl := partner_of_same_red hu ht
  obtain ⟨P, hP, _, hm⟩ := C.base_loose_single h D.single D.third ha hn.symm H.2 hp
    (a := r) (.inl ⟨hr, rfl⟩) ht (D.old_ne h H.2).symm
  exact ⟨_, hP, hm⟩

include hinj
theorem six (A : C.ExteriorOption e a) (B : C.ExteriorOption e b)
    (H : C.ExteriorOption g a) (J : C.ExteriorOption g b)
    (hn : a ≠ b) (I : C.Incidence S T p k) :
    (p = e ∧ (k = r ∨ k = a ∨ k = b)) ∨ (p = f ∧ k = r) ∨ (p = g ∧ (k = a ∨ k = b)) := by
  have hp := I.2.2.1
  rw [D.face h, mem_insert, mem_insert, mem_singleton] at hp
  rcases hp with he|hf|hg
  · subst p
    exact .inl ⟨rfl, (D.left_key h hinj H.2 B.2 hn I)⟩
  · subst p
    have h₁ := D.right_key h hinj H.2 B.2 hn I
    have h₂ := D.right_key h hinj J.2 A.2 hn.symm I
    exact .inr (.inl ⟨rfl, by grind only⟩)
  subst p
  exact .inr (.inr ⟨rfl, D.third_class h hinj H.2 B.2 hn I⟩)

theorem four_tail (K : C.BlockKit) (H : C.ExteriorOption g k) (A : C.BaseKey e a)
    (hc : 4 ≤ (C.exteriorOptions e).card + (C.exteriorOptions g).card) :
    K.TailCost S S (341/8) := by
  obtain ⟨x, y, z, u, rfl, rfl, rfl, rfl, rfl, R, ht, hu⟩ := D.common_shape h
  have hd := D.four_options h hinj H A hc
  obtain ⟨v, w, M⟩ := DoubleOption.of_two h.feasible D.single hd
  have X := D.partner_ticket h H D.left D.eg D.first ht
  have Y := D.partner_ticket h H D.right D.fg D.second hu
  obtain ⟨hb, hcov⟩ := Requests.Four.total h.feasible M X Y R
  refine ⟨fun c _ => Requests.Four.pay x y z u v w c, ?_, ?_⟩
  · intro c σ T p t _ I hm
    obtain ⟨ha, hb, h₁, h₂, h₃, h₄⟩ := hcov c
    rcases D.six h hinj (M.has_left h.feasible) (M.flip.has_left h.feasible)
        (M.swap.has_left h.feasible) (M.swap.flip.has_left h.feasible) M.red_ne I with
      ⟨rfl, rfl|rfl|rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl|rfl⟩
    · exact I.hit_of_named hm R.out ht ha
    · exact I.hit_of_named hm M.xu.red.rev.out
        (by rw [←tri_edges, tri_rotate]; exact M.xu.triangle h.feasible) h₁
    · exact I.hit_of_named hm M.xv.red.rev.out
        (by rw [←tri_edges, tri_rotate]; exact M.xv.triangle h.feasible) h₂
    · exact I.hit_of_named hm R.out hu hb
    · exact I.hit_of_named hm M.yu.red.rev.out
        (by rw [←tri_edges, tri_rotate]; exact M.yu.triangle h.feasible) h₃
    exact I.hit_of_named hm M.yv.red.rev.out
      (by rw [←tri_edges, tri_rotate]; exact M.yv.triangle h.feasible) h₄
  simp only [Fintype.expect_const]
  linarith only [hb]

end ShortDuo
end Tuza.ColorPlan
