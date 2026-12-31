import Tuza.UnsharedSecond

/-! # Lemma 15.2, possible and enabled unshared regular neighbors -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y R : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q d₁ d₂ f₁ f₂ : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ c δ : V}

namespace Giant
variable (A : C.Giant S f e m a r i)
    (U : C.SideBase S f p q d l) (hl : l ∉ extended G F)
include A h

theorem short_shape :
    ∃ x y z u, S = tri x y z ∧ f = s(y, z) ∧ e = s(x, z) ∧
      ((a = s(x, u) ∧ r = s(z, u)) ∨ (a = s(z, u) ∧ r = s(x, u))) := by
  obtain ⟨z, y, x, hf, he, _, hs⟩ :=
    named_contact ((h.feasible.valid _ A.single).subset (mem_singleton_self _)) A.face
  obtain ⟨v, w, u, he', ha, hr, _⟩ := named_contact A.triangle rfl
  refine ⟨x, y, z, u, ?_, hf.trans eq_swap, he.trans eq_swap, ?_⟩
  · rw [hs, tri_swap_last, tri_swap, tri_swap_last]
  · have hc := he.symm.trans he'
    rw [Sym2.eq_iff] at hc
    grind only

theorem tight_meets (H : C.TightLong f r d) : ¬ Apart r f := by
  intro hm
  rcases H with ⟨t, ht⟩|⟨_, _, _, B⟩
  · obtain rfl := A.long_class h ht
    obtain ⟨_, _, _, H⟩ := ht.triangle
    obtain ⟨_, hr, hf⟩ := common_vertex_in_triangle H (by simp : t ∈ _) (by simp : f ∈ _)
    exact hm _ hr hf
  obtain ⟨u, _, _, hu, _, _, rfl, _⟩ := B.ends
  exact hm u (by simp) hu

include hinj U hl

/-- The actual neighbor set is counted before sampling any plan.
It contains every regular endpoint that admits a surviving choice. -/
theorem unshared_regular :
    (C.unsharedRegular S f r l).card ≤ 3 ∧
    (¬ Apart r f → (C.unsharedRegular S f r l).card ≤ 2) ∧
    (C.TightLong f r d → (C.unsharedRegular S f r l).card ≤ 1) := by
  rcases (C.unsharedRegular S f r l).eq_empty_or_nonempty with hem|⟨T, hT⟩
  · simp [hem]
  have hD (X) (hx : X ∈ C.unsharedRegular S f r l) := (mem_unsharedRegular h.feasible).mp hx
  obtain ⟨_, _, _, P⟩ := A.input_page h U hl (hD T hT)
  obtain ⟨x, y, z, u, rfl, rfl, rfl, ⟨rfl, rfl⟩|⟨rfl, rfl⟩⟩ := A.short_shape h
  · obtain ⟨L, H⟩ := A.first_count h hinj U hl P
    exact ⟨(L _ hD).trans (by decide), fun _ => L _ hD, fun hh => H hh _ hD⟩
  have hm : Apart s(x, u) s(y, z) := by
    intro v hv hv'
    rcases Sym2.mem_iff.mp hv with rfl|rfl
    · have hn := tri_distinct ((h.feasible.valid _ A.single).subset (mem_singleton_self _))
      rw [Sym2.mem_iff] at hv'
      grind only
    exact C.tip_outside h.feasible A.single A.second A.triangle A.tag
      (by simp : v ∈ s(z, v)) (by simp) ⟨_, by simpa using A.first, hv'⟩
  exact ⟨A.second_count h U hl P _ hD, fun hn => (hn hm).elim,
    fun hh => (A.tight_meets h hh hm).elim⟩

end Giant

namespace RegularIndex
variable (I : C.RegularIndex) (B : I.Plans)

noncomputable def enabledUnshared (S : Finset (Sym2 V)) (f r l : Sym2 V) : Finset I.sites := by
  classical
  exact univ.filter fun v => 0 < B.p v ∧ ∃ g t, C.CommonContact S (I.single v) f g t ∧
    t ∉ extended G F ∧ t ≠ r ∧ t ≠ l

theorem count_enabled (hf : IsFeasible (triangles G) F) :
    (I.enabledUnshared B S f r l).card ≤ (C.unsharedRegular S f r l).card := by
  classical
  rw [← card_image_of_injective _ I.single_inj]
  refine card_le_card (image_subset_iff.mpr ?_)
  intro v hv
  obtain ⟨hp, g, t, W, ht, hr, hl⟩ := (mem_filter.mp hv).2
  obtain ⟨q, rfl, _⟩ := B.enabled_choice hp
  exact (mem_unsharedRegular hf).mpr ⟨g, t, _, _, W, ht, hr, hl, I.regular q, I.survives q⟩

end RegularIndex
end Tuza.ColorPlan
