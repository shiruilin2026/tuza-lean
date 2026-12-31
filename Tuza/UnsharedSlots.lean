import Tuza.UnsharedRegular

/-! # How many contacts can incur the long-demand prices at U? (§15) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y R : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q d₁ d₂ f₁ f₂ : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ c δ : V}

noncomputable def sharedBasic (C : ColorPlan G F) (f r l : Sym2 V) :=
  (C.basicTriangles f).filter fun T => r ∈ T ∨ l ∈ T

noncomputable def sameShorts (C : ColorPlan G F) (f r d : Sym2 V) := by
  classical
  exact (triangles G).filter fun T =>
    ∃ g k b j, C.ShortSpoke T g k b r j ∧ C.SameShort f g k r b d

noncomputable def longSlots (C : ColorPlan G F) (f r d l : Sym2 V) :=
  (C.sharedBasic f r l).card + (C.sameShorts f r d).card

theorem mem_sameShorts (hf : IsFeasible (triangles G) F) :
    T ∈ C.sameShorts f r d ↔ ∃ g k b j, C.ShortSpoke T g k b r j ∧ C.SameShort f g k r b d := by
  classical
  refine ⟨fun hT => (mem_filter.mp hT).2, fun hT => mem_filter.mpr ⟨?_, hT⟩⟩
  obtain ⟨_, _, _, _, B, _⟩ := hT
  exact (hf.valid _ B.single).subset (mem_singleton_self _)

theorem basic_of_outer_mem (hs : {S} ∈ F) (hf : f ∈ S)
    (hr : r ∉ extended G F) (ht : T ∈ C.basicTriangles f) (hm : r ∈ T) :
    ∃ b, T = {f, b, r} ∧ T ∈ triangles G ∧ C.BasicKey f r := by
  obtain ⟨ht, b, hb, t, hout, rfl⟩ := C.mem_basicTriangles.mp ht
  have h₁ := mem_union_left (supplement G F) (IsFeasible.single_sub hs hf)
  have h₂ := mem_union_left (supplement G F) (in_old_support (mem_sdiff.mp hb).1)
  rw [mem_insert, mem_insert, mem_singleton] at hm
  obtain rfl := (hm.resolve_left (ne_of_mem_of_not_mem h₁ hr).symm).resolve_left
    (ne_of_mem_of_not_mem h₂ hr).symm
  exact ⟨b, rfl, ht, hr, b, hb, ht⟩

theorem one_red (hs : {S} ∈ F) (hf : f ∈ S) (hr : r ∉ extended G F) :
    Limited 1 fun T => T ∈ C.basicTriangles f ∧ r ∈ T := by
  apply Limited.one
  rintro T X ⟨ht, htr⟩ ⟨hx, hxr⟩
  obtain ⟨_, he, ht, _⟩ := basic_of_outer_mem hs hf hr ht htr
  obtain ⟨_, he', hx, _⟩ := basic_of_outer_mem hs hf hr hx hxr
  exact contact_of_same_red ht hx he he'

namespace Giant
variable (A : C.Giant S f e m a r i)
    (U : C.SideBase S f p q d l) (hl : l ∉ extended G F)

include A hl in
theorem shared_two : (C.sharedBasic f r l).card ≤ 2 := by
  apply (one_red (C := C) A.single A.first A.outer).two
    (one_red (C := C) A.single A.first hl)
  intro T ht
  obtain ⟨ht, hm⟩ := mem_filter.mp ht
  exact hm.imp (fun hr => ⟨ht, hr⟩) (fun hl => ⟨ht, hl⟩)

include A h hl in
theorem shared_one (H : Apart r f ∨ ∃ t, C.ExteriorOption f t) :
    (C.sharedBasic f r l).card ≤ 1 := by
  apply one_red (C := C) A.single A.first hl
  intro T ht
  obtain ⟨ht, hm⟩ := mem_filter.mp ht
  refine ⟨ht, hm.resolve_left fun hr => ?_⟩
  obtain ⟨_, rfl, ht', hk⟩ := basic_of_outer_mem A.single A.first A.outer ht hr
  rcases H with H|⟨t, htBase⟩
  · obtain ⟨_, h₁, h₂⟩ := common_vertex_in_triangle ht' (by simp : r ∈ _) (by simp : f ∈ _)
    exact H _ h₁ h₂
  obtain rfl := A.long_class h htBase
  exact C.basic_not_base h A.single A.first hk htBase.2

include A h hinj U hl

/-- Distinct short reds after matching leave at most one original K
requiring the one-unit transfer. -/
theorem first_transfer (D : Finset (Finset (Sym2 V))) (ρ : Finset (Sym2 V) → Sym2 V)
    (hρ : Set.InjOn ρ ↑D)
    (hD : ∀ T ∈ D, ∃ g k b t j, C.PriorityJoin S T f g t ∧ C.ShortSpoke T g k b (ρ T) j ∧
      r ≠ t ∧ l ≠ t ∧ C.LongEndpoint T g k b (ρ T) t j ∧ ρ T ≠ r) : D.card ≤ 1 := by
  have aux T (hT : T ∈ D) : ρ T = l := by
    obtain ⟨_, _, _, _, _, J, B, hrt, hlt, H, hn⟩ := hD T hT
    exact ((J.unshared_long h hinj A U B hrt hlt hl H).2.resolve_right
      (fun hh => hn hh.1)).2
  exact card_le_one.mpr fun X hx Y hy => hρ hx hy ((aux X hx).trans (aux Y hy).symm)

/-- Number of unshared regular neighbors plus slots, counted from
actual contact sets. A long exterior base cuts each count to one. -/
theorem slot_count :
    C.longSlots f r d l ≤ 3 ∧
    (C.unsharedRegular S f r l).card + C.longSlots f r d l ≤ 4 ∧
    ((∃ t, C.ExteriorOption f t) →
      (C.unsharedRegular S f r l).card ≤ 1 ∧ C.longSlots f r d l ≤ 1) := by
  have hc := SameShort.count h.feasible (C.calls_free h.feasible U.call)
    (C.sameShorts f r d) (fun _ ht => (mem_sameShorts h.feasible).mp ht)
  have h₂ := A.shared_two hl
  obtain ⟨h₃, hreg, hreg'⟩ := A.unshared_regular h hinj U hl
  unfold longSlots
  refine ⟨by omega, ?_, ?_⟩
  · rcases (C.sameShorts f r d).eq_empty_or_nonempty with he|⟨T, hT⟩
    · rw [he, card_empty]
      by_cases ha : Apart r f
      · have h₁ := A.shared_one h hl (.inl ha)
        omega
      have h₁ := hreg ha
      omega
    obtain ⟨_, _, _, _, _, H⟩ := (mem_sameShorts h.feasible).mp hT
    have h₁ := hreg' (.inr ⟨_, _, _, H⟩)
    omega
  intro ht
  have h₁ := A.shared_one h hl (.inr ht)
  have hem : C.sameShorts f r d = ∅ := by
    apply eq_empty_of_forall_notMem
    intro T hT
    obtain ⟨_, _, _, _, _, H⟩ := (mem_sameShorts h.feasible).mp hT
    obtain ⟨_, ht⟩ := ht
    exact H.noLong _ ht
  rw [hem, card_empty]
  exact ⟨hreg' (.inl ht), h₁⟩

end Giant
end Tuza.ColorPlan
