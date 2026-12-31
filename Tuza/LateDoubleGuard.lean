import Tuza.LateDoubleConflict

/-! # Indispensability opposite doubled options (§21) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k r s t a b p q d l j m : Sym2 V}
    {u v w x y z α : V} (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)


include h hinj in
theorem PriorityJoin.double_guard (J : C.PriorityJoin S T f g t)
    (U : C.SideBase S f e a d r) (W : C.SideBase S f e p l s)
    (hr : r ∉ extended G F) (hs : s ∉ extended G F) (hne : r ≠ s)
    (hout : ∀ i ∈ T, ∀ v ∈ r, v ∈ i → v ∈ e) (ht : r ≠ t) :
    ¬ C.Dispensable T {f, g, t} := by
  intro hd
  obtain ⟨u, v, w, x, y, rfl, rfl, rfl, rfl, rfl, hn⟩ := J.shape h.feasible
  rw [←book_sides] at hd
  obtain ⟨_, _, _, _, _, _, B⟩ := GuardLink.certificate J h hinj hd
  rcases U.contact.side with rfl|rfl
  · exact hne (B.inner_unique h hinj J hn U W hr hs)
  rcases B.outer_red h hinj J hn U hr with he|rfl
  · exact ht he
  have hy := hout _ (tip_edge _ _ _) y (by simp) (by simp)
  simp at hn hy
  grind only

namespace DoubleOption
variable (D : C.DoubleOption α x y u v) (J : C.PriorityJoin (tri α x y) T f g t)
include h hinj D J

theorem guard_left (hf : s(α, x) ≠ f) : ¬ C.Dispensable T {f, g, t} := by
  obtain ⟨_, cu⟩ := D.xu.base
  obtain ⟨_, cv⟩ := D.xv.base
  exact J.double_guard h hinj (D.left h.feasible hf cu) (D.flip.left h.feasible hf cv)
    D.xu.red.rev.out D.xv.red.rev.out D.red_ne (fun i hi z hz hzi =>
      (Sym2.mem_iff.mp hz).elim (fun he => by rw [he]; simp)
        (fun he => (D.out J h.feasible hi (he ▸ hzi)).elim)) (D.red_out J h.feasible)

theorem guard : ¬ C.Dispensable T {f, g, t} := by
  by_cases he : s(α, x) = f
  · rw [tri_swap_last] at J
    exact D.swap.guard_left h hinj J (he ▸ (D.different h.feasible).symm)
  exact D.guard_left h hinj J he

omit hinj in
theorem other_red : ∃ e a d r, C.SideBase (tri α x y) f e a d r ∧ r ∉ extended G F ∧ r ≠ t := by
  obtain ⟨_, cu⟩ := D.xu.base
  obtain ⟨_, cy⟩ := D.yu.base
  by_cases he : s(α, x) = f
  · rw [tri_swap_last] at J ⊢
    exact ⟨_, _, _, _, D.swap.left h.feasible (he ▸ (D.different h.feasible).symm) cy,
      D.yu.red.rev.out, D.swap.red_out J h.feasible⟩
  exact ⟨_, _, _, _, D.left h.feasible he cu, D.xu.red.rev.out, D.red_out J h.feasible⟩

theorem no_double {k₀ i₀ j₀ : V} (H : C.DoubleOption z w k₀ i₀ j₀)
    (he : T = tri z w k₀) : False := by
  subst T
  obtain ⟨_, _, _, _, A, hr, ht⟩ := H.other_red h J.flip
  exact ht (D.forces_red h hinj J A.contact hr (.inr ⟨_, A.call⟩))

end DoubleOption
end Tuza.ColorPlan
