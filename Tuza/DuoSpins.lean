import Tuza.DuoVacancy

/-! # Simultaneous savings events for the two shared exterior options -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


variable {α x y z w u v : V}
open Tuza.Requests
open scoped Classical

namespace DoubleOption
variable (M : C.DoubleOption α x y u v)
include h M

theorem inactive (A : C.Primary s(α,x) p r) :
    ∃ z b, z ∈ p ∧ z ∈ r ∧ α ≠ z ∧ x ≠ z ∧ y ≠ z ∧ z ≠ u ∧ z ≠ v ∧
      ∀ c, spin α x false c → spin α z b c → ¬act s(α,x) p c := by
  have hx : s(α,x) ∈ tri α x y := by simp [tri]
  have hy : s(α,y) ∈ tri α x y := tip_edge _ _ _
  obtain ⟨i,j,z,hij,hp,hr,_⟩ := named_contact A.triangle rfl
  have hzp : z ∈ p := by rw [hp]; simp
  have hzr : z ∈ r := by rw [hr]; simp
  have hz := C.tip_outside h.feasible M.single hx A.triangle A.tag hzp hzr
  have hα : α ≠ z := fun he => hz ⟨_,by simpa using hx,by rw [←he]; simp⟩
  have h₁ : x ≠ z := fun he => hz ⟨_,by simpa using hx,by rw [←he]; simp⟩
  have h₂ : y ≠ z := fun he => hz ⟨_,by simpa using hy,by rw [←he]; simp⟩
  rcases Sym2.eq_iff.mp hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have ho : s(α,z) ∈ occupied (F \ C.B) := hp ▸ (mem_sdiff.mp A.partner).1
    refine ⟨_,true,hzp,hzr,hα,h₁,h₂,?_,?_,?_⟩
    · rintro rfl
      exact M.xu.red.rev.out (mem_union_left _ (in_old_support ho))
    · rintro rfl
      exact M.xv.red.rev.out (mem_union_left _ (in_old_support ho))
    intro c _ hb
    simp only [spin,act,Simultaneous,Cut.same_mk,hp] at *
    cases hc : c α <;> simp [hc] at hb <;> simp [hb]
  have hn : s(α,z) ≠ s(α,u) ∧ s(α,z) ≠ s(α,v) := by
    rw [←hr]
    exact ⟨fun he => C.basic_not_base h M.single hx A.key (he.symm ▸ (M.has_left h.feasible).2),
      fun he => C.basic_not_base h M.single hx A.key (he.symm ▸ (M.flip.has_left h.feasible).2)⟩
  refine ⟨_,false,hzp,hzr,hα,h₁,h₂,fun he => hn.1 (by rw [he]),fun he => hn.2 (by rw [he]),?_⟩
  intro c hc hb
  simp only [spin,act,Simultaneous,Cut.same_mk,hp] at hc hb ⊢
  cases hf : c α <;> simp [hf] at hc hb <;> simp [hc,hb]

end DoubleOption
end
end Tuza.ColorPlan
