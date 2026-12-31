import Tuza.UnsharedAdaptive

/-! # Both branches of the short demand are independent of how long permissions are drawn -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R U W Z : Edges V} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets

namespace Giant
variable (A : C.Giant S f g m a r i) (J : C.SideBase S f p b d t)
    (ho : t ∉ extended G F) (K : C.BlockKit)
include A h J ho
variable (hp : p = g ∨ p = m ∧ t = r)
include hp

omit ho in
theorem short_common :
    ∃ x, x ∈ ({g,a,r} : Edges V) ∧ x ∈ ({p,b,t} : Edges V) ∧
      mass (fun c => act g a c ∨ act p b c) ≤ 3/8 := by
  rcases hp with hpg|⟨hpm,htr⟩
  · subst p
    have he := triangle_subset_edges G A.triangle (by simp : g ∈ _)
    exact ⟨g,by simp,by simp,double_rate h.feasible he
      (show C.Trial g a from ⟨C.nonbase_blue A.ordinary.nonbase,_,.inl A.outer,A.triangle⟩)
      (show C.Trial g b from ⟨J.call.blue h.feasible,_,J.red,J.triangle⟩)⟩
  subst p t
  exact ⟨r,by simp,by simp,(common_red_cost h A.single A.second A.last
    (A.distinct h.feasible).2.2 A.triangle J.triangle J.red).le⟩

theorem short_registration :
    ∃ P : C.TicketSite S, P.DuoRoles ∧ P.fee = 5 ∧
      ∀ σ c, ¬K.secured true σ c {p,b,t} → ¬act g a c → P.Due {p,b,t} true c := by
  rcases hp with hpg|⟨hpm,htr⟩
  · subst p
    exact A.short_site h J ho K
  subst p t
  exact A.third_site h J K

theorem short_receipt
    (hl : ∀ e ∈ S, e ≠ f → ∀ T ∈ C.fullTriangles e, T = {g,a,r} ∨ T = {p,b,t}) :
    ∃ (R : C.TicketSite S) (Y : C.MarkBuy), R.DuoRoles ∧
      markBill (C := C) Y + R.fee ≤ 79/2 ∧
      ∀ coin σ c T e k, C.Incidence S T e k → ¬ K.secured coin σ c T →
        Disjoint T (Y coin σ c) → R.Due T coin c ∨ ∃ l, C.Incidence S T f l := by
  obtain ⟨R,hr,hfee,hD⟩ := A.short_registration h J ho K hp
  obtain ⟨x,hx',hx,hq⟩ := A.short_common h J hp
  let E := fun c => act g a c ∨ act p b c
  let F : (V → Bool) → Edges V := fun c => if E c then {x} else ∅
  let Y : C.MarkBuy := fun coin _ => if coin then oneShort g a r p b else F
  have hm : (𝔼 c, ((F c).card : ℚ)) = mass E := by
    refine expect_congr rfl fun c _ => ?_
    by_cases hh : E c <;> simp [F,hh,Credits.bit]
  refine ⟨R,Y,hr,?_,?_⟩
  · simp only [markBill,Y,↓reduceIte,Bool.false_eq_true,Fintype.expect_const,hm,hfee]
    change mass E ≤ _ at hq
    linarith only [A.oneShort_mean p b,hq]
  intro coin σ c T e l I hn ha
  by_cases hef : e = f
  · exact .inr ⟨_,hef ▸ I⟩
  rcases hl e I.2.2.1 hef T I.full with rfl|rfl
  · have hA := BlockKit.unpaid_act hn (C.single_edge_blue h.feasible A.single A.second)
      (C.nonbase_blue A.ordinary.nonbase)
    cases coin
    · have hh : E c := .inl hA
      exact False.elim (disjoint_left.mp ha hx' (by simp [Y,F,hh]))
    exact False.elim ((A.oneShort_hits J ho c hA).1 ha)
  have hB := BlockKit.unpaid_act hn (C.single_edge_blue h.feasible A.single J.edge)
    (J.call.blue h.feasible)
  cases coin
  · have hh : E c := .inr hB
    exact False.elim (disjoint_left.mp ha hx (by simp [Y,F,hh]))
  exact .inl (hD σ c hn (fun hh => (A.oneShort_hits J ho c hh).2 hB ha))

end Giant
end
end Tuza.ColorPlan
