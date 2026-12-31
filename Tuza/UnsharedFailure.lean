import Tuza.UnsharedObstacle

/-! # Joint geometric and numerical conditions necessary for a U site to remain pending -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

open Credits (halfPow bit)
variable {a b m d p l q : Sym2 V} {j' : PageGroup (Sym2 V)}
    {R : Finset (Edges V)} (Q : X.Orders)

def UFailure (i : Fin (singleCount F)) (f r d t : Sym2 V) :=
  ∃ (P : X.Plans) (Z : C.KLabels X.shortMembers),
    X.UObstacle Z i f r d t ∧
    ¬ X.smallRange X.paidSitesAll (X.selectedRule Z) X.noRequests i f ∧
    (∀ Q : X.Orders, (X.longCredit X.paidSitesAll (X.selectedRule Z) Q i f : ℝ) <
      23/2 + X.totalOrders P Q) ∧
    (∀ Q : X.Orders, 93/2 < X.totalOrders P Q +
      (X.needLong X.paidSitesAll (X.selectedRule Z) Q i f : ℝ))

variable (A : C.Giant (X.entry i) f g m a r j')
    (J : C.SideBase (X.entry i) f p b d t) (ho : t ∉ extended G F)
    (hl : (p = g ∧ C.fullTriangles m = ∅ ∧ C.fullTriangles g = {{g,a,r},{g,b,t}}) ∨
      (p = m ∧ t = r ∧ C.fullTriangles m = {{m,b,r}} ∧ C.fullTriangles g = {{g,a,r}} ∧
        C.exteriorBases f = ∅))
include A J ho hl

theorem u_long : X.GiantLong i f := by
  refine ⟨_,_,_,_,_,_,_,_,_,A,J,ho,hl.imp (fun h => h.1) (fun h => ⟨h.1,h.2.1⟩),?_⟩
  intro e hu hne T ht
  rw [A.face,mem_insert,mem_insert,mem_singleton] at hu
  rcases hl with ⟨hpg,he,hg⟩|⟨hpm,htr,hm,hg,_⟩
  · subst p
    rcases hu.resolve_left hne with rfl|rfl
    · simpa only [hg,mem_insert,mem_singleton] using ht
    exact False.elim (notMem_empty _ (he ▸ ht))
  subst p t
  rcases hu.resolve_left hne with rfl|rfl
  · exact .inl (mem_singleton.mp (hg ▸ ht))
  exact .inr (mem_singleton.mp (hm ▸ ht))

include h hi

theorem u_failure (hu : i ∈ X.claimPending) : X.UFailure i f r d t := by
  have hn := (mem_filter.mp hu).2
  unfold Affordable at hn
  push Not at hn
  obtain ⟨K,P,Z,hn⟩ := hn
  have H := X.u_long A J ho hl
  refine ⟨P,Z,(X.u_obstacle_iff h hi A J ho Z).mp
    (fun H' => hn (X.local_86 h hi K P _ _ A J ho hl H')),
    fun hs => hn (X.giant_small h hi K P _ _ H hs),?_,?_⟩
  · exact fun Q => lt_of_not_ge (fun hh => hn (X.adaptive_giant h hi K P _ _ Q H hh))
  intro Q
  have hd : ¬ (79/2 + X.totalOrders P Q +
      (X.needLong X.paidSitesAll (X.selectedRule Z) Q i f : ℝ) ≤ 86) :=
    fun hh => hn (X.giant_dynamic h hi K P _ _ H Q hh)
  linarith only [hd]

omit A J ho hl in
theorem giant_failure (hu : i ∈ X.claimPending) (H : X.GiantResidual i) :
    ∃ f g m a r j' p b d t, C.ThirdGrowth (X.entry i) f g m r ∧
      C.Giant (X.entry i) f g m a r j' ∧ C.SideBase (X.entry i) f p b d t ∧
      t ∉ extended G F ∧ X.GiantLong i f ∧ X.UFailure i f r d t := by
  obtain ⟨f,g,m,r,a,j',p,b,d,t,R,A,J,ho,hl,_⟩ := H
  exact ⟨_,_,_,_,_,_,_,_,_,_,R,A,J,ho,X.u_long A J ho hl,X.u_failure h hi A J ho hl hu⟩

end
end Tuza.ColorPlan.RegularIndex
