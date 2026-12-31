import Tuza.UnsharedRegularBill
import Tuza.UnsharedClaim

/-! # A regular neighbor, even at a long list, need not incur a flat per-contact charge -/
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

variable {a b m d p : Sym2 V} {j' : PageGroup (Sym2 V)}

def GiantPressure (i : Fin (singleCount F)) (f : Sym2 V) (P : X.Plans)
    (L : C.KLabels X.shortMembers) : Prop :=
  (X.enabledOrders P i f).card ≤ 4 ∧
    ((C.exteriorBases f).Nonempty → (X.enabledOrders P i f).card ≤ 2) ∧
    49/2 < 4 * (X.enabledOrders P i f).card +
      X.headCost X.paidSitesAll (X.selectedRule L) i (X.nonregularList i f) +
      27/2 * (C.exteriorBases f).card

include h hi
theorem giant_pressure (hu : i ∈ X.claimPending) (hr : X.GiantResidual i) :
    ∃ f g m r a j' p b d t, C.ThirdGrowth (X.entry i) f g m r ∧
      C.Giant (X.entry i) f g m a r j' ∧ C.SideBase (X.entry i) f p b d t ∧ t ∉ extended G F ∧
      ((p = g ∧ C.fullTriangles m = ∅ ∧ C.fullTriangles g = {{g,a,r},{g,b,t}}) ∨
      (p = m ∧ t = r ∧ C.fullTriangles m = {{m,b,r}} ∧ C.fullTriangles g = {{g,a,r}} ∧
        C.exteriorBases f = ∅)) ∧
      ∃ P L, X.GiantPressure i f P L := by
  obtain ⟨f,g,m,r,a,j',p,b,d,t,A,E,J,ho,hh,_⟩ := hr
  refine ⟨_,_,_,_,_,_,_,_,_,_,A,E,J,ho,hh,?_⟩
  by_contra hn
  apply (mem_filter.mp hu).2
  intro K P L
  have hq : 4 * (X.enabledOrders P i f).card +
      X.headCost X.paidSitesAll (X.selectedRule L) i (X.nonregularList i f) +
      27/2 * (C.exteriorBases f).card ≤ 49/2 := by
    obtain ⟨hl,hE⟩ := X.enabled_long h P E J ho hi
    exact le_of_not_gt fun hv => hn ⟨P,L,hl,hE,hv⟩
  apply X.claim_mark
  rcases hh with ⟨hpg,he,hg⟩|⟨hpm,htr,_,hg,_⟩
  · subst p
    exact X.regular_giant h hi K P _ _ E J ho he hg hq
  subst p t
  have B : C.Primary g a r := ⟨E.triangle,E.ordinary.nonbase,E.outer⟩
  exact X.regular_third_spoke h hi K P _ _ A J B E.ordinary
    (by rw [hg];exact singleton_subset_iff.mpr B.basic) hq

omit h hi in
theorem GiantPressure.nonregular {X : C.RegularIndex} {P : X.Plans}
    {L : C.KLabels X.shortMembers} (H : X.GiantPressure i f P L)
    (he : (C.exteriorBases f).card ≤ 1) :
    (if (C.exteriorBases f).Nonempty then 3 else 17/2) <
      X.headCost X.paidSitesAll (X.selectedRule L) i (X.nonregularList i f) := by
  obtain ⟨hl,hh,hq⟩ := H
  split
  · rename_i hne
    have h₁ : ((X.enabledOrders P i f).card : ℚ) ≤ 2 := by exact_mod_cast hh hne
    have h₂ : ((C.exteriorBases f).card : ℚ) ≤ 1 := by exact_mod_cast he
    linarith only [h₁,h₂,hq]
  rename_i hem
  rw [not_nonempty_iff_eq_empty.mp hem,card_empty,Nat.cast_zero] at hq
  have h₁ : ((X.enabledOrders P i f).card : ℚ) ≤ 4 := by exact_mod_cast hl
  linarith only [h₁,hq]

end
end Tuza.ColorPlan.RegularIndex
