import Tuza.UnsharedOffer
import Tuza.ClaimPrice

/-! # Quantitative residual for the one-addition spoke cases -/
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

def GiantResidual (i : Fin (singleCount F)) : Prop :=
  ∃ f g m r a j' p b d t, C.ThirdGrowth (X.entry i) f g m r ∧
    C.Giant (X.entry i) f g m a r j' ∧ C.SideBase (X.entry i) f p b d t ∧ t ∉ extended G F ∧
    ((p = g ∧ C.fullTriangles m = ∅ ∧ C.fullTriangles g = {{g,a,r},{g,b,t}}) ∨
      (p = m ∧ t = r ∧ C.fullTriangles m = {{m,b,r}} ∧ C.fullTriangles g = {{g,a,r}} ∧
        C.exteriorBases f = ∅)) ∧
    (C.exteriorBases f).card ≤ 1 ∧
    (∃ L : C.KLabels X.shortMembers, 49/2 <
      X.headCost X.paidSitesAll (X.selectedRule L) i (C.basicTriangles f) +
        27/2 * (C.exteriorBases f).card)

include h hi

theorem giant_pending (hu : i ∈ X.claimPending) (A : C.ThirdGrowth (X.entry i) f g m r)
    (he : C.fullTriangles m = ∅) (hc : (C.baseTriangles g).card ≤ 1)
    (B : C.Primary g a r) (H : C.OrdinarySpoke a) : X.GiantResidual i := by
  obtain ⟨_,_,_,_,hn,_⟩ := X.pending_facts (X.page_pending_sub (X.claim_pending_sub hu))
  obtain ⟨j',b,d,t,E,J,ho,hg⟩ := A.spoke_outside h he hc B H hn
  refine ⟨_,_,_,_,_,_,_,_,_,_,A,E,J,ho,.inl ⟨rfl,he,hg⟩,E.long_options h,?_⟩
  by_contra ha
  apply (mem_filter.mp hu).2
  intro K P L
  exact X.claim_mark K P _ _ (X.giant_bill h hi K P _ _ E J ho he hg
    (le_of_not_gt (fun hv => ha ⟨L,hv⟩)))

theorem third_spoke_pending (hu : i ∈ X.claimPending) (A : C.ThirdGrowth (X.entry i) f g m r)
    (J : C.SideBase (X.entry i) f m b d r) (B : C.Primary g a r) (H : C.OrdinarySpoke a)
    (hg : C.fullTriangles g ⊆ C.basicTriangles g) : X.GiantResidual i := by
  obtain ⟨j',E⟩ := A.third_giant h J B H
  have hx := A.third_no_base h J E
  have hs : C.fullTriangles g = {{g,a,r}} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨C.basic_sub_full _ B.basic,?_⟩
    exact fun _ ht => A.short_basic B (hg ht)
  refine ⟨_,_,_,_,_,_,_,_,_,_,A,E,J,B.outer,.inr ⟨rfl,rfl,A.singleton h J,hs,hx⟩,
    E.long_options h,?_⟩
  by_contra ha
  apply (mem_filter.mp hu).2
  intro K P L
  refine X.claim_mark K P _ _ (X.third_spoke_bill h hi K P _ _ A J B H hg ?_)
  exact le_of_not_gt (fun hv => ha ⟨L,by simpa [hx] using hv⟩)

end
end Tuza.ColorPlan.RegularIndex
