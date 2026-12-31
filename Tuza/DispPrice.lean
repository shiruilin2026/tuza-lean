import Tuza.HardSites
import Tuza.DuoImproved

/-! # A transversal rules out the high-cost single-site cases. -/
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

variable {d p q l m a : Sym2 V}


def retainedSites : SiteSet F :=
  X.claimPending.filter fun i => ∀ T, ¬C.Dispensable (X.entry i) T

theorem retained_sub : X.retainedSites ⊆ X.claimPending := filter_subset _ _

def reserveSites : SiteSet F := univ \ X.retainedSites

theorem vacant_retains (hg : C.fullTriangles g = ∅) (he : g ∈ X.entry i) :
    ∀ T, ¬C.Dispensable (X.entry i) T := by
  rintro _ ⟨_,P,R,hP,_⟩
  exact notMem_empty _ (hg ▸ (hP.2 ⟨_,he⟩).full)

include h hi

theorem hard_retained : X.hardSites ⊆ X.retainedSites :=
  fun _ hh => mem_filter.mpr ⟨X.hard_sub hh,fun _ => X.hard_retains h hi hh⟩

theorem growing_retained (hu : i ∈ X.claimPending)
    (A : C.ThirdGrowth (X.entry i) e f g r)
    (J : C.SideBase (X.entry i) e g q d t) (ho : t ∉ extended G F) :
    i ∈ X.retainedSites := by
  obtain ⟨K',P',L',hn⟩ := X.unaffordable hu
  rcases X.third_bill h hi K' P' X.paidSitesAll (X.selectedRule L') A J ho with B|⟨rfl,hf⟩
  · exact False.elim (hn (X.claim_mark K' P' _ _ B))
  obtain ⟨p,B⟩ := A.basic.primary
  refine mem_filter.mpr ⟨hu,?_⟩
  rintro _ ⟨_,P,R,hP,_⟩
  let a : X.entry i := ⟨_,A.second⟩
  let b : X.entry i := ⟨_,A.last⟩
  have he₁ : P a = {f,p,t} := A.short_basic B (hf (hP.2 a).full)
  have he₂ : P b = {g,q,t} := mem_singleton.mp (A.singleton h J ▸ (hP.2 b).full)
  have hk₁ := C.tag_exterior ho ((hP.2 a).key_of_red h.feasible (by rw [he₁]; simp) J.red)
  have hk₂ := C.tag_exterior ho ((hP.2 b).key_of_red h.feasible (by rw [he₂]; simp) J.red)
  exact A.gm (congrArg Subtype.val (hP.1 (hk₁.symm.trans hk₂)))

theorem reserve_price (hu : i ∈ X.claimPending) (hr : i ∉ X.retainedSites) :
    X.MarkClaim K P D L i (185/2) := by
  have hw := X.claim_pending_sub hu
  have hh : ¬X.HardSite i := fun hn => hr (X.hard_retained h hi (mem_filter.mpr ⟨hu,hn⟩))
  rcases X.outer_pending h hi hw with A|⟨e,f,g,r,t,A,J,hb⟩|⟨e,f,g,r,t,A⟩|
      ⟨e,f,g,r,q,d,t,A,J,ho,_⟩|H|⟨e,f,g,r,p,A,hg,hb,B,hp⟩
  · rcases A with H|⟨_,H,_⟩|⟨_,_,_,_,_,_,H,_⟩
    · exact False.elim (hh (.inl H))
    · exact X.no_consent K P D L (H.pay (fun _ => noneAllowed _) (u := -11/2)
        (by rw [units_none]; norm_num)) (by norm_num)
    exact X.direct_M h K P D L H
  · exact X.duo_claim_mono K P D L (X.fifth_light h hi K P D L A J hb) (by norm_num)
  · have hn := (X.pending_facts (X.page_pending_sub hw)).2.2.1
    have hm : (C.fullTriangles g).Nonempty := nonempty_iff_ne_empty.mpr fun hv =>
      hr (mem_filter.mpr ⟨hu,X.vacant_retains hv A.third⟩)
    by_cases ht : r = t
    · subst t
      exact X.duo_claim_mono K P D L (X.duo_common_complete h hi K P D L A hm hn) (by norm_num)
    refine X.duo_claim_mono K P D L ?_ (show (92:ℝ) ≤ 185/2 by norm_num)
    rcases A.different_cases h ht hm with H|H
    · exact X.duo_different_direct h hi K P _ _ A H hn
    exact X.duo_different_direct h hi K P _ _ A.swap H hn
  · exact False.elim (hr (X.growing_retained h hi hu A J ho))
  · exact False.elim (hh (.inr H))
  exact False.elim (hr (mem_filter.mpr ⟨hu,X.vacant_retains hg A.last⟩))

end
end Tuza.ColorPlan.RegularIndex
