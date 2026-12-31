import Tuza.PrimeAlone
import Tuza.PairTotal
import Tuza.DuoNetSelected
import Tuza.MultipleContract

/-! # Sites with two open designations or multiple additions have no dispensable contact. -/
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


def HardSite (i : Fin (singleCount F)) :=
  (∃ T U, C.PatternP (X.entry i) T U ∧ OpenTriad G F T ∧ OpenTriad G F U) ∨
  (∃ u v x, X.entry i = tri u v x ∧ C.MultipleLengths u v x ∧ C.fullTriangles s(u,v) = ∅)

def hardSites : SiteSet F := X.claimPending.filter X.HardSite

theorem hard_sub : X.hardSites ⊆ X.claimPending := filter_subset _ _

theorem hard_out : X.hardSites ⊆ X.outsiders X.paidSitesAll :=
  X.hard_sub.trans (X.claim_pending_sub.trans (X.page_pending_sub.trans X.pending_smaller))

include h hi

theorem hard_retains (hh : i ∈ X.hardSites) : ¬C.Dispensable (X.entry i) T := by
  rintro ⟨_,P,R,hP,_⟩
  rcases (mem_filter.mp hh).2 with ⟨T,U,A,_⟩|⟨u,v,x,he,A,hg⟩
  · obtain ⟨o,_,hc,f,q,d,H⟩ := (C.structured h hi).2 _ (X.entry_single i) P R hP
    obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp (show 1 < _ from hc.symm ▸ Nat.one_lt_two)
    obtain ⟨e,_,_,_,he⟩ := A.rules
    have only (j : X.entry i) (hj : j ≠ o) : j.val = e := by
      obtain ⟨g,hg,ht,_⟩ := H.calls j hj
      have hn := C.no_single_book h (X.entry_single i) H.red H.eq j (C.ordinary hg) (fixed_subset _ ht)
      rcases he (hP.2 j) with hh|hh|hh
      · exact hh
      · exact False.elim (hn (hh.symm ▸ A.first))
      exact False.elim (hn (hh.symm ▸ A.second))
    exact hne (Subtype.ext ((only a (mem_erase.mp ha).1).trans (only b (mem_erase.mp hb).1).symm))
  have hf : s(u,v) ∈ X.entry i := by rw [he]; simp [tri]
  exact notMem_empty _ (hg ▸ (hP.2 ⟨_,hf⟩).full)

omit hi in
theorem hard_other (I : C.Incidence (X.entry i) T e k)
    (hj : j ≠ i) (ht : ¬Disjoint T (X.entry j)) :
    ∃ g r, C.Incidence (X.entry j) T g r := by
  obtain ⟨l,hl,f,r,_,_,J⟩ := X.opposite_site h I
    ⟨_,X.entry_single j,fun hh => hj (X.entry.injective hh),ht⟩
  obtain rfl := X.other_unique h I (X.incident_meets J) hl ht hj
  exact ⟨_,_,J⟩

theorem hard_neighbor (I : C.Incidence (X.entry i) T e k)
    (ha : X.Near X.paidSitesAll i T ∨ X.FacingDisp i T) :
    ∃ j ∉ X.hardSites, ∃ g r, C.Incidence (X.entry j) T g r := by
  rcases ha with ⟨j,hj,hm,ht⟩|⟨j,_,hj,ht,hd⟩
  · exact ⟨j,fun hn => (mem_filter.mp (X.hard_out hn)).2 hm,X.hard_other h I hj ht⟩
  exact ⟨j,fun hn => X.hard_retains h hi hn hd,X.hard_other h I hj ht⟩

end
end Tuza.ColorPlan.RegularIndex
