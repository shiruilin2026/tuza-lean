import Tuza.PairObservation
import Tuza.NetEstimate
import Tuza.SelectedBound

/-! # Simultaneous commitments for a maximal family of disjoint request pairs -/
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


abbrev SiteSet (F : GroupFamily (Sym2 V)) := Finset (Fin (singleCount F))

def PairedTerms (B : SiteSet F) (M : Contract C) :=
  ∀ i ∈ B, ∃ j ∈ B, i ≠ j ∧ ∃ T H J u,
    X.PairTerms i T H J ∧ Pledges M i T H J u ∧ Pledges M j T J H (!u)

def NoCommonRequest (B : SiteSet F) :=
  ∀ i ∈ B, ∀ j ∈ B, i ≠ j → ∀ T, X.PrimeAt i T → ¬ X.PrimeAt j T

include h

theorem choose_pairs (A : SiteSet F) :
    ∃ B ⊆ A, X.NoCommonRequest (A \ B) ∧ ∃ M, X.PairedTerms B M := by
  let candidates := A.powerset.filter fun B => ∃ M, X.PairedTerms B M
  have hn : candidates.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),fun _ _ _ _ _ _ => False,
      fun i hi => False.elim (notMem_empty _ hi)⟩⟩
  obtain ⟨B,hB,hmax⟩ := exists_max_image candidates card hn
  obtain ⟨hb,M,hM⟩ := mem_filter.mp hB
  have hsub := mem_powerset.mp hb
  refine ⟨B,hsub,?_,M,hM⟩
  intro i hi j hj hne T hi' hj'
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  obtain ⟨hj,hjB⟩ := mem_sdiff.mp hj
  obtain ⟨H,J,hH,hJ⟩ := X.pair_terms h hne hi' hj'
  let M' : Contract C := fun a w s b c U =>
    if a = i then U = T ∧ pairedDuty T H J true s b c
    else if a = j then U = T ∧ pairedDuty T J H false s b c
    else M a w s b c U
  have hI : Pledges M' i T H J true := by simp [Pledges,M']
  have hJ' : Pledges M' j T J H false := by simp [Pledges,M',hne.symm]
  have same (a) (ha : a ∈ B) : M' a = M a := by
    funext w s b c U
    have hx : a ≠ i := fun he => hn (he ▸ ha)
    have hy : a ≠ j := fun he => hjB (he ▸ ha)
    simp [M',hx,hy]
  have hnew : X.PairedTerms (insert i (insert j B)) M' := by
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact ⟨j,by simp,hne,T,H,J,true,hH,hI,hJ'⟩
    rcases mem_insert.mp ha with rfl|ha
    · exact ⟨i,by simp,hne.symm,T,J,H,false,hJ,hJ',hI⟩
    obtain ⟨b,hb,hne',R,Y,Z,u,hp,hu,hv⟩ := hM a ha
    refine ⟨b,by simp [hb],hne',R,Y,Z,u,hp,?_,?_⟩
    · unfold Pledges at hu ⊢
      rwa [same a ha]
    unfold Pledges at hv ⊢
    rwa [same b hb]
  have hh := hmax (insert i (insert j B)) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hi (insert_subset hj hsub)),M',hnew⟩)
  rw [card_insert_of_notMem (by simp [hne,hn]),card_insert_of_notMem hjB] at hh
  omega

theorem paired_net {B : SiteSet F} {M : Contract C}
    (hb : B ⊆ X.outsiders D) (hm : X.PairedTerms B M) (hi : i ∈ B) :
    X.NetClaim K P D L M i (687/8) := by
  obtain ⟨j,hj,_,_,_,_,_,A,H,J⟩ := hm i hi
  exact X.terms_net h K P D L M A (hb hi) (hb hj) H J

end
end Tuza.ColorPlan.RegularIndex

