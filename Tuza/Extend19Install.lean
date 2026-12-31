import Tuza.Extend19Batch

/-! # Adding the exterior selections to the joint account -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)



open MixedReceipts
variable {E : Finset (Edges V)} {δ : ℝ} {I J : Type*} [Fintype I] [Fintype J] 

include h in
theorem OpenRegister19.with_ext19 (R : X.OpenRegister19 E δ I J) (all : Bool) :
    X.OpenRegister19 (E ∪ X.extGroup19 E all) (δ + X.extCredit19 E all)
      (I ⊕ ↥(fans (X.extOrder19 E all))) (J ⊕ ↥(rest (X.extOrder19 E all))) :=
  R.combine (X.ext_registered19 h _ _) (X.ext_disjoint19 _ _)

variable [Nonempty V] (X : C.RegularIndex) (all : Bool)

def paidExt19 := X.paidGZD19 ∪ X.extGroup19 X.paidGZD19 all

theorem openExt19 :
    i ∈ X.openClaims (X.paidExt19 all) ↔
      i ∈ X.openClaims X.paidGZD19 ∧ ¬ X.admitsExterior19 all (X.entry i) := by
  have hs (hm : i ∈ X.openClaims X.paidGZD19) :=
    (mem_filter.mp (X.openClaims_after X.paidGZD19 hm)).1
  constructor
  · intro hu
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
    have ho : i ∈ X.openClaims X.paidGZD19 := by
      refine mem_sdiff.mpr ⟨hu,fun h₁ => hn ?_⟩
      rcases mem_union.mp h₁ with ha|ha
      · exact mem_union_left _ ha
      exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp ha).1,
        mem_union_left _ (mem_filter.mp ha).2⟩)
    refine ⟨ho,fun hd => hn (mem_union_right _ (mem_filter.mpr ⟨hs ho,mem_union_right _ ?_⟩))⟩
    exact mem_image_of_mem X.entry (mem_filter.mpr ⟨ho,hd⟩)
  rintro ⟨hu,hn⟩
  obtain ⟨hu,hc⟩ := mem_sdiff.mp hu
  refine mem_sdiff.mpr ⟨hu,fun he => ?_⟩
  rcases mem_union.mp he with he|he
  · exact hc (mem_union_left _ he)
  obtain ⟨hr,he⟩ := mem_filter.mp he
  rcases mem_union.mp he with he|he
  · exact hc (mem_union_right _ (mem_filter.mpr ⟨hr,he⟩))
  obtain ⟨j,hj,he⟩ := mem_image.mp he
  obtain rfl := X.entry.injective he
  exact hn (mem_filter.mp hj).2


include h in
theorem remaining_ext19 {p : Sym2 V}
    (hu : i ∈ X.openClaims (X.paidExt19 all))
    (A : C.ThirdGrowth (X.entry i) e f g k) (hg : C.fullTriangles g = ∅)
    (hb : (C.baseTriangles f).card ≤ 1) (B : C.Primary f p k)
    (hp : SinglePartner F (X.entry i) {f,p,k}) :
    ∃ U, C.PriorityJoin (X.entry i) U f p k ∧
      (U ∉ X.mainGroup ∨ all = false ∧ U ∈ C.scarceSites ∧
        6 ≤ (C.fullTriangles e).card ∧
        ∃ q d t, C.SideBase (X.entry i) e f q d t ∧ t ∉ extended G F ∧
          C.PrimeRule (X.entry i) {f,p,k} {f,q,t} e f f) := by
  obtain ⟨hu,hn⟩ := (X.openExt19 all).mp hu
  obtain ⟨U,J,hm⟩ := X.unpaid_external19 h hu A hg hb B hp
  refine ⟨U,J,?_⟩
  by_cases hs : U ∈ X.mainGroup
  case neg => exact .inl hs
  obtain ⟨q,d,t,H,ht,D⟩ := hm.resolve_left (not_not.mpr hs)
  let L : X.Exterior19 (X.entry i) := ⟨e,f,p,k,f,{f,q,t},⟨U,hs⟩,J,D⟩
  have hc : ¬ L.Cheap := fun hc => hn ⟨L,.inl hc⟩
  exact .inr ⟨Bool.eq_false_iff.mpr (fun hh => hn ⟨L,.inr hh⟩),
    not_not.mp (fun hh => hc (.inl hh)),
    Nat.lt_of_not_ge (fun hh => hc (.inr hh)),q,d,t,H,ht,D⟩

include h hi in
theorem domainExt19 : X.paidExt19 all ⊆ X.pendingOutside19.image X.entry :=
  union_subset (union_subset (X.domainGZ21 h hi)
    ((X.fresh_sub19 _).trans (image_mono _ (X.residual_sub19 h hi))))
    ((X.ext_sub19 _ _).trans (image_mono _ (X.residual_sub19 h hi)))

theorem priorExt19 : X.lateClients ⊆ X.paidExt19 all :=
  X.prior_included21.trans (subset_union_left.trans subset_union_left)

include h hi in
theorem solutionExt19 (P : X.Plans) (K : C.BlockKit) :
    ∃ (A : C.Corrections K) (R : Repairs G F), A.Buys X.moveReds ∧
      Cut.IntegerBill 21 (5 * packingNumber G) (fun x => A.count true (Cut.color x)) ∧
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 +
        3/2 * X.fanMembers.card + 4 * X.zSites19.card + 21/2 * X.dSites19.card +
        (X.creditGZD19 + X.extCredit19 X.paidGZD19 all) + 10 * (X.discounted (X.paidExt19 all)).card ≤
       86 * (singleCount F : ℝ) + (X.reducedAfter21 (X.paidExt19 all) + 14 * C.release.card +
         30 * X.moveSites.card) + 44 * ((R.omitEdges.card : ℝ) - R.buy.card) :=
  (((X.registeredGZ21 h hi).combine (X.fresh_registered19 h _) (X.fresh_disjoint19 _)).asOpen19.with_ext19
    h all).reduced_solution h hi (X.priorExt19 all) (X.domainExt19 h hi all) P K

end
end Tuza.ColorPlan.RegularIndex

