import Tuza.LatentIndex

/-! # Simultaneous free omissions at strong singles and fans -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


def latentSites := X.otherSites.filter fun i => ∃ e ∈ X.entry i, C.SafeLatent e

def latentEdge (s : X.latentSites) := (mem_filter.mp s.property).2.choose

theorem latent_data (s : X.latentSites) :
    X.latentEdge s ∈ X.entry s ∧ C.SafeLatent (X.latentEdge s) :=
  (mem_filter.mp s.property).2.choose_spec

def latentOmit := univ.image X.latentEdge

def extraOmit := X.freeOmit ∪ X.latentOmit

include h

theorem latent_count : X.latentOmit.card = X.latentSites.card := by
  have hin : Function.Injective X.latentEdge := by
    intro s t he
    exact Subtype.ext (X.away h (X.latent_data s).1 (he.symm ▸ (X.latent_data t).1))
  rw [latentOmit,card_image_of_injective _ hin,card_univ,Fintype.card_coe]

theorem latent_unique (s t : X.latentSites)
    (A : C.LatentChoice (X.latentEdge s) k)
    (B : C.LatentChoice (X.latentEdge t) k) : s = t := by
  have hs := X.in_class.mpr (A.fan h (X.entry_single _) (X.latent_data s).1)
  have ht := X.in_class.mpr (B.fan h (X.entry_single _) (X.latent_data t).1)
  have hn := (mem_sdiff.mp (mem_filter.mp s.property).1).2
  have hc : (X.fanClass k).card ≤ 1 := by
    by_contra! hh
    exact hn (mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hh⟩,hs⟩)
  exact Subtype.ext (card_le_one.mp hc _ hs _ ht)

theorem base_unused (he : e ∈ X.omissions ∪ X.freeOmit) : C.UnusedChoice e := by
  rcases mem_union.mp he with he|he
  · obtain ⟨s,_,rfl⟩ := mem_image.mp he
    exact (X.site s).unused
  obtain ⟨s,_,rfl⟩ := mem_image.mp he
  exact (X.free_data s).2

theorem pays_extra : C.PaysChoices X.extraOmit ∅ := by
  constructor
  · intro f hf I hI hc
    rcases mem_union.mp hf with hh|hh
    · exact (X.pays_free h).closing f hh I hI hc
    obtain ⟨s,_,rfl⟩ := mem_image.mp hh
    exact (X.latent_data s).2.2.closing _ (mem_singleton_self _) I hI hc
  intro x y p hf I J R
  rcases mem_union.mp hf with hh|hh
  · exact (X.pays_free h).choice _ _ _ hh I J R
  obtain ⟨s,_,he⟩ := mem_image.mp hh
  exact (X.latent_data s).2.2.choice _ _ _ (mem_singleton.mpr he.symm) I J R

include hi
theorem latent_disjoint : Disjoint (X.omissions ∪ X.freeOmit) X.latentOmit := by
  refine disjoint_right.mpr fun e he he' => ?_
  obtain ⟨s,_,eq⟩ := mem_image.mp he
  have A := X.base_unused h he'
  rw [← eq] at A
  obtain ⟨k,a,b,x,u,hh,_,L⟩ := (X.latent_data s).2.1
  rw [hh] at A
  exact L.lengths.no_unused h hi (by simp [tri] : s(a,b) ∈ tri a b x) A

theorem extra_disjoint : Disjoint X.omissions X.extraOmit :=
  disjoint_union_right.mpr ⟨X.free_disjoint h,(X.latent_disjoint h hi).mono_left subset_union_left⟩

theorem extra_count : X.extraOmit.card = X.freeSites.card + X.latentSites.card := by
  rw [extraOmit,card_union_of_disjoint ((X.latent_disjoint h hi).mono_left subset_union_right),
    X.free_count h,X.latent_count h]

theorem latent_selection : C.OmissionSelection (X.omissions ∪ X.extraOmit) := by
  rw [extraOmit,← union_assoc]
  apply LengthSelection.selection h hi
  have locate (e) (he : e ∈ (X.omissions ∪ X.freeOmit) ∪ X.latentOmit)
      (k) (A : C.LatentChoice e k) : ∃ s, X.latentEdge s = e := by
    rcases mem_union.mp he with hh|hh
    · obtain ⟨a,b,x,u,rfl,_,L⟩ := A
      exact False.elim (L.lengths.no_unused h hi (by simp [tri] : s(a,b) ∈ tri a b x)
        (X.base_unused h hh))
    obtain ⟨s,_,heq⟩ := mem_image.mp hh
    exact ⟨_,heq⟩
  constructor
  · intro e he
    rcases mem_union.mp he with hh|hh
    · exact .inl (X.base_unused h hh)
    obtain ⟨s,_,rfl⟩ := mem_image.mp hh
    exact .inr (X.latent_data s).2.1
  intro e he f hf k A B
  obtain ⟨s,rfl⟩ := locate e he k A
  obtain ⟨t,rfl⟩ := locate f hf k B
  exact congrArg _ (X.latent_unique h s t A B)

theorem latent_repair (P : X.Plans) :
    ∃ R : Repairs G F, (∑ s, (1 - P.p s)) + X.freeSites.card + X.latentSites.card ≤
      (R.omitEdges.card : ℝ) - R.buy.card := by
  let L := X.listsWith h hi (X.latent_selection h hi) (X.pays_extra h) (X.extra_disjoint h hi)
  refine ⟨L.repairs P,?_⟩
  have hn := L.net P
  rw [show L.otherOmit = X.extraOmit from rfl,show L.otherBuy = ∅ from rfl,
    X.extra_count h hi,card_empty,Nat.cast_zero,sub_zero,Nat.cast_add,← add_assoc] at hn
  exact le_trans (add_le_add (add_le_add P.saving le_rfl) le_rfl) hn

end
end Tuza.ColorPlan.RegularIndex
