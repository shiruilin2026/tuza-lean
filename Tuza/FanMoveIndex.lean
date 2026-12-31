import Tuza.FanMoveCut
import Tuza.LatentSelection

/-! # Choosing one change per eligible fan, simultaneously -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

def moveSites := X.otherSites.filter fun i => ∃ e r P, C.FanMove (X.entry i) P e r

def changed (s : X.moveSites) := (mem_filter.mp s.property).2.choose
def introduced (s : X.moveSites) := (mem_filter.mp s.property).2.choose_spec.choose

theorem moved (s : X.moveSites) :
    ∃ P, C.FanMove (X.entry s) P (X.changed s) (X.introduced s) :=
  (mem_filter.mp s.property).2.choose_spec.choose_spec

def changedBases := univ.image X.changed
def moveReds := univ.image X.introduced

theorem red_injective : Function.Injective X.introduced := by
  intro s t heq
  obtain ⟨_,A⟩ := X.moved s
  obtain ⟨_,B⟩ := X.moved t
  obtain ⟨_,_,_,_,_,hA⟩ := A.position
  obtain ⟨_,_,_,_,_,hB⟩ := B.position
  have hs := X.in_class.mpr ⟨_,hA⟩
  have ht := X.in_class.mpr ⟨_,hB⟩
  rw [← heq] at ht
  have hn := (mem_sdiff.mp (mem_filter.mp s.property).1).2
  have hc : (X.fanClass (X.introduced s)).card ≤ 1 := by
    by_contra! hh
    exact hn (mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,hh⟩,hs⟩)
  exact Subtype.ext (card_le_one.mp hc _ hs _ ht)

theorem moves : C.Moves X.changedBases X.moveReds := by
  constructor
  intro e he
  obtain ⟨s,_,rfl⟩ := mem_image.mp he
  obtain ⟨P,H⟩ := X.moved s
  refine ⟨_,_,_,mem_image_of_mem _ (mem_univ s),H,?_⟩
  intro g hg hn
  obtain ⟨t,_,rfl⟩ := mem_image.mp hg
  obtain ⟨Q,L⟩ := X.moved t
  have hne : s ≠ t := fun he => hn (congrArg X.changed he)
  exact ⟨_,_,_,mem_image_of_mem _ (mem_univ t),L,fun he => hne
    (Subtype.ext (X.entry.injective he)),fun he => hne (X.red_injective he)⟩

include h
theorem changed_injective : Function.Injective X.changed := by
  intro s t he
  obtain ⟨P,A⟩ := X.moved s
  obtain ⟨Q,B⟩ := X.moved t
  obtain ⟨x,y,z,eq,hc,_⟩ := A.position
  obtain ⟨a,b,d,eq',hc',_⟩ := B.position
  obtain ⟨hp,hpc⟩ := mem_filter.mp A.book
  obtain ⟨hq,_⟩ := mem_filter.mp B.book
  obtain rfl := h.feasible.owner (mem_sdiff.mp hp).1 (mem_sdiff.mp hq).1
    (fixed_subset _ A.turn.old) (he.symm ▸ fixed_subset _ B.turn.old)
  have hh := card_le_one.mp ((h.feasible.valid _ (mem_sdiff.mp hp).1).closings_card hpc) _ hc _ hc'
  exact Subtype.ext (X.away h (show s(x,y) ∈ X.entry s by simp [eq,tri])
    (by rw [eq',hh]; simp [tri]))

theorem changed_count : X.changedBases.card = X.moveSites.card := by
  rw [changedBases,card_image_of_injective _ (X.changed_injective h),card_univ,Fintype.card_coe]

theorem not_special (s : X.moveSites) : X.entry s ∉ C.specialSingles := by
  obtain ⟨P,A⟩ := X.moved s
  exact A.separate

end
end Tuza.ColorPlan.RegularIndex
