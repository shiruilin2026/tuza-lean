import Tuza.ScarceGroup

/-! # Disjoint selection of all scarce and both book classes -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


open Tuza.Requests
variable (P : X.Plans)

variable (K : C.BlockKit) {D U : Finset (Edges V)} {p : ℝ}


def fanMembers := X.chosenY \ C.scarceSites
def shortMembers := X.chosenK \ C.scarceSites
def mainGroup := X.fanMembers ∪ (C.scarceSites ∪ X.shortMembers)

theorem main_eq : X.mainGroup = X.pooled ∪ C.scarceSites := by
  ext S
  simp only [mainGroup,fanMembers,shortMembers,pooled,mem_union,mem_sdiff]
  tauto

theorem scarce_sub : C.scarceSites ⊆ X.further.image X.entry := by
  intro S hs
  obtain ⟨_,hw,_⟩ := mem_filter.mp hs
  obtain ⟨i,rfl⟩ := (X.mem _).mp hw.1
  refine mem_image.mpr ⟨i,?_,rfl⟩
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,?_⟩,?_⟩
  · intro hm
    obtain ⟨_,e,he,H⟩ := mem_filter.mp hm
    exact hw.2.1 e he H
  · intro hg
    obtain ⟨r,_,hr⟩ := mem_biUnion.mp hg
    obtain ⟨f,H⟩ := X.in_class.mp hr
    exact hw.2.2 f r H
  intro hm
  exact hw.2.2 _ _ (X.moveLong_ok ⟨i,hm⟩)

theorem main_sub : X.mainGroup ⊆ X.further.image X.entry := by
  rw [X.main_eq]
  exact union_subset X.pooled_sub X.scarce_sub

theorem main_card :
    X.mainGroup.card = X.fanMembers.card + (C.scarceSites.card + X.shortMembers.card) := by
  have hd : Disjoint X.fanMembers (C.scarceSites ∪ X.shortMembers) := by
    refine disjoint_left.mpr fun S ha hb => ?_
    rcases mem_union.mp hb with hs|hs
    · exact (mem_sdiff.mp ha).2 hs
    exact disjoint_left.mp X.no_repeat (mem_sdiff.mp ha).1 (mem_sdiff.mp hs).1
  have hs : Disjoint C.scarceSites X.shortMembers :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
  rw [mainGroup,card_union_of_disjoint hd,card_union_of_disjoint hs]

theorem short_external : ∀ T ∈ X.shortMembers, ∀ z, T ≠ X.single z := by
  intro T hT z hz
  obtain ⟨i,hi,hI⟩ := mem_filter.mp (mem_sdiff.mp hT).1 |>.1 |> mem_image.mp
  have he : i = z.val := X.entry.injective (hI.trans hz)
  exact (mem_sdiff.mp (X.further_outside hi)).2 (he.symm ▸ z.property)

def mainLaw (C : ColorPlan G F) : GroupLaw V :=
  fun S e f r => fanLaw C S e f r ∨ C.FanPriority S e ∨ shortLaw C S e f r

theorem main_cross (J : C.PriorityJoin S T e f r) (Y : fanLaw C S e f r)
    (H : C.FanPriority T f ∨ shortLaw C T f e r)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs) : False := by
  change C.AtY S e at Y
  have hR := Y.restrictions h hi J
  rcases H with H|⟨k,m,a,t,j,B,hn⟩
  · exact hR.2.1 H
  apply hn
  rw [insert_comm]
  exact hR.2.2.2 _ _ _ _ B.toShortSpoke

include h hi in
theorem main_group [Nonempty V] :
    X.Team K P X.mainGroup (mainLaw C)
      (169/2 * X.fanMembers.card + (86 * C.scarceSites.card + 14 * C.release.card +
        86 * X.shortMembers.card)) := by
  obtain ⟨long,H⟩ := X.choose_Y
  obtain ⟨L⟩ := X.choose_K
  let L' : C.KLabels X.shortMembers :=
    ⟨L.red,L.spoke,L.short,L.long,fun S hs => L.valid S (mem_sdiff.mp hs).1⟩
  have Y := X.head_team P K (X.fan_group h hi P K long
    (D := X.fanMembers) (fun S hs => H S (mem_sdiff.mp hs).1))
  exact X.union_team h P K Y (X.scarce_group h hi P K L' X.short_external)
    fun _ _ _ _ _ J ha hb => main_cross J ha hb h hi

end
end Tuza.ColorPlan.RegularIndex
