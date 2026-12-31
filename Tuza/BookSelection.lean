import Tuza.PoolEstimate
import Tuza.RemainingEstimate

/-! # Selecting all two-spoke and short-spoke sites for the common payment -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


def chosenY := (X.further.image X.entry).filter (fun S => ∃ e, C.AtY S e)
def chosenK := (X.further.image X.entry).filter (fun S =>
  S ∉ X.chosenY ∧ ∃ f g m p r j, C.KMember S f g m p r j)
def pooled := X.chosenY ∪ X.chosenK
def unpaid := (X.outsiders X.pooled).filter (fun i =>
    X.entry i ∉ C.specialSingles ∧ i ∉ X.latentSites ∧ 86 < X.poolPrice X.pooled i)
def bookGap := ∑ i ∈ X.unpaid, (X.poolPrice X.pooled i - 86)

theorem pooled_sub : X.pooled ⊆ X.further.image X.entry :=
  union_subset (filter_subset _ _) (filter_subset _ _)

theorem no_repeat : Disjoint X.chosenY X.chosenK :=
  disjoint_left.mpr fun _ ha hb => (mem_filter.mp hb).2.1 ha

theorem choose_Y [Nonempty V] : ∃ long : Edges V → Sym2 V, ∀ S ∈ X.chosenY, C.AtY S (long S) := by
  have H : ∀ S ∈ X.chosenY, ∃ e, C.AtY S e := fun _ hs => (mem_filter.mp hs).2
  letI : Nonempty (Sym2 V) := ⟨s(Classical.arbitrary V,Classical.arbitrary V)⟩
  choose! long hl using H
  exact ⟨long,hl⟩

theorem choose_K [Nonempty V] : Nonempty (C.KLabels X.chosenK) := by
  have H : ∀ S ∈ X.chosenK, ∃ f g m p r j, C.KMember S f g m p r j :=
    fun _ hs => (mem_filter.mp hs).2.2
  letI : Nonempty (Sym2 V) := ⟨s(Classical.arbitrary V,Classical.arbitrary V)⟩
  choose! f g m p r j hK using H
  exact ⟨⟨r,p,g,f,fun S hs => ⟨m S,j S,hK S hs⟩⟩⟩

theorem unpaid_sub : X.unpaid ⊆ X.unsettled := by
  intro i hu
  obtain ⟨hi,hs,hl,_⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1,hs,hl⟩

theorem unpaid_not_Y (hu : i ∈ X.unpaid) : ¬ ∃ e, C.AtY (X.entry i) e := by
  obtain ⟨hi,hn⟩ := mem_filter.mp (mem_filter.mp hu).1
  exact fun H => hn (mem_union_left _ (mem_filter.mpr ⟨mem_image_of_mem _ hi,H⟩))

theorem unpaid_not_K (hu : i ∈ X.unpaid) : ¬ ∃ f g m p r j, C.KMember (X.entry i) f g m p r j := by
  obtain ⟨hi,hn⟩ := mem_filter.mp (mem_filter.mp hu).1
  exact fun H => hn (mem_union_right _ (mem_filter.mpr ⟨mem_image_of_mem _ hi,
    fun hy => hn (mem_union_left _ hy),H⟩))

include h hi in
theorem unpaid_cases (hu : i ∈ X.unpaid) :
    C.WeakCase (X.entry i) ∨ (∃ o x y u, X.entry i = tri o x y ∧ C.ClassZ o x y u) := by
  rcases X.weak_or_fan (X.unpaid_sub hu) with W|⟨a,x,y,u,he,A⟩
  · exact .inl (W.partition h hi)
  rcases A.cases_YZ h hi with ⟨P,Q,B,hne⟩|⟨hx,hy⟩
  · exact False.elim (X.unpaid_not_Y hu ⟨_,a,x,y,u,P,Q,he,rfl,A.lengths,B,hne⟩)
  exact .inr ⟨a,x,y,u,he,A,hx,hy⟩

end
end Tuza.ColorPlan.RegularIndex
