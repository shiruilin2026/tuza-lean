import Tuza.Direct15DoubleRow
import Tuza.Direct16Available
import Tuza.Direct20WireDeal
import Tuza.Late21Partition

/-! # §§15–22. The late rows and their grouping
First separate the D′ clients. Among the remaining G and Z singles
use the repeated red grouping, keeping the singleton red classes on
the ordinary transfer sheet. The remaining sites are the local buyers. -/

namespace Tuza.ColorPlan.RegularIndex.Direct22.Groups
open Finset Sym2 FullCut Tuza.Requests Draft14
open scoped BigOperators Classical
noncomputable section
universe v
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs) (K : C.BlockKit) (P : X.Plans)
    (hr : ∀ i ∈ late X, LateRow X i)
    (hs : ∀ i ∈ late X, ∀ f g m r a d b l t, C.ThirdGrowth (X.entry i) f g m r →
      C.SideBase (X.entry i) f m a d r → C.SideBase (X.entry i) f g b l t → Available h K P i)

include hi hr hs

theorem other_rows {i : Fin (singleCount F)} (hl : i ∈ late X)
    (hp : ¬ ∃ A : Draft19.Client C (X.entry i), SinglePartner F (X.entry i) A.request)
    (hz : ¬ ∃ f r, C.LatePair (X.entry i) f r) : Available h K P i := by
  cases hr i hl with
  | prime H => exact (hp H).elim
  | paired H => exact (hz ⟨_,_,H⟩).elim
  | original A hf hg hb _ => exact available_original h hi K P A hf hg hb
  | duo hm => exact available_duo h hi K P hm
  | spoke H => exact availableU h hi K P hl H
  | double he A hg B ha hb _ => exact available2 h hi K P hl he A hg B ha hb
  | multiple he A hg B hp _ _ =>
    exact available16 h hi K P hl _ (MultipleRow.of_multiple16 he A hg B hp)
  | many he A hg hc _ _ _ =>
    exact available16 h hi K P hl _ (MultipleRow.of_many16 he A hg hc)
  | different A H ho hn _ _ _ =>
    rcases available_different h hi K P A H ho hn with H'|⟨_,_,_,_,_,hJ⟩
    · exact H'
    exact availableP h hi K P hl A H ho hn ⟨_,hJ⟩
  | shared A H J _ _ _ _ _ => exact hs i hl _ _ _ _ _ _ _ _ _ A H J

theorem group_rows :
    ∃ L : Direct22.Groups X, ∀ i, X.entry i ∈ L.other → Available h K P i := by
  let all := (late X).image X.entry
  let clients := all.filter fun S => ∃ A : Draft19.Client C S, SinglePartner F S A.request
  let rest := all \ clients
  let paired := rest.filter fun S => ∃ f r, C.LatePair S f r
  let other := rest \ paired
  have spec (i : clients) :
      ∃ A : Draft19.Client C i.val, SinglePartner F i.val A.request :=
    (mem_filter.mp i.property).2
  choose client partner using spec
  have pair (S : paired) : ∃ f r, C.LatePair S.val f r := (mem_filter.mp S.property).2
  choose f r hr' using pair
  let arm := fun S => if hS : S ∈ paired then f ⟨S,hS⟩ else C.extra ∅
  let red := fun S => if hS : S ∈ paired then r ⟨S,hS⟩ else C.extra ∅
  have hpair : ∀ S ∈ paired, C.LatePair S (arm S) (red S) := by
    intro S hS
    simp only [arm,red,dite_eq_left hS]
    exact hr' ⟨S,hS⟩
  obtain ⟨rep,gz,he,hdis,acc,hinj,_⟩ := LatePair.split h hi arm red hpair
  have front (j : gz) : Nonempty (Draft19.Front C j.val (red j.val)) :=
    Draft19.fronts h hi (hpair j.val (by rw [he]; exact mem_union_right _ j.property))
  have hg : other ∪ rep ∪ gz = rest := by
    rw [union_assoc,←he]
    exact sdiff_union_of_subset (filter_subset _ _)
  have hsep : Disjoint other (rep ∪ gz) := by
    rw [←he]
    exact disjoint_left.mpr (fun _ ha hb => (mem_sdiff.mp ha).2 hb)
  have hc : Disjoint clients rest :=
    disjoint_right.mpr fun _ ha hb => (mem_sdiff.mp ha).2 hb
  have ht : all = clients ∪ (other ∪ rep ∪ gz) := by
    rw [hg]
    exact (union_sdiff_of_subset (filter_subset _ _)).symm
  refine ⟨⟨clients,rep,gz,other,client,partner,acc,red,fun j => Classical.choice (front j),hinj,
    ht,by rwa [hg],(disjoint_union_right.mp hsep).1,
    disjoint_union_left.mpr ⟨(disjoint_union_right.mp hsep).2,hdis⟩⟩,?_⟩
  intro i hm
  change X.entry i ∈ other at hm
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hm
  obtain ⟨ha,hc⟩ := mem_sdiff.mp hm
  have hl : i ∈ late X := by simpa only [all,mem_image_of_mem,EmbeddingLike.apply_eq_iff_eq,
    mem_image,exists_eq_right] using ha
  exact other_rows h hi K P hr hs hl
    (fun h => hc (mem_filter.mpr ⟨ha,h⟩)) (fun h => hn (mem_filter.mpr ⟨hm,h⟩))

end
end Tuza.ColorPlan.RegularIndex.Direct22.Groups

