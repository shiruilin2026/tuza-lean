import Tuza.Unified21Clients

/-! # Selecting every surviving G whose two recipients are in the main group

All eligible sites are selected. Sites previously sent to two scarce
recipients are kept, and the nontrivial red fibres keep their original
payment. Every additional customer sends at least one request to Y or K. -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (X : C.RegularIndex)

include h in
theorem mixed_destinations (A : C.TripleOne S e f g r t) (J : C.BaseKey f t)
    (he : (C.baseTriangles e).Nonempty) :
    Nonempty (X.MainG21 S) ∨
    ∃ T p, T ∉ X.mainGroup ∧ (C.PriorityJoin S T f p r ∨ C.PriorityJoin S T g p r) := by
  obtain ⟨a,x,y,rfl,rfl,rfl,rfl⟩ := A.coordinates h.feasible
  obtain ⟨u,rfl,_⟩ := A.paired_red h.feasible
  obtain ⟨v,rfl,H⟩ := A.long_join h.feasible J
  let W : C.Growing21 a x y u v := ⟨A,J,H⟩
  obtain ⟨Q,hQ⟩ := he
  obtain ⟨T,hT⟩ := W.first_request h hQ
  obtain ⟨U,hU⟩ := W.second_request h
  by_cases ht : T ∈ X.mainGroup
  case neg => exact .inr ⟨T,_,ht,.inl hT⟩
  by_cases hu : U ∈ X.mainGroup
  case neg => exact .inr ⟨U,_,hu,.inr hU⟩
  exact .inl ⟨⟨a,x,y,u,rfl,⟨T,ht⟩,hT,⟨U,hu⟩,hU⟩,v,W,⟨Q,hQ⟩⟩

include h in
theorem fan_destinations {o x y u : V} (A : C.ClassZ o x y u) :
    Nonempty (X.MainZ21 (tri o x y)) ∨
      ∃ T p, T ∉ X.mainGroup ∧
        (C.PriorityJoin (tri o x y) T s(o,x) p s(o,u) ∨
          C.PriorityJoin (tri o x y) T s(o,y) p s(o,u)) := by
  obtain ⟨T,U,hT,hU,_⟩ := A.requests h
  by_cases ht : T ∈ X.mainGroup
  case neg => exact .inr ⟨T,_,ht,.inl hT⟩
  by_cases hu : U ∈ X.mainGroup
  case neg => exact .inr ⟨U,_,hu,.inr hU⟩
  exact .inl ⟨⟨o,x,y,u,rfl,⟨T,ht⟩,hT,⟨U,hu⟩,hU⟩,A⟩

variable [Nonempty V]

def extraG21 := X.remainder21.filter fun i => Nonempty (X.MainG21 (X.entry i))
def extraGroup21 := X.extraG21.image X.entry
def soloGroup21 := X.gGroup21 ∪ X.extraGroup21
def mixedGroup21 := X.soloGroup21 ∪ X.repeated21
def afterMixed21 := X.after21 X.mixedGroup21

theorem card_extra21 : X.extraGroup21.card = X.extraG21.card :=
  card_image_of_injective _ X.entry.injective

theorem extra_residual21 (hi : S ∈ X.extraGroup21) :
    S ∈ X.residual21.image X.entry ∧ S ∉ X.repeated21 ∧ Nonempty (X.MainG21 S) := by
  obtain ⟨i,hp,rfl⟩ := mem_image.mp hi
  obtain ⟨hu,hg⟩ := mem_filter.mp hp
  obtain ⟨hr,hn⟩ := X.mem_remainder21.mp hu
  exact ⟨mem_image_of_mem _ hr,hn,hg⟩

theorem extra_outside21 : Disjoint X.gGroup21 X.extraGroup21 :=
  X.post_disjoint21 fun _ hs => (X.extra_residual21 hs).1

theorem solo_card21 : X.soloGroup21.card = X.gGroup21.card + X.extraG21.card := by
  rw [soloGroup21,card_union_of_disjoint X.extra_outside21,X.card_extra21]

theorem solo_outside21 : Disjoint X.soloGroup21 X.repeated21 := by
  rw [soloGroup21,disjoint_union_left]
  exact ⟨X.post_disjoint21 X.repeated_sub21,disjoint_left.mpr fun _ hs =>
    (X.extra_residual21 hs).2.1⟩

theorem mixed_card21 : X.mixedGroup21.card = X.soloGroup21.card + X.repeated21.card :=
  card_union_of_disjoint X.solo_outside21

theorem mixed_sub21 : X.mixedGroup21 ⊆ X.residual19.image X.entry := by
  have hs : X.residual21.image X.entry ⊆ X.residual19.image X.entry :=
    image_mono _ (filter_subset _ _)
  exact union_subset (union_subset X.gSub21 (fun _ ht => hs (X.extra_residual21 ht).1))
    (X.repeated_sub21.trans hs)

theorem mem_mixed21 :
    i ∈ X.afterMixed21 ↔ i ∈ X.remainder21 ∧ ¬ Nonempty (X.MainG21 (X.entry i)) := by
  rw [afterMixed21,after21,mixedGroup21,soloGroup21,extraGroup21,extraG21]
  simp only [mem_filter,mem_union,mem_image,X.entry.injective.eq_iff,exists_eq_right]
  simp only [remainder21,after21,mem_filter,mem_union]
  tauto

def solo21 (i : X.soloGroup21) : X.MainG21 i.val := by
  apply Classical.choice
  rcases mem_union.mp i.property with hs|hs
  · exact ⟨X.liftG21 (X.gChoice21 ⟨_,hs⟩)⟩
  exact (X.extra_residual21 hs).2.2

def senders21 (i : X.soloGroup21) := (X.solo21 i).toMainPair21
def requests21 := MainPair21.orders X.senders21

theorem mixed_external21 :
    X.extraG21.card ≤ (MixedReceipts.outside X.requests21).card := by
  rw [← X.card_extra21]
  refine MainPair21.count_external X.senders21 (D := X.extraGroup21) subset_union_right ?_
  intro i hi
  refine (X.solo21 i).external ?_
  obtain ⟨j,hj,hji⟩ := mem_image.mp (X.extra_residual21 hi).1
  rw [← hji]
  exact (X.mem_residual21.mp hj).2

end
end Tuza.ColorPlan.RegularIndex
