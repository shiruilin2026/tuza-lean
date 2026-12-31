import Tuza.Direct16Paired
import Tuza.MultipleGraph

/-! ## §16. Actual endpoints and the two complementary lists -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {e f g k r p q d t : Sym2 V} {u v x y z : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

namespace RegularIndex
open Tuza.Requests
open Draft14 (Coin)
variable {X : C.RegularIndex} {i : Fin (singleCount F)}
    (A : X.MultipleRow i) (K : C.BlockKit) (P : X.Plans)

namespace MultipleRow


theorem receive_local16 : A.receive16 ⊆ A.localContacts := by
  unfold receive16
  split_ifs
  · exact Subset.rfl
  · exact subset_union_left
  · exact (filter_subset ..).trans subset_union_left
  exact empty_subset _

include h

theorem ask_receive16 : Disjoint A.ask16 A.receive16 := by
  by_cases hl : A.Linked
  · simp [ask16,hl]
  by_cases hh : A.High
  · have hd : A.receive16 = C.basicTriangles A.long := by simp [receive16,hl,hh]
    rw [hd]
    unfold ask16
    rw [ite_eq_right hl,ite_eq_left hh]
    split
    · exact (A.sides_disjoint h).symm
    simp
  unfold receive16
  rw [ite_eq_right hl,ite_eq_right hh]
  split
  · rename_i hd
    have hy : A.y16 ≠ 1 := by rw [hd.2]; decide
    unfold ask16
    rw [ite_eq_right hl,ite_eq_right hh,ite_eq_right hd.1,ite_eq_right hy]
    exact disjoint_left.mpr fun _ ht hu => (mem_sdiff.mp ht).2 hu
  simp

theorem receive_single16 (hi : C.DistinctInputs) (he : A.eligible16)
    (ht : T ∈ A.receive16) : SinglePartner F (X.entry i) T := by
  rcases mem_union.mp (A.receive_local16 ht) with hb|hb
  · exact A.haveLong h hb
  have hl : A.Linked := by
    by_contra hn
    have hu : A.receive16 ⊆ C.basicTriangles A.long := by
      unfold receive16
      rw [ite_eq_right hn]
      split_ifs <;> first | exact Subset.rfl | exact filter_subset .. | exact empty_subset _
    exact disjoint_left.mp (A.sides_disjoint h) (hu ht) hb
  change 2 ≤ A.x16 at hl
  exact he (A.two16 h hi (by omega)) T hb

theorem contact16 (ht : T ∈ A.localContacts) :
    A.demand16 T ∈ X.entry i ∧ T ∈ C.basicTriangles (A.demand16 T) := by
  obtain ⟨f,hf,hh⟩ := A.basic_at h ht
  rw [A.demand_eq16 h hf hh]
  exact ⟨hf,hh⟩

theorem joined16 (ht : T ∈ A.localContacts) (hs : SinglePartner F (X.entry i) T) :
    ∃ j, j ≠ i ∧ ∃ g r, C.PriorityJoin (X.entry i) (X.entry j) (A.demand16 T) g r ∧
      T = {A.demand16 T,g,r} := by
  obtain ⟨hf,hb⟩ := A.contact16 h ht
  obtain ⟨U,hU,hd,hm⟩ := hs
  obtain ⟨j,rfl⟩ := (X.mem _).mp hU
  obtain ⟨q,hq,hq'⟩ := not_disjoint_iff.mp hm
  obtain ⟨ht',g,hg,r,hr,he⟩ := C.mem_basicTriangles.mp hb
  rw [he,mem_insert,mem_insert,mem_singleton] at hq
  have heq : q = g := (hq.resolve_left fun he => hd (congrArg X.entry
    (X.away h hq' (he.symm ▸ hf)))).resolve_right (ne_of_mem_of_not_mem
      (mem_union_left _ (IsFeasible.single_sub hU hq')) hr)
  exact ⟨_,fun hh => hd (congrArg X.entry hh),_,_,⟨X.entry_single i,hU,hf,
    heq ▸ hq',hr,he ▸ ht'⟩,he⟩

theorem outside16 (ht : T ∈ A.localContacts) (hs : SinglePartner F (X.entry i) T)
    (hn : ¬X.ToRegular i T) :
    ∃ j ∈ X.outsideSites, j ≠ i ∧ ∃ f g r, C.PriorityJoin (X.entry i) (X.entry j) f g r ∧
      T = {f,g,r} := by
  obtain ⟨j,hj,g,r,J,hT⟩ := A.joined16 h ht hs
  refine ⟨j,mem_sdiff.mpr ⟨mem_univ _,fun hu => hn ?_⟩,hj,_,_,_,J,hT⟩
  exact ⟨⟨j,hu⟩,_,_,_,(J.common h.feasible).swap,hT.trans (insert_comm _ _ _)⟩

variable {j : Fin (singleCount F)}

theorem receive_disjoint16 (hi : C.DistinctInputs) (B : X.MultipleRow j) (hne : i ≠ j) :
    Disjoint A.receive16 B.receive16 := by
  refine disjoint_left.mpr fun T ht hu => ?_
  obtain ⟨f,hf,hT⟩ := A.basic_at h (A.receive_local16 ht)
  obtain ⟨g,r,J,rfl⟩ := X.basic_join h hne hf hT (B.basic_at h (B.receive_local16 hu))
  rw [insert_comm] at hu
  exact A.disjoint16 h hi J ht B rfl hu

theorem relay16 (hi : C.DistinctInputs) (B : X.MultipleRow j) (hne : i ≠ j)
    (ht : T ∈ A.ask16) (hu : T ∈ B.receive16) : A.limit16 T = 12 := by
  obtain ⟨f,hf,hT⟩ := A.basic_at h (A.ask_local16 ht)
  obtain ⟨g,r,J,rfl⟩ := X.basic_join h hne hf hT (B.basic_at h (B.receive_local16 hu))
  rw [insert_comm] at hu
  exact A.opponent16 h hi J ht (B.intake16 h hi J.flip hu)


end MultipleRow
end RegularIndex

end
end Tuza.ColorPlan
