import Tuza.IndependentLists

/-! # Payments which need no response from the rest of the graph -/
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

def independentSites := ((X.outsiders X.mainGroup).image X.entry).filter C.IndependentList
def paidSitesAll := X.mainGroup ∪ X.independentSites

theorem independent_sub : X.independentSites ⊆ X.further.image X.entry := by
  intro S hs
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_filter.mp hs).1
  exact mem_image_of_mem _ (mem_filter.mp hi).1

theorem all_sub : X.paidSitesAll ⊆ X.further.image X.entry := union_subset X.main_sub X.independent_sub

theorem all_card : X.paidSitesAll.card = X.mainGroup.card + X.independentSites.card := by
  refine card_union_of_disjoint (disjoint_left.mpr ?_)
  intro S hs hi
  obtain ⟨i,hout,rfl⟩ := mem_image.mp (mem_filter.mp hi).1
  exact (mem_filter.mp hout).2 hs

theorem individual_team (p : Edges V → ℝ)
    (H : ∀ S ∈ D, SelfPaid K S (p S)) :
    X.Team K P D (fun _ _ _ _ => False) (∑ S ∈ D, p S) := by
  unfold SelfPaid at H
  choose Y hp hY using H
  let A := fun i : D => Y i.val i.property
  refine ⟨MarkBuy.pack A,X.noRequests,?_,?_⟩
  · rw [X.no_orders,add_zero,← sum_coe_sort D p]
    refine (Rat.cast_le.mpr (MarkBuy.pack_bound A)).trans ?_
    rw [Rat.cast_sum]
    exact sum_le_sum fun i _ => hp i.val i.property
  intro b σ c S hs T e k I hd hn hdis
  exact False.elim (hY S hs b σ c T e k I hd hn
    (hdis.mono_right (subset_biUnion_of_mem (fun i => A i b σ c) (mem_univ (⟨S,hs⟩ : D)))))

include h hi

theorem independent_team : X.Team K P X.independentSites (fun _ _ _ _ => False)
    (86 * X.independentSites.card) := by
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  apply X.individual_team P K
  intro S hs
  obtain ⟨hs,hI⟩ := mem_filter.mp hs
  obtain ⟨i,_,rfl⟩ := mem_image.mp hs
  exact X.pay_independent h hi K hI

theorem combined_team [Nonempty V] :
    X.Team K P X.paidSitesAll (fun S e f r => mainLaw C S e f r ∨ False)
      (169/2 * X.fanMembers.card + (86 * C.scarceSites.card + 14 * C.release.card +
        86 * X.shortMembers.card) + 86 * X.independentSites.card) :=
  X.union_team h P K (X.main_group h hi P K) (X.independent_team h hi P K)
    (fun _ _ _ _ _ _ _ h => h)

end
end Tuza.ColorPlan.RegularIndex
