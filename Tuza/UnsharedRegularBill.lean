import Tuza.UnsharedOrders

/-! # A single joint fee for the regular part of a U member's long list -/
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

variable {a b m d p : Sym2 V} {j' : PageGroup (Sym2 V)}

include h hi

theorem list_ordered (A : C.Giant (X.entry i) f g m a r j')
    (J : C.SideBase (X.entry i) f p b d t) (ho : t ∉ extended G F) {q : ℚ}
    (hq : 4 * (X.enabledOrders P i f).card +
      X.headCost D L i (X.nonregularList i f) ≤ q) :
    X.PartialBill K P D L i (headSet (C.basicTriangles f)) (↑q : ℝ) := by
  have hc : X.AllowedHeads i (C.basicTriangles f) := by
    refine X.basic_guarded h rfl A.first ?_
    intro U e k W hk hd
    exact A.guard_addition h hi W hk hd J.edge J.other (J.exterior ho)
  have HB := X.set_bill h hi K P D L (E := X.nonregularList i f) (i := i)
    (fun _ ht => ⟨A.single_partner h (mem_filter.mp ht).1,f,A.first,(mem_filter.mp ht).1⟩)
    (fun _ ht => hc _ (mem_filter.mp ht).1)
  obtain ⟨Q,Y,hY,hy⟩ := X.join_bill K P D L (X.regular_list h hi K P D L A.first) HB
  refine ⟨Q,Y,hY.trans (by exact_mod_cast hq),?_⟩
  intro w b σ c s T e k I hd hn ha ht
  apply hy _ _ _ _ _ _ _ _ I hd hn ha
  by_cases H : X.ToRegular i T
  · exact .inl ⟨ht,H⟩
  exact .inr ⟨ht.1,mem_filter.mpr ⟨ht.2,H⟩⟩

theorem regular_giant (A : C.Giant (X.entry i) f g m a r j')
    (J : C.SideBase (X.entry i) f g b d t) (ho : t ∉ extended G F)
    (he : C.fullTriangles m = ∅)
    (hg : C.fullTriangles g = {{g,a,r},{g,b,t}})
    (hq : 4 * (X.enabledOrders P i f).card + X.headCost D L i (X.nonregularList i f) +
      27/2 * (C.exteriorBases f).card ≤ 49/2) : X.MarkPageBill K P D L i 86 := by
  refine X.finish_set K P D L rfl (A.giant_offer h J ho K hq
    (A.short_home h J he hg K) (A.short_site h J ho K) ?_)
    (X.list_ordered h hi K P D L A J ho le_rfl)
  intro e hu hne T ht
  rw [A.face,mem_insert,mem_insert,mem_singleton] at hu
  rcases hu.resolve_left hne with rfl|rfl
  · simpa only [hg,mem_insert,mem_singleton] using ht
  exact False.elim (notMem_empty _ (he ▸ ht))

theorem regular_third_spoke (A : C.ThirdGrowth (X.entry i) f g m r)
    (J : C.SideBase (X.entry i) f m b d r) (B : C.Primary g a r) (H : C.OrdinarySpoke a)
    (hg : C.fullTriangles g ⊆ C.basicTriangles g)
    (hq : 4 * (X.enabledOrders P i f).card + X.headCost D L i (X.nonregularList i f) +
      27/2 * (C.exteriorBases f).card ≤ 49/2) : X.MarkPageBill K P D L i 86 := by
  obtain ⟨j',E⟩ := A.third_giant h J B H
  refine X.finish_set K P D L rfl (E.giant_offer h J B.outer K hq
    (A.third_short_home h J K B hg) (E.third_site h J K) ?_)
    (X.list_ordered h hi K P D L E J B.outer le_rfl)
  intro e hu hne T ht
  rcases (A.location h hu).resolve_left hne with rfl|rfl
  · exact .inl (A.short_basic B (hg ht))
  exact .inr (mem_singleton.mp ((A.singleton h J) ▸ ht))

end
end Tuza.ColorPlan.RegularIndex
