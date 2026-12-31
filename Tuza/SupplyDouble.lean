import Tuza.SupplyOffers
import Tuza.DuoManyOutside

/-! # Joint cost when all the released edges are bought -/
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

variable {d p q l m a : Sym2 V}



open BlockKit.OfferedPart

include h hi

theorem double_out (hu : i ∈ X.doubleGivers) :
    i ∈ X.outsiders X.paidSitesAll :=
  X.many_disp_outside h hi (mem_filter.mp hu).2 (mem_filter.mp (X.double_sub hu)).2.1

theorem give_double (hu : i ∈ X.doubleGivers) :
    ∃ Y : C.MarkBuy, markBill (C := C) Y ≤ 69 ∧
      (∀ σ c T, X.Gives i T → ¬K.secured false σ c T → ¬Disjoint T (Y false σ c)) ∧
      (∀ b σ c T e k, C.Incidence (X.entry i) T e k → ¬C.Dispensable (X.entry i) T →
        ¬K.secured b σ c T → Disjoint T (Y b σ c) → ∃ a ∈ releasedEdges C, a ∈ T) := by
  have hd := (mem_filter.mp hu).2
  obtain ⟨e,f,g,r,A⟩ := ManyDisp.growth h hi (X.entry_single i) hd
    (mem_filter.mp (X.double_sub hu)).2.1
  obtain ⟨⟨a,d,H⟩,⟨b,l,t,J⟩,he⟩ := X.supply_shared h hi A hd
  have h₁ := C.single_edge_blue h.feasible A.single A.first
  have h₂ := C.single_edge_blue h.feasible A.single A.second
  have ha : ∃ Z : C.MarkBuy, markBill (C := C) Z ≤ 18 ∧
      ∀ σ c T k, C.Incidence (X.entry i) T e k → ¬C.Dispensable (X.entry i) T →
        ¬K.secured true σ c T → ¬Disjoint T (Z true σ c) := by
    by_cases hm : t ∈ extended G F
    · obtain ⟨q,hq⟩ := C.tag_of_red J.red
      have hq' : q ∈ extended G F := by
        by_contra hq'
        exact hq' ((C.exterior_tag hq hq') ▸ hm)
      refine ⟨fun _ _ _ => ∅,by norm_num [markBill],?_⟩
      intro σ c T k I hn hs _
      obtain rfl := A.retained_match h hi H J I hn hq
      exact hs (history h I hq')
    by_cases hn : ∃ T k, C.Incidence (X.entry i) T e k ∧ ¬C.Dispensable (X.entry i) T
    · obtain ⟨T,k,I,hn⟩ := hn
      obtain ⟨p,hp,ht,rfl⟩ := A.retained_exterior h hi H J hm I hn
      obtain ⟨Z,hz,_,hw⟩ := heads (K := K) ht h₁ hp
      refine ⟨Z,hz,?_⟩
      intro σ c T k I hn hs hu
      obtain ⟨q,_,hT,rfl⟩ := A.retained_exterior h hi H J hm I hn
      exact hw true σ c _ hs hu ⟨rfl,contact_of_same_red hT ht rfl rfl⟩
    exact ⟨fun _ _ _ => ∅,by norm_num [markBill],fun _ _ _ _ I hh => False.elim (hn ⟨_,_,I,hh⟩)⟩
  obtain ⟨Z,hZ,hz⟩ := ha
  obtain ⟨p,B⟩ := A.basic.primary
  obtain ⟨W,hw,_,hW⟩ := ((blue_tail (K := K) h₁
    (h.feasible.occupied_edges (IsFeasible.single_sub A.single A.first))).pair
    (heads B.triangle h₂ B.trial.blue)).pair (tails B.triangle h₂ B.trial.blue)
  refine ⟨fun b σ c => Z b σ c ∪ W b σ c,
    (MarkBuy.union_bound (C := C) Z W).trans (by linarith only [hZ,hw]),?_,?_⟩
  · rintro σ c T ⟨f,k,I,_,hm⟩ hs hc
    obtain rfl := he _ _ _ I hm
    exact hW false σ c T hs (hc.mono_right subset_union_right) (.inl (.inl ⟨rfl,I.demand_mem⟩))
  intro coin σ c T n k I hn hs hc
  have hw := hW coin σ c T hs (hc.mono_right subset_union_right)
  rcases A.location h I.2.2.1 with rfl|rfl|rfl
  · cases coin
    · exact False.elim (hw (.inl (.inl ⟨rfl,I.demand_mem⟩)))
    exact False.elim (hz _ _ _ _ I hn hs (hc.mono_right subset_union_left))
  · by_cases ht : T ∈ C.basicTriangles n
    · obtain rfl := A.short_basic B ht
      cases coin
      · exact False.elim (hw (.inr ⟨rfl,rfl⟩))
      exact False.elim (hw (.inl (.inr ⟨rfl,rfl⟩)))
    obtain ⟨_,_,_,J,rfl⟩ := A.actual_short (mem_sdiff.mpr ⟨I.full,ht⟩)
    exact released_hit J.member
  obtain ⟨_,_,_,J,_,rfl⟩ := A.from_third h I.full
  exact released_hit J.member

end
end Tuza.ColorPlan.RegularIndex
