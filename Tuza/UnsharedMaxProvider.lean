import Tuza.UnsharedMaxDifferent

/-! # Paying all local providers at a uniform cost of 69 -/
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

theorem max_shared (A : C.ThirdGrowth (X.entry i) e f g r)
    (H : C.SideBase (X.entry i) e g a d r) (J : C.SideBase (X.entry i) e f m l t)
    (he : ∀ U n k, C.Incidence (X.entry i) U n k → C.Dispensable (X.entry i) U → n = e) :
    X.MaxProvide K i := by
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

theorem max_long (hu : i ∈ X.givers)
    (hl : ∃ e ∈ X.entry i, 2 ≤ (C.basicTriangles e).card) : X.MaxProvide K i := by
  obtain ⟨_,hn,T,n,k,I,hk,hd⟩ := mem_filter.mp hu
  obtain ⟨e,f,g,r,A⟩ := provider_shape h hi (X.giver_weak h hi hu) hn hd hl
  have hh : n ≠ g := by rintro rfl; exact A.empty _ hk
  obtain ⟨κ,hκ,hb⟩ := dispense_bases h hi A.single I hd
  have B := hb ⟨g,A.last⟩ hh.symm
  obtain ⟨a,d,t,H,tag⟩ := B.as_side A.last A.fm.symm
  have ho := A.outside h (k := κ ⟨g,A.last⟩) (.inr B)
  have ht : t ∉ extended G F := by rwa [C.exterior_tag tag ho]
  by_cases hne : t ≠ r
  · exact X.max_different h hi K hu A H ht hne
  obtain rfl := not_not.mp hne
  have hf : n ≠ f := by
    rintro rfl
    obtain ⟨p,P⟩ := A.basic.primary
    rw [A.short_basic P (I.basic hk)] at hd
    obtain ⟨l,M,hne⟩ := ManyDisp.off_basic h hi A.single A.second A.last A.gm
      P.triangle P.outer hd
    exact hne (A.same_key h (.inr (H.exterior ht).2) (.inr M))
  have he := ((A.location h I.2.2.1).resolve_right (not_or.mpr ⟨hf,hh⟩))
  obtain ⟨b,l,u,J,_⟩ := (hb ⟨f,A.second⟩ hf.symm).as_side A.second A.fg.symm
  exact X.max_shared h hi K A H J
    (fun U m j I' hd' => (dispense_unique h hi A.single I hd I' hd').trans he)

theorem max_provider (hu : i ∈ X.givers) : X.MaxProvide K i := by
  by_cases hl : ∃ e ∈ X.entry i, 2 ≤ (C.basicTriangles e).card
  · exact X.max_long h hi K hu hl
  push Not at hl
  exact X.give_short h hi K hu (fun e he => by have := hl e he; omega)

variable (E : Edges V) (R : SiteSet F)

omit h hi in
theorem max_provider_net (he : releasedEdges C ⊆ E) (H : X.MaxProvide K i)
    (hj : j ∈ X.outsiders X.paidSitesAll) (hij : i ≠ j) :
    X.NetClaim K P X.paidSitesAll L (X.giveContract E R j) i 69 := by
  obtain ⟨Y,hq,hY,hS⟩ := H
  let W := TicketSite.nil C (X.entry_single i)
  refine ⟨W,fun _ => X.noRequests,fun _ _ => Y,?_,?_,fun a => False.elim (notMem_empty _ a.property)⟩
  · refine (add_le_add le_rfl ((Rat.cast_le (K := ℝ)).mpr W.net_le)).trans ?_
    simp only [W,ClaimCost,Fintype.expect_const,X.no_orders,TicketSite.nil_fee,Rat.cast_zero,add_zero,zero_add]
    have hp := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at hp
    exact hp
  intro w
  constructor
  · intro b σ c s T hm hs
    obtain ⟨_,rfl,hg⟩ := hm.resolve_left (fun h => hij h.1)
    exact hY σ c T hg hs
  intro b σ c s T e k I hd hs hh
  obtain ⟨a,ha,ht⟩ := hS b σ c T e k I hd hs hh
  exact .inl ⟨j,hj,.inl ⟨rfl,.inl ⟨a,he ha,ht⟩⟩⟩

end
end Tuza.ColorPlan.RegularIndex
