import Tuza.MultiplePrimeFinePaid

/-! # One crossing purchase for all basic contacts of a blocking site -/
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






theorem y_witness (hs : {S} ∈ F) (H : C.AtY S f) : ∃ r, C.FanWitness S f r := by
  obtain ⟨o,x,y,u,_,_,he,hf,hL,_⟩ := H
  exact ⟨s(o,u),hs,_,_,_,_,he,hf,rfl,hL⟩

include h in
theorem free_unique (hs : {S} ∈ F)
    (hf : f ∈ S) (hg : g ∈ S)
    (H : S ∈ C.scarceSites ∨ C.AtY S f) (J : S ∈ C.scarceSites ∨ C.AtY S g)
    (ht : (C.basicTriangles f).Nonempty) (hu : (C.basicTriangles g).Nonempty) : f = g := by
  by_cases hm : S ∈ C.scarceSites
  · by_contra hne
    exact ((mem_filter.mp hm).2.2 f hf g hg hne).elim ht.ne_empty hu.ne_empty
  obtain ⟨_,Y⟩ := y_witness hs (H.resolve_left hm)
  obtain ⟨_,Z⟩ := y_witness hs (J.resolve_left hm)
  exact (Y.unique h Z).1

include h hi

theorem free_site (H : X.entry i ∈ C.scarceSites ∨ C.AtY (X.entry i) f) :
    i ∈ X.reserveSites \ X.givers := by
  have hn : i ∉ X.claimPending := by
    intro hu
    rcases H with hs|hy
    · exact X.outside_scarce _ (X.supply_out hu) hs
    exact (X.pending_facts (X.page_pending_sub (X.claim_pending_sub hu))).2.2.2.1 ⟨_,hy⟩
  rw [reserveSites,X.retained_eq_claimPending h hi]
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hn⟩,?_⟩
  intro hg
  obtain ⟨_,hy⟩ := y_witness (X.entry_single i) (H.resolve_left (mem_filter.mp hg).2.1)
  exact (X.giver_weak h hi hg).2.2 _ _ hy

omit hi in
theorem free_offer (i : Fin (singleCount F)) :
    ∃ Y : C.MarkBuy, markBill (C := C) Y ≤ 36 ∧
      ∀ σ c T f, f ∈ X.entry i → (X.entry i ∈ C.scarceSites ∨ C.AtY (X.entry i) f) →
        T ∈ C.basicTriangles f → ¬K.secured true σ c T → ¬Disjoint T (Y true σ c) := by
  by_cases hf : ∃ f ∈ X.entry i, (X.entry i ∈ C.scarceSites ∨ C.AtY (X.entry i) f) ∧
    (C.basicTriangles f).Nonempty
  case neg =>
    refine ⟨fun _ _ _ => ∅,by norm_num [markBill],?_⟩
    intro σ c T f he H ht
    exact False.elim (hf ⟨f,he,H,T,ht⟩)
  obtain ⟨f,hf,H,hT⟩ := hf
  have hs := X.entry_single i
  obtain ⟨Y,hY,_,hy⟩ := BlockKit.OfferedPart.long_heads (K := K)
    (C.single_edge_blue h.feasible hs hf) (h.feasible.occupied_edges (IsFeasible.single_sub hs hf))
  refine ⟨Y,hY,?_⟩
  intro σ c T g hg J ht hu ha
  obtain rfl := free_unique h hs hf hg H J hT ⟨_,ht⟩
  obtain ⟨_,_,_,_,_,rfl⟩ := C.mem_basicTriangles.mp ht
  exact hy true σ c _ hu ha ⟨rfl,by simp⟩

theorem free_pooled :
    ∃ Y : C.MarkBuy, (markBill (C := C) Y : ℝ) ≤ 36 * (X.reserveSites \ X.givers).card ∧
      ∀ σ c T, C.FreeHead T → ¬K.secured true σ c T → ¬Disjoint T (Y true σ c) := by
  have hh := fun i : ↥(X.reserveSites \ X.givers) => X.free_offer h K i
  choose Y hY hZ using hh
  let Z := MarkBuy.pack (C := C) Y
  refine ⟨Z,?_,?_⟩
  · have hp : markBill (C := C) Z ≤ 36 * (X.reserveSites \ X.givers).card := by
      refine (MarkBuy.pack_bound (C := C) Y).trans
        ((sum_le_sum (fun i _ => hY i)).trans ?_)
      simp [mul_comm]
    exact_mod_cast hp
  rintro σ c T ⟨S,f,hs,hf,H,ht⟩ hu ha
  obtain ⟨i,rfl⟩ := (X.mem S).mp hs
  let a : ↥(X.reserveSites \ X.givers) := ⟨i,X.free_site h hi H⟩
  refine hZ a σ c T f hf H ht hu (ha.mono_right ?_)
  exact fun _ hy => mem_biUnion.mpr ⟨a,mem_univ _,hy⟩

end
end Tuza.ColorPlan.RegularIndex
