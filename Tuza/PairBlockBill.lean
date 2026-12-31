import Tuza.PrimePairHeads
import Tuza.MultiplePrimeFinePaid

/-! # The second designation in an ordinary pair on heads -/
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






def PairBlockBill (i : Fin (singleCount F)) (U : Edges V) :=
  ∃ (Q : X.Orders) (B : JointDraw V → SplitPurchase V),
    X.totalOrders P Q + (↑(𝔼 w, Tuza.Requests.bill (B w)) : ℝ) ≤ 9 ∧
    X.fulfills i U Q false ∧
    ∀ w σ c s e k, C.Incidence (X.entry i) U e k → ¬C.Dispensable (X.entry i) U →
      ¬K.secured true σ c U → Disjoint U (B w true s c) →
      C.FreeHead U ∨ (X.fulfills i U Q true ∧
        (¬X.ToRegular i U → X.AdjacentSite i U X.outsideSites ∧
          if X.Near D i U then true = false ∨ ¬ X.Delegates D (L w) i U
          else X.grants i U true s))

include h in
theorem pair_free_facing (I : C.Incidence (X.entry i) U e k)
    (J : OpenTriad G F U) (hs : ¬X.promised i U) (ht : ¬X.ToRegular i U)
    (hd : X.FacingDisp i U) : C.FreeHead U := by
  obtain ⟨j,H⟩ := X.basic_opposite h I J hd
  rcases X.assist_opposite (E := ∅) rfl H with (⟨a,ha,_⟩|⟨_,hh⟩)|⟨_,i',f',k,I',hk⟩
  · exact (notMem_empty a ha).elim
  · exact (hs ⟨ht,hh⟩).elim
  exact ⟨i'.val,f',(mem_filter.mp i'.property).2.1.1,I'.2.2.1,
    .inl i'.property,I'.basic hk⟩

include h in
theorem pair_basic (I : C.Incidence (X.entry i) U e k)
    (hp : SinglePartner F (X.entry i) U) (J : OpenTriad G F U) :
    U ∈ C.basicTriangles e := by
  obtain ⟨j,_,f,r,W,rfl,_⟩ := X.opposite_site h I hp
  refine C.mem_basicTriangles.mpr ⟨W.triad,f,C.single_nonbase h.feasible W.second W.right,_,?_,rfl⟩
  obtain ⟨a,ha,hn⟩ := J
  rw [mem_insert,mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl|rfl
  · exact False.elim (hn (mem_union_left _ (IsFeasible.single_sub W.first W.left)))
  · exact False.elim (hn (mem_union_left _ (IsFeasible.single_sub W.second W.right)))
  exact hn

variable (Z : C.KLabels X.shortMembers) (N : ShortGrouping X.shortMembers Z.red Z.spoke)

include h hi
theorem pair_block_bill (hp : SinglePartner F (X.entry i) U) (J : OpenTriad G F U)
    (hs : ¬X.promised i U) : X.PairBlockBill K P X.paidSitesAll (X.reserveSelected Z N) i U := by
  by_cases ht : X.ToRegular i U
  · obtain ⟨Q,hQ,hF⟩ := X.designation_order h hi P i U true
    refine ⟨Q,fun _ _ _ _ => ∅,?_,hF false (.inl rfl),?_⟩
    · simpa [designationFee,ht,Tuza.Requests.bill,Tuza.Requests.price] using hQ
    exact fun _ _ _ _ _ _ _ _ _ _ => .inr ⟨hF true (.inl rfl),fun hn => (hn ht).elim⟩
  have hF (Q : X.Orders) : X.fulfills i U Q false :=
    fun z e f r H => (ht ⟨z,e,f,r,H⟩).elim
  by_cases hh : ∃ e k, C.Incidence (X.entry i) U e k
  case neg =>
    refine ⟨X.noRequests,fun _ _ _ _ => ∅,?_,hF _,fun _ _ _ _ e k I => (hh ⟨e,k,I⟩).elim⟩
    simp [X.no_orders P,Tuza.Requests.bill,Tuza.Requests.price]
  obtain ⟨e,k,I⟩ := hh
  by_cases hf : X.FacingDisp i U ∨ X.DuoBlocks i U
  · have hu : C.FreeHead U := hf.elim (X.pair_free_facing h I J hs ht) (X.free_of_block h)
    refine ⟨X.noRequests,fun _ _ _ _ => ∅,?_,hF _,fun _ _ _ _ _ _ _ _ _ _ => .inl hu⟩
    simp [X.no_orders P,Tuza.Requests.bill,Tuza.Requests.price]
  obtain ⟨hd,hb⟩ := not_or.mp hf
  have ho : X.OpenHalf X.paidSitesAll (X.reserveSelected Z N) i U := by
    refine (X.duo_unblocked h Z hb).trans (expect_le_expect ?_)
    exact fun w _ => Credits.bit_le fun hh hD => hh (X.reserve_selected Z N hD)
  obtain ⟨Q,B,hq,hB⟩ := X.head_bill h hi K P _ _ (X.pair_basic h I hp J) I.2.2.1 hp
    (fun _ _ _ _ hD => (hd hD).elim) ho
  refine ⟨Q,B,hq,hF _,?_⟩
  exact fun w σ c s e k I hd hn ha => .inr (hB w _ σ c s U e k I hd hn ha ⟨rfl,rfl⟩)

end
end Tuza.ColorPlan.RegularIndex
