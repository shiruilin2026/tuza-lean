import Tuza.MultiplePrimeFineShort

/-! # The refined alternatives for a prime rule -/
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





include h in
theorem prime_facing_free (A : C.PrimeRule (X.entry i) T W e f r)
    (hs : ¬X.promised i T) (ht : ¬X.ToRegular i T) (hd : X.FacingDisp i T) :
    C.FreeHead T := by
  have hC : C.Contact T := by
    obtain ⟨j,_,_,_,_,p,k,H,l,rfl⟩ := hd
    exact (H.2 l).2.1
  obtain ⟨ha,g,hg,t,ht',rfl⟩ := C.mem_basicTriangles.mp A.primary
  have I : C.Incidence (X.entry i) {f,g,t} f t :=
    ⟨ha,hC,A.short,C.single_edge_blue h.feasible A.single A.short,
      g,C.nonbase_blue hg,t,.inl ht',.inl ⟨ht',rfl⟩,rfl⟩
  obtain ⟨j,J⟩ := X.basic_opposite h I (open_basic A.primary) hd
  rcases X.assist_opposite (E := ∅) rfl J with (⟨a,ha',_⟩|⟨_,hh⟩)|⟨_,i',f',k,I',hk⟩
  · exact (notMem_empty a ha').elim
  · exact (hs ⟨ht,hh⟩).elim
  exact ⟨i'.val,f',(mem_filter.mp i'.property).2.1.1,I'.2.2.1,
    .inl i'.property,I'.basic hk⟩

include h in
theorem prime_block_near (hb : X.DuoBlocks i T) : X.Near X.paidSitesAll i T := by
  obtain ⟨S,hS,f,e,r,J,rfl,_⟩ := hb
  obtain ⟨j,rfl⟩ := (X.mem S).mp J.left
  refine ⟨j,?_,mem_union_left _ hS,not_disjoint_iff.mpr ⟨f,by simp,J.first⟩⟩
  rintro rfl
  exact disjoint_left.mp (J.separate h.feasible) J.first J.first

include h hi

theorem prime_unblocked_fine (A : C.PrimeRule (X.entry i) T W e f r)
    (hd : ¬X.FacingDisp i T) (hb : ¬X.DuoBlocks i T) :
    X.HeadPrices i (361/4) (361/4) 76 := by
  intro K P Z N
  have hplan := A.light_plan h K (p := 19/4) (by
    linarith only [duo_rate_cap (C.fullTriangles e).card])
  have hp := X.head_half _ _ (X.duo_unblocked h Z hb)
  have hbill := X.head_estimate h hi K P X.paidSitesAll (X.selectedRule Z) A.primary A.short
    A.partner (fun _ _ _ _ hF => (hd hF).elim) (p := 9) (by exact_mod_cast hp)
  have hmark := X.duo_finish_at K P _ _ hplan hbill (z := 361/4) (by norm_num)
  have H := X.reserve_net_sub K P _ _ Z N (X.reserve_selected Z N)
    (X.direct_net K P _ _ (fun _ _ _ _ _ _ => False) hmark (fun _ _ _ _ _ => id))
  exact ⟨H,X.paid_net K P _ _ true H,X.prime_covered h hi K P _ _ A⟩

theorem prime_fine (A : C.PrimeRule (X.entry i) T W e f r) :
    X.PrimePrices i 99 81 81 76 ∨
    X.PrimePrices i (187/2) (187/2) (151/2) 76 ∨
    X.PrimePrices i (361/4) (361/4) (361/4) 76 := by
  have H := X.fine_three h hi A
  by_cases hs : X.promised i T
  · left
    apply X.prime_of_heads
    norm_num [shortTarget,hs] at H
    exact H
  right
  by_cases ht : X.ToRegular i T
  · right
    apply X.prime_of_heads
    intro K P Z N
    exact ⟨X.paid_free K P _ _ (X.prime_regular_fine h hi K P _ _ false A hs ht)
      _ (fun _ _ _ _ _ => id), X.prime_regular_fine h hi K P _ _ true A hs ht,
      X.prime_covered h hi K P _ _ A⟩
  by_cases hf : X.FacingDisp i T ∨ X.DuoBlocks i T
  · left
    obtain ⟨hfree,hneed⟩ : C.FreeHead T ∧
        (X.Near X.paidSitesAll i T ∨ X.FacingDisp i T) := by
      rcases hf with hd|hb
      · exact ⟨X.prime_facing_free h A hs ht hd,.inr hd⟩
      exact ⟨X.free_of_block h hb,.inl (X.prime_block_near h hb)⟩
    have htail : X.outerType X.paidSitesAll i T = .tails := by
      rw [outerType,ite_eq_right ht,ite_eq_left hneed]
    norm_num [shortTarget,hs] at H
    intro K P Z N
    obtain ⟨ha,hb,hc⟩ := H K P Z N
    exact ⟨ha,hb,X.prime_free_fine h hi K P _ _ A hs ht hfree htail,hc⟩
  exact .inr (X.prime_of_heads (X.prime_unblocked_fine h hi A
    (fun hd => hf (.inl hd)) (fun hb => hf (.inr hb))))

end
end Tuza.ColorPlan.RegularIndex
