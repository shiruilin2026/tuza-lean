import Tuza.Direct20WireExclusions
import Tuza.Draft22Rows

/-! ## §§21–22. The actual residual and original-list choices -/
namespace Tuza.ColorPlan.RegularIndex.Draft14
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs) (K : C.BlockKit)
    {i : Fin (singleCount F)} {S T : Edges V}
    {e f g k r p d t b l : Sym2 V}


include h hi in
theorem duo_guarded (hm : i ∈ Draft21.sites X) :
    ∃ A : DraftRow K (X.entry i), A.Guarded := by
  obtain ⟨hr,⟨_,_,_,_,_,D⟩,hp⟩ := mem_filter.mp hm
  have hp' : ¬ ∃ T R, C.PatternP (X.entry i) T R ∧
      OpenTriad G F T ∧ OpenTriad G F R := fun hs =>
    (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨(mem_sdiff.mp hr).1,.inr (.inl hs)⟩)
  exact D.guarded_row h hi K hp hp'

include h in
theorem original_empty (A : C.TripleOne S e f g r t)
    (hf : C.fullTriangles f = C.basicTriangles f)
    (hg : C.fullTriangles g = C.basicTriangles g)
    (hb : C.baseTriangles e = ∅) : ∃ A : DraftRow K S, A.requests = ∅ := by
  obtain ⟨p,B⟩ := A.first.basic.primary
  obtain ⟨q,D⟩ := A.second.basic.primary
  obtain ⟨m,M⟩ := A.mid.basic.primary
  let P : Tuza.Requests.Purchase Unit V := fun coin s c =>
    longI Unit e m coin s c ∪ twoRed Unit f p g q r coin s c
  let u : Draw Unit := fun _ => 0
  refine ⟨⟨.standard,∅,by simp,by simp,TicketSite.nil C A.single,
    fun j => False.elim (notMem_empty _ j.property),fun coin _ => P coin u,?_,?_,?_⟩,rfl⟩
  · exact fun _ => ((longI_local Unit e m u).binary (twoRed_local Unit f p g q r u)).mono
      (by decide)
  · have hcost := two_cost B.triangle D.triangle (B.red_diff h D A.single A.left A.right A.fg) Unit
    have hprice : markBill (C := C) (fun coin _ => P coin u) = Tuza.Requests.bill P := by
      let R (coin : Bool) := 𝔼 c, ((P coin u c).card : ℚ)
      have hs (coin) (v : Draw Unit) : (𝔼 c, ((P coin v c).card : ℚ)) = R coin := rfl
      simp only [markBill,Tuza.Requests.bill,Tuza.Requests.price,hs,Fintype.expect_const]
      exact (branches R).symm
    have hh := bill_union (longI Unit e m) (twoRed Unit f p g q r)
    rw [longI_bill Unit M.triangle] at hh
    rw [hprice,TicketSite.nil_fee,card_empty,Nat.cast_zero,zero_mul,add_zero]
    change Tuza.Requests.bill P ≤ _ at hh
    linarith
  intro coin σ c T a k I _ hn hd
  suffices H : Hits (P coin u c) T by
    obtain ⟨w,hw,hw'⟩ := H
    exact (disjoint_left.mp hd hw' hw).elim
  have hm := I.2.2.1
  rw [A.edges_eq h,mem_insert,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl
  · exact (longI_hit K coin σ c I hn h.feasible A.mid M.triangle hb Unit u).left
  · obtain ⟨ha,hr⟩ := one_short K coin σ c I hn h.feasible A.single A.first B.triangle hf
    exact ⟨r,mem_union_right _ (mem_buy (.inl ha)),hr⟩
  obtain ⟨ha,hr⟩ := one_short K coin σ c I hn h.feasible A.single A.second D.triangle hg
  exact ⟨r,mem_union_right _ (mem_buy (.inr ha)),hr⟩


include h in
theorem original_guarded (A : C.TripleOne S e f g r t)
    (hf : C.fullTriangles f = C.basicTriangles f)
    (hg : C.fullTriangles g = C.basicTriangles g)
    (hb : C.baseTriangles e = ∅) : ∃ R : DraftRow K S, R.Guarded := by
  obtain ⟨R,hr⟩ := original_empty h K A hf hg hb
  exact ⟨R,fun T ht => False.elim (notMem_empty T (hr ▸ ht))⟩

end
end Tuza.ColorPlan.RegularIndex.Draft14
