import Tuza.Draft19Amounts

/-! ## D′ long crossings and tail payments before the §18 substitutions -/
namespace Tuza.ColorPlan.Draft19
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Edges V} {e f g k r : Sym2 V}

namespace Client
variable (A : Client C S) (h : IsOptimal (triangles G) F)

include h in
/-- A marked J needs a separate purchase only on tails. On heads this
count is zero and the original block rule protects J. -/
theorem marks (ho : A.outer = false) :
    ∃ Z : C.MarkBuy, (∀ σ c, Z true σ c = ∅) ∧ markBill (C := C) Z ≤ 11 ∧
      ∀ (K : C.BlockKit) b σ c T e k, C.Incidence S T e k →
        ¬K.secured b σ c T → Disjoint T (Z b σ c) → e = A.long ∨ T = A.request := by
  obtain ⟨hs,hm,hc⟩ := A.plain ho
  by_cases he : C.baseTriangles A.short = ∅
  · refine ⟨fun _ _ _ => ∅,fun _ _ => rfl,by norm_num [markBill],?_⟩
    intro K b σ c T e k I _ _
    rcases hc T e k I with h|h|⟨_,_,_,L,rfl⟩
    · exact .inl h
    · exact .inr h
    exact (notMem_empty _ (he ▸ L.member)).elim
  obtain ⟨T,ht⟩ := nonempty_iff_ne_empty.mpr he
  obtain ⟨hh,p,d,r,H,hr,rfl⟩ := C.mem_baseTriangles.mp ht
  by_cases hmark : r ∈ C.marks
  · let Y := Tuza.Requests.marked () A.short p
    let Z : C.MarkBuy := fun b _ => Y b (fun _ => 0)
    refine ⟨Z,fun σ c => by simp [Z,Y,marked,buy,take,Policy.granted,Policy.tails],?_,?_⟩
    · have eq : markBill (C := C) Z = Tuza.Requests.bill Y := by
        apply LatePair.fixed_cost
        intro b s c
        cases b <;> simp [Y,marked,buy,take,Policy.granted,Policy.tails]
      rw [eq]
      exact (marked_bill hh ()).le
    intro K b σ c T e k I hn hd
    rcases hc T e k I with h|h|⟨_,_,_,L,rfl⟩
    · exact .inl h
    · exact .inr h
    have heq := card_le_one.mp hs _ L.member _ ht
    rw [heq] at hn hd
    have ha := BlockKit.unpaid_act hn (C.single_edge_blue h.feasible A.single A.second) (H.blue h.feasible)
    obtain ⟨e,he,hT⟩ := marked_hits h.feasible K σ hh hmark () b (fun _ => 0) c ha
    exact (mem_union.mp he).elim (fun he => (hn ⟨_,hT,.inr he⟩).elim)
      (fun he => (disjoint_left.mp hd hT he).elim)
  by_cases hn : A.short = A.long
  · refine ⟨fun _ _ _ => ∅,fun _ _ => rfl,by norm_num [markBill],?_⟩
    intro K b σ c T e k I _ _
    rcases hc T e k I with h|h|⟨_,_,_,L,_⟩
    · exact .inl h
    · exact .inr h
    exact (L.other hn).elim
  exact (hmark (hm p d r ⟨A.second,hn,hh,H,hr⟩)).elim

end Client
namespace Batch
variable {J : Type*} [Fintype J] (B : Batch C J) (h : IsOptimal (triangles G) F)
    {i j k : J}
variable {E : Finset (Edges V)} (P : ∀ i : E, C.TicketSite i.val)
    (hn : ∀ i j, ((P i).request j).role ≠ .prime)
    (ho : ∀ j, B.single j ∉ E)

include h in
theorem local_buy (i : J) :
    ∃ Y : C.MarkBuy,
      (∀ σ, Cut.Reads 8 (fun c => (Y true σ c).card)) ∧
      (∀ σ c, Y true σ c ⊆ B.single i) ∧
      markBill (C := C) Y ≤ 58 + (if i ∈ B.bare then 11 else 0) ∧
      ∀ (K : C.BlockKit) b σ c T p q, C.Incidence (B.single i) T p q →
        ¬K.secured b σ c T → Disjoint T (Y b σ c) →
        T = B.request i ∨ (i ∈ B.exposed ∧ T = B.contact i) := by
  let L : C.MarkBuy := fun _ _ => longCross (B.long i)
  have he := h.feasible.occupied_edges (IsFeasible.single_sub (B.row i).single (B.row i).first)
  have hL : markBill (C := C) L = 58 := longCross_bill C he
  have hl : ∀ σ, Cut.Reads 8 (fun c => (L true σ c).card) := by
    intro σ
    refine ((Cut.Reads.same (B.long i)).by_one _ ?_).mono (by decide)
    intro c t hh
    cases ht : Cut.same t (B.long i) <;> simp [L,longCross,crossing,hh,ht]
  have own : ∀ σ c, L true σ c ⊆ B.single i := by
    intro σ c
    unfold L longCross
    split
    · exact singleton_subset_iff.mpr (B.row i).first
    exact empty_subset _
  have hy (K : C.BlockKit) b σ c T p q (I : C.Incidence (B.single i) T p q)
      (hn : ¬K.secured b σ c T) (hd : Disjoint T (L b σ c)) : p ≠ (B.row i).long := by
    rintro rfl
    have hc : crossing (B.long i) c := (I.unpaid hn).1
    exact disjoint_left.mp hd I.demand_mem (by simp [L,longCross,hc]; rfl)
  by_cases ho : i ∈ B.exposed
  · obtain ⟨_,H⟩ := (B.row i).exterior (mem_filter.mp ho).2
    refine ⟨L,hl,own,by rw [hL]; split <;> norm_num,?_⟩
    intro K b σ c T p q I hn hd
    exact ((H.complete I).resolve_left (hy K b σ c T p q I hn hd)).imp_right (fun ht => ⟨ho,ht⟩)
  have hb : i ∈ B.bare := mem_sdiff.mpr ⟨mem_univ _,ho⟩
  obtain ⟨Z,hZ,hz,hc⟩ := (B.row i).marks h (Bool.eq_false_iff.mpr
    fun he => ho (mem_filter.mpr ⟨mem_univ _,he⟩))
  refine ⟨fun b σ c => L b σ c ∪ Z b σ c,?_,?_,?_,?_⟩
  · intro σ
    simp only [hZ,union_empty]
    exact hl σ
  · simpa only [hZ,union_empty] using own
  · rw [ite_eq_left hb,←hL]
    exact (MarkBuy.union_bound (C := C) L Z).trans (add_le_add le_rfl hz)
  intro K b σ c T p q I hn hd
  obtain ⟨hd₁,hd₂⟩ := disjoint_union_right.mp hd
  exact .inl ((hc K b σ c T p q I hn hd₂).resolve_left (hy K b σ c T p q I hn hd₁))

end Batch
end
end Tuza.ColorPlan.Draft19
