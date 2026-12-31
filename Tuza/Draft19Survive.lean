import Tuza.Draft19Remainder
/-! ## No surviving obligation uses a canceled base -/
namespace Tuza.ColorPlan.Draft19.Batch
open Finset Sym2 FullCut RegularIndex
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J] {B : Batch C J} {h : IsOptimal (triangles G) F}
    {E : Finset (Edges V)} {P : ∀ i : E, C.TicketSite i.val}
    {T S : Edges V} {p q r : Sym2 V}
namespace Setup
variable {R : B.Setup h P} {X : C.RegularIndex} {K : C.BlockKit}
    {hi : C.DistinctInputs} {Y : C.ScarceTable}
    {Q : C.scarceSites → Finset (Sym2 V)} {U : C.MarkBuy}

namespace Affected
variable (A : R.Affected Y Q)
variable (D : R.A.Reserve)
open Credits (bit)

theorem keep_edge (j : B.Index P) {e : Sym2 V} {b : Bool} {c : V → Bool}
    (hw : (R.A.row j).book ∈ A.other)
    (ht : e ∈ (R.A.row j).contact) (he : e ∈ (R.A.register h.feasible D).edges b c) :
    e ∈ A.take D b c := by
  obtain ⟨t,_,ht'⟩ := mem_biUnion.mp he
  have hh : e = (R.A.register h.feasible D).edge t := by
    unfold TicketPortfolio.edges at ht'
    split at ht'
    · exact mem_singleton.mp ht'
    simp at ht'
  have he' : e ∈ fixedEdges t.val := hh.symm ▸ (R.A.register h.feasible D).base t
  obtain ⟨ho,hc⟩ := mem_filter.mp (C.ordinary t.property)
  have hf := (mem_sdiff.mp ho).1
  have hmem := fixed_subset _ he'
  have hbook : t = (R.A.row j).book := by
    rw [Nomination.contact,book_sides,mem_insert,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact Subtype.ext (h.feasible.owner hf
        (mem_sdiff.mp (mem_filter.mp (C.ordinary (R.A.row j).book.property)).1).1
        hmem (fixed_subset _ (R.A.row j).fixed))
    · obtain ⟨T,hT,heT⟩ := (R.A.row j).single
      have hg := h.feasible.owner hf hT hmem (by simpa [Nomination.demand] using heT)
      rw [hg] at hc
      simp at hc
    exact ((R.A.row j).use.red.out (mem_union_left _ (mem_biUnion.mpr ⟨_,hf,hmem⟩))).elim
  exact mem_biUnion.mpr ⟨t,hbook.symm ▸ hw,ht'⟩

theorem survives {b : Bool} {σ : C.B → Fin 3} {c : V → Bool}
    (hs : R.A.safe D U b σ c T) :
    ¬Disjoint T (A.finish D U b σ c) := by
  cases b
  · exact fun hd => hs (hd.mono_right subset_union_left)
  let G := R.A.register h.feasible D
  change R.A.stable D _ _ _ at hs
  obtain ⟨e,he,hx,ha⟩ := hs
  by_cases hm : e ∈ G.remove c
  case neg =>
    exact not_disjoint_iff.mpr ⟨e,he,mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hx,hm⟩))⟩
  obtain ⟨j,hj,rfl,hs⟩ := R.A.removed h D hm
  have hu := R.A.member j
  rw [hj.1] at hu
  have hh := (R.A.portfolio h.feasible D _).switched h hs hu
  rcases ha j hj rfl with rfl|ht
  · have hb : G.edge (R.A.row j).book ∈ A.take D true c :=
      mem_biUnion.mpr ⟨_,A.switch_ok D hs,hh.1⟩
    unfold G at hb
    rw [R.A.edge j h.feasible D] at hb
    exact not_disjoint_iff.mpr ⟨_,(R.A.row j).mem_base,mem_union_right _ hb⟩
  rw [←R.A.demand j h.feasible] at ht
  obtain ⟨f,hf,hg⟩ := not_disjoint_iff.mp (hh.2.2.2 T ht)
  exact not_disjoint_iff.mpr ⟨_,hf,mem_union_left _
    (mem_union_right _ (mem_biUnion.mpr ⟨_,mem_univ _,hg⟩))⟩

theorem row {L : C.JointBill} (hl : R.assembly.Paid h.feasible D L)
    {b : Bool} {σ : C.B → Fin 3} {c : V → Bool}
    (k : B.Index P) (hk : (R.A.row k).book ∈ A.other)
    (hr : (R.A.row k).required b c) :
    ¬Disjoint (R.A.row k).contact (A.finish D U b σ c ∪ L.edges b σ c) := by
  have hh : ¬Disjoint (R.A.row k).contact
      ((R.A.register h.feasible D).edges b c ∪ L.edges b σ c) := by
    by_cases ha : R.A.alone h.feasible D k
    · exact hl.active k (mem_filter.mpr ⟨mem_univ _,ha.1⟩) b σ c hr.1
    exact fun hg => R.A.hits k h.feasible D hr ha (hg.mono_right subset_union_left)
  obtain ⟨e,he,hg⟩ := not_disjoint_iff.mp hh
  exact not_disjoint_iff.mpr ⟨e,he,(mem_union.mp hg).elim
    (fun hf => mem_union_left _ (mem_union_right _ (A.keep_edge D k hk he hf)))
    (fun hf => mem_union_right _ hf)⟩

end Affected

end Setup
end
end Tuza.ColorPlan.Draft19.Batch
