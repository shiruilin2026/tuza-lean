import Tuza.Scaffold

/-! # From the contact rules to two actual covers -/
namespace Tuza
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F B O J : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {e f r : Sym2 V} {T E P : Edges V} {c : V → Bool}

namespace NormalBlocks
variable (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
   (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
   (K : C.BlockKit) {σ : C.B → Fin 3}
include N hb

omit hb in
theorem kit_zone (i : C.B) : (K.block i).edges = blockSet G i.val := by
  have hi := i.property
  have hf := (mem_filter.mp (C.sub hi)).1
  rw [K.edges,ColorPlan.zone,ite_eq_left hi,
    (N.optimal.feasible.valid _ hf).blockSet_eq (mem_filter.mp (C.sub hi)).2
      (C.closes _ hi).1]

theorem kit_inputs (i : C.B) :
    (K.block i).inputs = blockInputs G O i.val := by
  rw [K.inputs,show (B ∪ O) \ C.B = O by rw [hb,N.ordinary_eq]]

include hm
theorem protected_tails (H : K.protectsAll false σ c P) (E : Edges V) :
    IsCover (triangles G) (K.initial E false σ c ∪ P) := by
  intro T ht
  rcases N.full_pattern C hb hm ht with h|⟨i,hi,hT⟩|hs|hc
  · obtain ⟨e,he,hm⟩ := not_disjoint_iff.mp h
    exact ⟨_,he,mem_union_left _ (mem_union_left _ (mem_union_left _ hm))⟩
  · let j : C.B := ⟨i,hb.symm ▸ hi⟩
    have hf := (K.block j).face_of_subset (K.complete N.optimal.feasible j).four ht
      (by rw [N.kit_zone K]; exact hT)
    obtain ⟨e,he,hq⟩ := (K.block j).covers hf ht false (σ j) c
    exact ⟨_,he,mem_union_left _ (mem_union_right _
      (mem_biUnion.mpr ⟨j,mem_univ _,hq⟩))⟩
  · obtain ⟨e,he,hc⟩ := Cut.noncrossing ht c
    have hg := triangle_subset_edges G ht he
    refine ⟨_,he,mem_union_left _ ?_⟩
    rcases mem_union.mp (hs he) with h|h
    · exact K.bought_blue hg h hc
    obtain ⟨i,hi,hq⟩ := mem_biUnion.mp h
    let j : C.B := ⟨i,hb.symm ▸ hi⟩
    have hin : e ∈ (K.block j).inputs := by rw [N.kit_inputs hb K]; exact hq
    have hed : e ∈ (K.block j).edges := by rw [N.kit_zone K]; exact (mem_inter.mp hq).2
    exact K.bought_block hg (mem_biUnion.mpr ⟨j,mem_univ _,
      (K.block j).buy_mem (σ j) (.inr ⟨_,hin⟩) hg hed hc⟩)
  exact K.protected_contact H ht hc

omit hm hb in
theorem protected_heads (H : K.protectsAll true σ c P)
    (M : C.SpecialBooks J) :
    IsCover (triangles G) (K.initial (bases J) true σ c ∪ P) := by
  intro T ht
  have purchase {e} (he : e ∈ T) (h : e ∈ C.compulsory \ bases J ∨
      e ∈ extended G (B ∪ O) ∧ Cut.same c e = true) :
      e ∈ K.initial (bases J) true σ c ∪ P := by
    refine mem_union_left _ ?_
    simp only [ColorPlan.BlockKit.initial,↓reduceIte]
    exact (Cut.mem_purchase (triangle_subset_edges G ht he) c).mpr
      (h.imp_right fun hh => .inl hh)
  by_cases hh : T ⊆ extended G (B ∪ O)
  · obtain ⟨e,he,hc⟩ := Cut.noncrossing ht c
    exact ⟨_,he,purchase he (.inr ⟨hh he,hc⟩)⟩
  by_cases hd : Disjoint T C.compulsory
  · have hn : C.Nonface T := fun i hi hs => hh (hs.trans (C.block_subset_extended hi))
    obtain ⟨e,he,he'⟩ := not_subset.mp hh
    exact K.protected_contact H ht ((C.external_triangle N.optimal ht hn hd).2 e he (.inl he'))
  have hh' : ¬Disjoint T (C.compulsory \ bases J) := by
    by_cases hJ : Disjoint T (bases J)
    · obtain ⟨e,he,hm⟩ := not_disjoint_iff.mp hd
      exact not_disjoint_iff.mpr ⟨e,he,mem_sdiff.mpr ⟨hm,disjoint_left.mp hJ he⟩⟩
    exact (M.full_extra N.optimal ht hJ hh).2
  obtain ⟨e,he,hp⟩ := not_disjoint_iff.mp hh'
  exact ⟨_,he,purchase he (.inl hp)⟩

end NormalBlocks
end
end Tuza
