import Tuza.JoinedTargets

/-! # Two base requests with a mark adjacent to the fixed input (§9.2) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H D : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {P : Finset (Finset (Sym2 V))} {S T W X Y : Finset (Sym2 V)}
    {e f g d k l m n r s t a b : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

include h in
theorem expose_options (hr : C.Red r) (hd : d ∉ core (F \ C.B))
    (he : e ∉ core (F \ C.B)) (hrd : C.Separate r d) (hre : C.InputOK e r)
    (hn : ¬ C.Clashes d e) :
    ∃ H, IsOptimal (triangles G) H ∧ F \ C.B ⊆ H ∧ occupied H ⊆ extended G F ∧
      r ∉ occupied H ∧ Avoidable H {d,e} := by
  let R := insert r (univ \ extended G F)
  let X := ({d,e} : Finset (Sym2 V))
  have hl (i) (hi : i ∈ C.B) :
      (R ∩ C.zone i).card ≤ 1 ∧ ((R ∪ X) ∩ C.zone i).card ≤ 2 ∧
        ∀ q ∈ (R ∪ X) ∩ C.zone i, ∀ q' ∈ (R ∪ X) ∩ C.zone i, q ≠ q' → ¬Apart q q' := by
    have sub : R ∩ C.zone i ⊆ {r} := by
      intro q hq
      obtain ⟨hq,hqi⟩ := mem_inter.mp hq
      rw [zone,ite_eq_left hi] at hqi
      exact mem_singleton.mpr ((mem_insert.mp hq).resolve_right fun hh =>
        (mem_sdiff.mp hh).2 (C.block_subset_extended hi hqi))
    refine ⟨(card_le_card sub).trans (card_singleton _).le,?_⟩
    by_cases hh : r ∈ C.zone i
    · have sub' : (R ∪ X) ∩ C.zone i ⊆ {r,e} := by
        intro q hq
        obtain ⟨hq,hqi⟩ := mem_inter.mp hq
        rcases mem_union.mp hq with hq|hq
        · exact mem_insert.mpr (.inl (mem_singleton.mp (sub (mem_inter.mpr ⟨hq,hqi⟩))))
        simp only [X,mem_insert,mem_singleton] at hq
        rcases hq with rfl|rfl
        · exact (hrd i hi hh hqi).elim
        · simp
      refine ⟨(card_le_card sub').trans card_le_two,?_⟩
      intro q hq q' hq' hne ha
      have hx := sub' hq
      have hy := sub' hq'
      simp only [mem_insert,mem_singleton] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
      · exact hne rfl
      · exact hre i hi (mem_inter.mp hq').2 hh ha.symm
      · exact hre i hi (mem_inter.mp hq).2 hh ha
      · exact hne rfl
    have sub' : (R ∪ X) ∩ C.zone i ⊆ X := by
      intro q hq
      obtain ⟨hq,hqi⟩ := mem_inter.mp hq
      exact (mem_union.mp hq).resolve_left fun hm =>
        hh (mem_singleton.mp (sub (mem_inter.mpr ⟨hm,hqi⟩)) ▸ hqi)
    refine ⟨(card_le_card sub').trans card_le_two,?_⟩
    intro q hq q' hq' hne ha
    have hqi := (mem_inter.mp hq).2
    have hqj := (mem_inter.mp hq').2
    have hx := sub' hq
    have hy := sub' hq'
    simp only [X,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact hne rfl
    · exact hn (.inr ⟨i,hi,hqi,hqj,ha⟩)
    · exact hn (.inr ⟨i,hi,hqj,hqi,ha.symm⟩)
    · exact hne rfl
  obtain ⟨H,ho,hsub,hout,hcore,htrack⟩ := C.incident_requests h hl (by
    intro q hq
    rcases mem_insert.mp hq with rfl|hh
    · exact C.red_out h.feasible hr
    · exact fun hm => (mem_sdiff.mp hh).2 (mem_union_left _ (in_old_support hm))) (by
      simp [X,hd,he])
  refine ⟨H,ho,hsub,?_,hout _ (mem_insert_self _ _),?_⟩
  · intro q hq
    by_contra hh
    exact hout q (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _,hh⟩)) hq
  by_contra ha
  obtain ⟨j,hj,hdj,hej,hall,hdiff⟩ := ho.feasible.blocked_at
    (hcore d (by simp [X])) (hcore e (by simp [X])) ha
  obtain ⟨hj,hc⟩ := mem_filter.mp hj
  by_cases hm : j ∈ F \ C.B
  · exact hn (.inl ⟨j,mem_filter.mpr ⟨hm,hc⟩,hdj,hej,hall⟩)
  have heq := card_le_one.mp (htrack j hj hm) d (mem_inter.mpr ⟨by simp [X],hdj⟩)
    e (mem_inter.mpr ⟨by simp [X],hej⟩)
  obtain ⟨t,ht,htd⟩ := mem_biUnion.mp hdj
  exact hdiff t ht htd (heq ▸ (show d ∈ t from htd))


namespace MergedRequests
variable (A : C.MergedRequests D P f g r)
include A
include h hinj in
theorem two_options (hf : C.Calls f d) (hg : C.Calls g e)
    (hs : C.Separate r d) (ht : C.InputOK e r) (hne : f ≠ g) : C.Clashes d e := by
  by_contra hn
  have hd := C.calls_free h.feasible hf
  have he := C.calls_free h.feasible hg
  obtain ⟨H,ho,hsub,hback,hfree,hav⟩ := expose_options h A.red hd he hs ht hn
  obtain ⟨i,hi,hfi,hdi⟩ := hf.source hsub
  obtain ⟨j,hj,hgj,hej⟩ := hg.source hsub
  have hdel := A.deleted hsub
  have hij : i ≠ j := by
    intro heq
    subst j
    obtain ⟨hi,hc⟩ := mem_filter.mp hi
    have := (ho.feasible.valid _ hi).fixed_card (triangles_triple G)
    rw [ite_eq_left hc] at this
    exact hne (card_le_one.mp (by omega : (fixedEdges i).card ≤ 1) _ hfi _ hgj)
  have hde : d ≠ e := by
    rintro rfl
    exact hne (hf.same_input hg h.feasible hinj)
  refine ho.blocking_pair hi hj hij hdi hej hde hdel.1 (hdel.not_book hi) (hdel.not_book hj)
    A.packing A.gain (A.misses h hf (ne_of_mem_of_not_mem hg.base_core hd).symm)
    (A.swap.misses h hg (ne_of_mem_of_not_mem hf.base_core he).symm) ?_ hav
  intro x hx hm
  rcases A.outside hback hfree x hx hm with hh|hh|hh
  · exact .inl hh
  · exact .inr (.inl (hh.symm ▸ hfi))
  · exact .inr (.inr (hh.symm ▸ hgj))

end MergedRequests
end Tuza.ColorPlan

