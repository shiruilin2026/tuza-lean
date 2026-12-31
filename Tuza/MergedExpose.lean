import Tuza.MergedClash

/-! # Freeing the exterior edges, one possible mark and two requests -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H D : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {P : Finset (Finset (Sym2 V))} {S T W X Y : Finset (Sym2 V)}
    {e f g d k l m n r s t a b : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

theorem Separate.exterior (hr : r ∉ extended G F) : C.Separate r d :=
  Separate.of_out hr

theorem Separate.spoke (hf : IsFeasible (triangles G) F) (hd : C.OrdinarySpoke d) :
    C.Separate r d := fun _ hi _ => hd.no_zone hf hi

include h in
theorem expose_merged (hr : C.Red r) (hd : d ∉ core (F \ C.B))
    (he : e ∉ core (F \ C.B)) (hrd : C.Separate r d) (hre : C.Separate r e)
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
    · have sub' : (R ∪ X) ∩ C.zone i ⊆ {r} := by
        intro q hq
        obtain ⟨hq,hqi⟩ := mem_inter.mp hq
        rcases mem_union.mp hq with hq|hq
        · exact sub (mem_inter.mpr ⟨hq,hqi⟩)
        simp only [X,mem_insert,mem_singleton] at hq
        rcases hq with rfl|rfl
        · exact (hrd i hi hh hqi).elim
        · exact (hre i hi hh hqi).elim
      have h1 := (card_le_card sub').trans (card_singleton _).le
      exact ⟨h1.trans (by decide),fun _ hx _ hy hn => (hn (card_le_one.mp h1 _ hx _ hy)).elim⟩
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

end Tuza.ColorPlan

