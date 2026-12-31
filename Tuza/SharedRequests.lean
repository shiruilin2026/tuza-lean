import Tuza.Requests

/-! # Three red edges in two classes (§3.2)

The two red edges in one class share an endpoint. Omitting the first
therefore keeps the second off the base. The other class can omit its
edge independently.
-/

namespace Tuza.ColorPlan
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {a b w k l : Sym2 V} (C : ColorPlan G F)

theorem shared_requests (h : IsOptimal (triangles G) F)
    (ha : C.Red a) (hb : C.Red b) (hw : C.Red w)
    (hta : C.Tag a k) (htb : C.Tag b l) (htw : C.Tag w l) (hne : k ≠ l)
    (hcommon : ∃ u, u ∈ b ∧ u ∈ w) :
    ∃ H, IsOptimal (triangles G) H ∧ F \ C.B ⊆ H ∧
      a ∉ occupied H ∧ b ∉ occupied H ∧ w ∉ core H := by
  obtain ⟨u,hub,huw⟩ := hcommon
  let R : Finset (Sym2 V) := {a,b}
  let X : Finset (Sym2 V) := {w}
  have hl (i) (hi : i ∈ C.B) :
      (R ∩ C.zone i).card ≤ 1 ∧ ((R ∪ X) ∩ C.zone i).card ≤ 2 ∧
      ∀ q ∈ (R ∪ X) ∩ C.zone i, ∀ q' ∈ (R ∪ X) ∩ C.zone i, q ≠ q' → ¬Apart q q' := by
    rw [zone,ite_eq_left hi]
    let Z := insert (C.extra i) (support i)
    by_cases hai : a ∈ Z
    · have hbi := (C.tag_separation h.feasible hta htb hne).2 i hi hai
      have hwi := (C.tag_separation h.feasible hta htw hne).2 i hi hai
      have hs : (R ∪ X) ∩ Z ⊆ {a} := by
        intro e he
        obtain ⟨he,hz⟩ := mem_inter.mp he
        simp only [R,X,mem_union,mem_insert,mem_singleton] at he
        rcases he with (rfl|rfl)|rfl
        · exact mem_singleton_self _
        · exact False.elim (hbi hz)
        · exact False.elim (hwi hz)
      have hc : ((R ∪ X) ∩ Z).card ≤ 1 := (card_le_card hs).trans (card_singleton _).le
      exact ⟨(card_le_card (inter_subset_inter subset_union_left (Subset.refl Z))).trans hc,
        hc.trans (by decide),fun q hq q' hq' hn =>
          False.elim (hn (card_le_one.mp hc q hq q' hq'))⟩
    · have hs : R ∩ Z ⊆ {b} := by
        intro e he
        obtain ⟨he,hz⟩ := mem_inter.mp he
        exact (mem_insert.mp he).resolve_left (fun he => hai (he ▸ hz))
      have ht : (R ∪ X) ∩ Z ⊆ {b,w} := by
        intro e he
        obtain ⟨he,hz⟩ := mem_inter.mp he
        rcases mem_union.mp he with he|he
        · exact mem_insert.mpr (.inl (mem_singleton.mp (hs (mem_inter.mpr ⟨he,hz⟩))))
        · exact mem_insert_of_mem he
      have hu (q) (hq : q ∈ (R ∪ X) ∩ Z) : u ∈ q := by
        have hm := ht hq
        simp only [mem_insert,mem_singleton] at hm
        rcases hm with rfl|rfl
        · exact hub
        · exact huw
      exact ⟨(card_le_card hs).trans (card_singleton _).le,
        (card_le_card ht).trans card_le_two,fun q hq q' hq' _ hap =>
          hap u (hu q hq) (hu q' hq')⟩
  have hr (e) (he : e ∈ R) : e ∉ occupied (F \ C.B) := by
    apply C.red_out h.feasible
    simp only [R,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl
    · exact ha
    · exact hb
  have hx (e) (he : e ∈ X) : e ∉ core (F \ C.B) := by
    obtain rfl := mem_singleton.mp he
    exact fun hm => C.red_out h.feasible hw (core_subset _ hm)
  obtain ⟨H,ho,hs,hr',hx',_⟩ := C.incident_requests h hl hr hx
  exact ⟨H,ho,hs,hr' a (by simp [R]),hr' b (by simp [R]),hx' w (mem_singleton_self _)⟩

end Tuza.ColorPlan
