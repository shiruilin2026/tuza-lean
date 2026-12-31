import Tuza.GuardStage
import Tuza.BoundaryTips

/-! # Rotating a book onto a closing in a deleted single (§7)

The rotation costs three points for the deleted single and preserves
all other groups. It frees the old base and both demands. A packing of
three witnesses then suffices even when all three have partners, since
a tie reduces the number of groups.
-/
namespace Tuza
open Finset Sym2

section Gain
variable {E : Type*} [DecidableEq E] {M P Q : Finset (Finset E)}
    {H A : GroupFamily E}

/-- Free singles score three and the remaining witnesses score at
least one. In a tie only the free singles can add groups. -/
theorem IsOptimal.gain_after_change (h : IsOptimal M H) (h3 : TripleSystem M)
    (ha : IsFeasible M A) (hp : IsPacking M P) (hq : IsPacking M Q)
    (hpq : Disjoint (P.biUnion id) (Q.biUnion id))
    (hfree : Disjoint (P.biUnion id) (occupied A))
    (hw : ∀ t ∈ Q, Disjoint t (occupied A) ∨ HasPartner A t)
    (hpay : score H ≤ score A + 3 * P.card + Q.card)
    (htie : A.card + P.card < H.card ∨ score H < score A + 3 * P.card + Q.card) : False := by
  obtain ⟨L,hL,hsub,hgain,hsize⟩ := partner_gain_or_free h3 ha hq hw
  have hd : Disjoint (occupied (allSingles P)) (occupied L) := by
    rw [occupied_allSingles]
    exact (disjoint_union_right.mpr ⟨hfree,hpq⟩).mono_right hsub
  have hnew := hp.feasible.union hL hd
  have hsc := score_union (hp.feasible.disjoint_of_occupied h3 hd)
  rw [score_allSingles] at hsc
  have hm := h.maximal hnew
  have hmin := h.fewest hnew (by omega)
  have hle := hsize (by omega)
  rw [card_union_of_disjoint (hp.feasible.disjoint_of_occupied h3 hd),allSingles,
    card_image_of_injective _ singleton_injective] at hmin
  omega

theorem IsOptimal.gain_witnesses (h : IsOptimal M H) (h3 : TripleSystem M)
    (ha : IsFeasible M A) (hq : IsPacking M Q)
    (hw : ∀ t ∈ Q, Disjoint t (occupied A) ∨ HasPartner A t)
    (hpay : score H ≤ score A + Q.card) (htie : A.card < H.card) : False :=
  h.gain_after_change h3 ha (empty_packing _) hq (by simp) (by simp) hw
    (by simpa using hpay) (.inl (by simpa using htie))

end Gain

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H A : GroupFamily (Sym2 V)} {P : PageGroup (Sym2 V)}
    {S : Finset (Sym2 V)} {m e : Sym2 V}

/-- Information retained after rotating P onto m and dropping S. -/
structure Shifted (G : SimpleGraph V) (H A : GroupFamily (Sym2 V))
    (P : PageGroup (Sym2 V)) (S : Finset (Sym2 V)) (m : Sym2 V) : Prop where
  feasible : IsFeasible (triangles G) A
  score_eq : score A + 3 = score H
  count : A.card + 1 = H.card
  support : occupied A ⊆ occupied H
  core_sub : core A ⊆ core H
  bases_sub : bases A ⊆ insert m (bases H)
  keeps : ∀ i ∈ H, i ≠ P → i ≠ {S} → i ∈ A
  demands : ∀ e ∈ S, e ≠ m → e ∉ occupied A
  base : ∀ f ∈ fixedEdges P, f ∉ occupied A

theorem IsFeasible.shift_special (h : IsFeasible (triangles G) H)
    (hs : {S} ∈ H) (hp : P ∈ books H) (hm : m ∈ S) (hc : m ∈ closings G P) :
    ∃ A, Shifted G H A P S m := by
  obtain ⟨hp,hpc⟩ := mem_filter.mp hp
  obtain ⟨Q,hQ,hsc,hfix,hsub,hmiss⟩ := (h.valid _ hp).turn hpc hc
  let D : GroupFamily _ := {P,{S}}
  have hd : D ⊆ H := insert_subset hp (singleton_subset_iff.mpr hs)
  have hne : P ≠ {S} := by rintro rfl; simp at hpc
  have hpD : P ∈ D := by simp [D]
  have hsD : {S} ∈ D := by simp [D]
  have hqD : support Q ⊆ occupied D :=
    hsub.trans (insert_subset (IsFeasible.single_sub hsD hm) (support_subset_occupied hpD))
  have hdis : Disjoint (occupied {Q}) (occupied (H \ D)) := by
    rw [occupied_singleton]
    exact (h.disjoint_parts hd).mono_left hqD
  have h3 := triangles_triple G
  have hdis' := hQ.feasible.disjoint_of_occupied h3 hdis
  refine ⟨_,⟨hQ.feasible.union (h.mono sdiff_subset) hdis,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · have hdsc : score D = score {P} + 3 := by
      rw [show D = {P} ∪ {{S}} by simp [D],score_union (by simp [hne]),score_single]
    have hc := score_union (show Disjoint D (H \ D) from disjoint_sdiff)
    rw [union_sdiff_of_subset hd,hdsc] at hc
    rw [score_union hdis',hsc]
    omega
  · rw [card_union_of_disjoint hdis',card_singleton,card_sdiff_of_subset hd,
      show D.card = 2 from card_pair hne]
    have hle : 2 ≤ H.card := (card_pair hne).symm.trans_le (card_le_card hd)
    omega
  · rw [occupied_union,occupied_singleton]
    exact union_subset (hqD.trans (occupied_mono hd)) (occupied_mono sdiff_subset)
  · intro a ha
    obtain ⟨i,hi,hai⟩ := mem_biUnion.mp ha
    rcases mem_union.mp hi with hi|hi
    · obtain rfl := mem_singleton.mp hi
      rw [hfix] at hai
      obtain rfl := mem_singleton.mp hai
      exact mem_biUnion.mpr ⟨_,hs,by simpa using hm⟩
    exact mem_biUnion.mpr ⟨_,(mem_sdiff.mp hi).1,hai⟩
  · intro a ha
    obtain ⟨i,hi,hai⟩ := mem_biUnion.mp ha
    obtain ⟨hi,hic⟩ := mem_filter.mp hi
    rcases mem_union.mp hi with hi|hi
    · obtain rfl := mem_singleton.mp hi
      rw [hfix] at hai
      exact mem_insert.mpr (.inl (mem_singleton.mp hai))
    exact mem_insert_of_mem (mem_biUnion.mpr
      ⟨_,mem_filter.mpr ⟨(mem_sdiff.mp hi).1,hic⟩,hai⟩)
  · intro i hi hne₁ hne₂
    exact mem_union_right _ (mem_sdiff.mpr ⟨hi,by simp [D,hne₁,hne₂]⟩)
  · intro a ha hn ho
    rw [occupied_union,occupied_singleton] at ho
    rcases mem_union.mp ho with hq|hr
    · exact disjoint_right.mp (h.disjoint hp hs hne) (by simpa using ha)
        ((mem_insert.mp (hsub hq)).resolve_left hn)
    exact disjoint_left.mp (h.disjoint_parts hd) (IsFeasible.single_sub hsD ha) hr
  · intro a ha ho
    rw [occupied_union,occupied_singleton] at ho
    exact (mem_union.mp ho).elim (disjoint_right.mp hmiss ha)
      (disjoint_left.mp (h.disjoint_parts hd) (support_subset_occupied hpD (fixed_subset _ ha)))

namespace ColorPlan
variable {C : ColorPlan G F} {a b u : V}

/-- A witness needs only its demand and tagged edge to be free. Its
partner may be on the rotated book, on a different book, or itself free. -/
theorem FreedTip.after_turn (w : C.FreedTip H a b u)
    (ha : IsFeasible (triangles G) A) (hs : occupied A ⊆ occupied H)
    (hb : ∀ f ∈ occupied (F \ C.B) \ bases (F \ C.B), f ∈ tri a b u → f ∉ bases A)
    (hd : s(a,b) ∉ occupied A) :
    Disjoint (tri a b u) (occupied A) ∨ HasPartner A (tri a b u) := by
  obtain ⟨r,ht,hr⟩ := w
  obtain ⟨f,hf,he⟩ := ht.edge
  refine ha.free_or_partner ?_ (hb f hf (by simp [he]))
  intro e he' heo
  rw [he,mem_insert,mem_insert,mem_singleton] at he'
  rcases he' with rfl|rfl|rfl
  · exact False.elim (hd heo)
  · rfl
  · exact False.elim (hr (hs heo))

end ColorPlan
end Tuza
