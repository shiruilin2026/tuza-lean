import Tuza.FairNormalization
import Tuza.Tags

/-! # Partner books and edge-disjointness in a transversal (§3.1) -/

namespace Tuza.ColorPlan
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F H : GroupFamily (Sym2 V)} {S : Finset (Sym2 V)}
  (C : ColorPlan G F) (h : IsOptimal (triangles G) F) (hs : {S} ∈ F)
  {p : S → Finset (Sym2 V)} {k f r : S → Sym2 V} (hp : C.Transversal S p k)
  (hf : ∀ i, f i ∈ C.blue) (hr : ∀ i, C.Red (r i))
  (heq : ∀ i, p i = {i.val,f i,r i})

include h hs hp hr heq in
theorem partner_outside_single (i : S) : f i ∉ S := by
  have ht := (hp.2 i).1
  have hne : i.val ≠ f i := by
    intro he
    have hc := triangles_triple G _ ht
    rw [heq,he,insert_idem] at hc
    have hle : ({f i,r i} : Finset (Sym2 V)).card ≤ 2 := card_le_two
    omega
  intro hm
  have hi := C.red_inter h.feasible ht (by rw [heq]; simp) (hr i) (C.single_ordinary hs)
  rw [support_singleton] at hi
  exact hne (card_le_one.mp hi _ (mem_inter.mpr ⟨by rw [heq]; simp,i.property⟩)
    _ (mem_inter.mpr ⟨by rw [heq]; simp,hm⟩))

include h hs hp hf hr heq in
/-- Every partner is an ordinary book when no contact has a single partner. -/
theorem book_partners (hn : ∀ i, ¬ SinglePartner F S (p i)) :
    ∃ g : S → PageGroup (Sym2 V), (∀ i, g i ∈ books (F \ C.B)) ∧
      (∀ i, f i ∈ support (g i)) := by
  have hex (i : S) : ∃ a ∈ books (F \ C.B), f i ∈ support a := by
    obtain ⟨a,ha,hfa⟩ := mem_biUnion.mp (mem_sdiff.mp (hf i)).1
    refine ⟨a,mem_filter.mpr ⟨ha,?_⟩,hfa⟩
    rcases h.feasible.valid a (mem_sdiff.mp ha).1 with ⟨u,_,rfl⟩ | ⟨t,_,u,_,hne,_,rfl⟩
    · rw [support_singleton] at hfa
      have hne : u ≠ S := fun hu =>
        C.partner_outside_single h hs hp hr heq i (hu ▸ hfa)
      exact False.elim (hn i ⟨u,(mem_sdiff.mp ha).1,hne,
        not_disjoint_iff.mpr ⟨f i,by rw [heq]; simp,hfa⟩⟩)
    · exact card_pair hne
  choose g hg hfg using hex
  exact ⟨g,hg,hfg⟩

include h hp hr heq in
theorem transversal_red_tag (i : S) : C.TagKey (r i) (k i) := by
  obtain ⟨_,_,_,hi,b,hb,a,_,ht,he⟩ := hp.2 i
  have hm : r i ∈ p i := by rw [heq]; simp
  rw [he,mem_insert,mem_insert,mem_singleton] at hm
  have hout := C.red_out h.feasible (hr i)
  rcases hm with hh|hh|hh
  · exact False.elim (hout (hh.symm ▸ (mem_sdiff.mp hi).1))
  · exact False.elim (hout (hh.symm ▸ (mem_sdiff.mp hb).1))
  · exact hh.symm ▸ ht

include h hs hp hr heq in
theorem transversal_injective : Function.Injective p := by
  intro i j he
  apply Subtype.ext
  have hi : i.val ∈ p j := by rw [← he,heq]; simp
  rw [heq,mem_insert,mem_insert,mem_singleton] at hi
  rcases hi with he' | he' | he'
  · exact he'
  · exact False.elim (C.partner_outside_single h hs hp hr heq j (he' ▸ i.property))
  · exact False.elim (C.red_out h.feasible (hr j)
      (IsFeasible.single_sub (C.single_ordinary hs) (he' ▸ i.property)))

include h hs hp hf hr heq in
/-- The common-partner-edge obstruction is applied after reorientation.
The proof allows repeated partner books and needs no base information. -/
theorem transversal_packing (ho : IsOptimal (triangles G) H)
    (hsub : F \ C.B ⊆ H) (hout : ∀ i, r i ∉ occupied H) :
    IsPacking (triangles G) (univ.image p) ∧ (univ.image p).card = 3 := by
  have hs' := hsub (C.single_ordinary hs)
  have hsH (i : S) : i.val ∈ occupied H := IsFeasible.single_sub hs' i.property
  have hfo (i : S) : f i ∈ occupied H := occupied_mono hsub (mem_sdiff.mp (hf i)).1
  have hfn := C.partner_outside_single h hs hp hr heq
  have htag := C.transversal_red_tag h hp hr heq
  have hri : Function.Injective r := by
    intro i j hij
    apply hp.1
    exact C.tag_unique h.feasible (htag i) (hij.symm ▸ htag j)
  have htri (i) : {i.val,f i,r i} ∈ triangles G := (heq i) ▸ (hp.2 i).1
  have hfi : Function.Injective f := by
    intro i j hij
    by_contra hn
    apply ho.no_common_partner_edge hs' i.property j.property (fun he => hn (Subtype.ext he))
      (hfn i) (hout i) (hout j) (hri.ne hn) (htri i)
    rw [hij]
    exact htri j
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact (hp.2 i).1
  · intro t ht u hu hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    obtain ⟨j,_,rfl⟩ := mem_image.mp hu
    have hij : i ≠ j := fun e => hne (congrArg p e)
    have hi : i.val ≠ j.val := fun he => hij (Subtype.ext he)
    have h1 := hfi.ne hij
    have h2 := hri.ne hij
    have h3 := ne_of_mem_of_not_mem i.property (hfn j)
    have h4 := ne_of_mem_of_not_mem j.property (hfn i)
    have h5 := ne_of_mem_of_not_mem (hsH i) (hout j)
    have h6 := ne_of_mem_of_not_mem (hsH j) (hout i)
    have h7 := ne_of_mem_of_not_mem (hfo i) (hout j)
    have h8 := ne_of_mem_of_not_mem (hfo j) (hout i)
    refine disjoint_left.mpr ?_
    intro e hei hej
    simp only [heq,mem_insert,mem_singleton] at hei hej
    grind only
  · rw [card_image_of_injective _ (C.transversal_injective h hs hp hr heq),
      card_univ,Fintype.card_coe]
    exact triangles_triple G _ ((h.feasible.valid _ hs).subset (mem_singleton_self S))

end Tuza.ColorPlan
