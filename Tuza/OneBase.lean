import Tuza.TwoSingles
import Tuza.Turn

/-!
# Every transversal needs two released bases (§3.1)

Turn a single requested book and retain a page avoiding its closing
at the target. After dropping the single, this costs at most four
points. Its contact can now be added freely, while every contact whose
partner was not on a base earns at least one point.
-/

namespace Tuza
open Finset Sym2

section Gains

variable {E : Type*} [DecidableEq E] {M P : Finset (Finset E)}
    {F A : GroupFamily E} {t : Finset E} {d f : E}

/-- If the only possible intersection edge is not a base, the
triangle is free or it has an eligible partner. -/
theorem IsFeasible.free_or_partner (h : IsFeasible M A)
    (he : ∀ e ∈ t, e ∈ occupied A → e = f) (hn : f ∉ bases A) :
    Disjoint t (occupied A) ∨ HasPartner A t := by
  by_cases hd : Disjoint t (occupied A)
  · exact .inl hd
  obtain ⟨e,het,heo⟩ := not_disjoint_iff.mp hd
  obtain rfl := he e het heo
  obtain ⟨g,hg,heg⟩ := mem_biUnion.mp heo
  right
  refine ⟨g,hg,⟨?_,?_⟩,?_⟩
  · exact card_eq_one.mpr ⟨e,eq_singleton_iff_unique_mem.mpr
      ⟨mem_inter.mpr ⟨het,heg⟩,fun a ha =>
        he a (mem_inter.mp ha).1 (support_subset_occupied hg (mem_inter.mp ha).2)⟩⟩
  · intro hc
    have hmiss : ¬∀ u ∈ g, e ∈ u := fun hall =>
      hn (mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨hg,hc⟩,mem_fixed_iff.mpr ⟨heg,hall⟩⟩)
    push Not at hmiss
    obtain ⟨u,hu,hue⟩ := hmiss
    refine ⟨u,hu,disjoint_left.mpr fun a hat hau => ?_⟩
    exact hue (he a hat (support_subset_occupied hg (subset_support hu hau)) ▸ hau)
  · intro j hj hne
    refine disjoint_left.mpr fun a hat haj => ?_
    exact hne (h.owner hj hg haj (by rw [he a hat (support_subset_occupied hj haj)]; exact heg))

/-- Gain three points per free contact and at least one per partner
contact. This applies to any intermediate feasible family. -/
theorem IsOptimal.free_gain (h : IsOptimal M F) (h3 : TripleSystem M)
    (ha : IsFeasible M A) (hp : IsPacking M P)
    (ht : ∀ t ∈ P, Disjoint t (occupied A) ∨ HasPartner A t) :
    score A + P.card + 2 * (P.filter fun t => Disjoint t (occupied A)).card ≤ score F := by
  let Q := P.filter fun t => Disjoint t (occupied A)
  have hq : Q ⊆ P := filter_subset _ _
  have hpartner (t) (ht' : t ∈ P \ Q) : HasPartner A t := by
    obtain ⟨hm,hn⟩ := mem_sdiff.mp ht'
    exact (ht t hm).resolve_left (fun hd => hn (mem_filter.mpr ⟨hm,hd⟩))
  obtain ⟨L,hL,hsub,hgain,_⟩ := partner_gain h3 ha (hp.restrictTo sdiff_subset) hpartner
  have hd : Disjoint (occupied (allSingles Q)) (occupied L) := by
    rw [occupied_allSingles]
    refine (disjoint_biUnion_left _ _ _).mpr fun t hm => ?_
    apply Disjoint.mono_right hsub
    refine disjoint_union_right.mpr ⟨(mem_filter.mp hm).2,?_⟩
    refine (disjoint_biUnion_right _ _ _).mpr fun u hu => ?_
    exact hp.2 (hq hm) (mem_sdiff.mp hu).1 (fun he => (mem_sdiff.mp hu).2 ((show t = u from he) ▸ hm))
  have hQ := (hp.restrictTo hq).feasible
  have hm := h.maximal (hQ.union hL hd)
  rw [score_union (hQ.disjoint_of_occupied h3 hd),score_allSingles] at hm
  have := card_sdiff_add_card_eq_card hq
  change score A + P.card + 2 * Q.card ≤ score F
  omega

/-- A request on one noncore edge costs at most one point, leaves no
new book bases and avoids the requested edge. -/
theorem IsFeasible.trim_spoke (h : IsFeasible M F) (h3 : TripleSystem M)
    (hd : d ∉ core F) :
    ∃ A, IsFeasible M A ∧ occupied A ⊆ occupied F \ {d} ∧ bases A ⊆ bases F ∧
      score F ≤ score A + 1 := by
  by_cases hm : d ∈ occupied F
  case neg =>
    exact ⟨F,h,fun e he => mem_sdiff.mpr ⟨he,fun hd' => hm (mem_singleton.mp hd' ▸ he)⟩,
      Subset.refl _,Nat.le_succ _⟩
  obtain ⟨g,hg,hdg⟩ := mem_biUnion.mp hm
  obtain ⟨u,hu,hdu⟩ := h.avoid_noncore hd g hg
  have hval : ValidGroup M {u} := .inl ⟨_,(h.valid _ hg).subset hu,rfl⟩
  have hsep : Disjoint (occupied {{u}}) (occupied (F \ {g})) := by
    rw [occupied_singleton,support_singleton]
    exact (h.disjoint_rest hg).mono_left (subset_support hu)
  refine ⟨_,hval.feasible.union (h.mono sdiff_subset) hsep,?_,?_,?_⟩
  · rw [occupied_union,occupied_singleton,support_singleton]
    intro e he
    rcases mem_union.mp he with hem | hem
    · exact mem_sdiff.mpr ⟨support_subset_occupied hg (subset_support hu hem),
        disjoint_right.mp hdu hem⟩
    · exact mem_sdiff.mpr ⟨occupied_mono sdiff_subset hem,fun h' =>
        disjoint_left.mp (h.disjoint_rest hg) hdg (mem_singleton.mp h' ▸ hem)⟩
  · intro e he
    obtain ⟨a,ha,hea⟩ := mem_biUnion.mp he
    obtain ⟨ham,hc⟩ := mem_filter.mp ha
    rcases mem_union.mp ham with hu'|hg'
    · obtain rfl := mem_singleton.mp hu'
      simp at hc
    · exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨(mem_sdiff.mp hg').1,hc⟩,hea⟩
  · have he := score_union (show Disjoint ({g} : GroupFamily E) (F \ {g}) from disjoint_sdiff)
    rw [union_sdiff_of_subset (singleton_subset_iff.mpr hg),score_unit] at he
    rw [score_union (hval.feasible.disjoint_of_occupied h3 hsep),score_single]
    split at he <;> omega

end Gains

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {S : Finset (Sym2 V)}
    {g : PageGroup (Sym2 V)} {d : Sym2 V}

/-- Turn one book and adjust its target simultaneously. Away from the
closing, no new edge or base is introduced. -/
theorem IsFeasible.turn_at_cost (h : IsFeasible (triangles G) F) (hg : g ∈ books F)
    (hcl : d ∈ closings G g) (hd : d ∉ core F) :
    ∃ A, IsFeasible (triangles G) A ∧ occupied A ⊆ insert d (occupied F) ∧
      Disjoint (occupied A) (fixedEdges g) ∧ bases A ⊆ insert d (bases F) ∧
      score F ≤ score A + 1 := by
  have h3 := triangles_triple G
  obtain ⟨hm,hc⟩ := mem_filter.mp hg
  obtain ⟨a,ha,hscore,hbase,hsub,hfree⟩ := (h.valid _ hm).turn hc hcl
  have hd' : d ∉ core (F \ {g}) := by
    intro he
    obtain ⟨i,hi,hdi⟩ := mem_biUnion.mp he
    exact hd (mem_biUnion.mpr ⟨i,(mem_sdiff.mp hi).1,hdi⟩)
  obtain ⟨B,hB,hocc,hbases,hbill⟩ :=
    (h.mono (show F \ {g} ⊆ F from sdiff_subset)).trim_spoke h3 hd'
  have hsep : Disjoint (occupied {a}) (occupied B) := by
    rw [occupied_singleton]
    apply Disjoint.mono hsub hocc
    exact disjoint_insert_left.mpr ⟨fun hh => (mem_sdiff.mp hh).2 (mem_singleton_self _),
      (h.disjoint_rest hm).mono_right sdiff_subset⟩
  refine ⟨_,ha.feasible.union hB hsep,?_,?_,?_,?_⟩
  · rw [occupied_union,occupied_singleton]
    exact union_subset (Subset.trans hsub (insert_subset_insert d (support_subset_occupied hm)))
      (Subset.trans hocc (Subset.trans sdiff_subset
        (Subset.trans (occupied_mono sdiff_subset) (subset_insert _ _))))
  · rw [occupied_union,occupied_singleton]
    exact disjoint_union_left.mpr ⟨hfree,(h.disjoint_rest hm).symm.mono
      (Subset.trans hocc sdiff_subset) (fixed_subset _)⟩
  · intro e he
    obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp he
    obtain ⟨hi,hci⟩ := mem_filter.mp hi
    rcases mem_union.mp hi with hi|hi
    · obtain rfl := mem_singleton.mp hi
      exact mem_insert.mpr (.inl (mem_singleton.mp (hbase ▸ hi')))
    · have hh := hbases (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,hci⟩,hi'⟩)
      obtain ⟨l,hl,hel⟩ := mem_biUnion.mp hh
      obtain ⟨hl,hcl⟩ := mem_filter.mp hl
      exact mem_insert_of_mem (mem_biUnion.mpr
        ⟨l,mem_filter.mpr ⟨(mem_sdiff.mp hl).1,hcl⟩,hel⟩)
  · have he := score_union (show Disjoint ({g} : GroupFamily _) (F \ {g}) from disjoint_sdiff)
    rw [union_sdiff_of_subset (singleton_subset_iff.mpr hm)] at he
    rw [score_union (ha.feasible.disjoint_of_occupied h3 hsep),hscore,he]
    omega

namespace ColorPlan

variable (C : ColorPlan G F) (h : IsOptimal (triangles G) F) (hs : {S} ∈ F)
    {p : S → Finset (Sym2 V)} {k f r : S → Sym2 V}
    (hp : C.Transversal S p k) (hf : ∀ i, f i ∈ C.blue)
    (hr : ∀ i, C.Red (r i)) (heq : ∀ i, p i = {i.val,f i,r i})

include hf in
private theorem base_after_orientation (ho : IsFeasible (triangles G) H)
    (hsub : F \ C.B ⊆ H) {j : S} (hm : f j ∈ bases (H \ {{S}})) :
    ∃ a ∈ C.release, f j ∈ fixedEdges a := by
  obtain ⟨a,ha,hfa⟩ := mem_biUnion.mp hm
  obtain ⟨ha,hca⟩ := mem_filter.mp ha
  obtain ⟨b,hb,hfb⟩ := mem_biUnion.mp (mem_sdiff.mp (hf j)).1
  obtain rfl := ho.owner (mem_sdiff.mp ha).1 (hsub hb) (fixed_subset _ hfa) hfb
  exact ⟨a,C.released_base (mem_filter.mpr ⟨hb,hca⟩) (hf j) hfa,hfa⟩

include h hs hp hf hr heq in
/-- Turning a base contact saves enough for the exchange unless a
different contact also uses a released base. -/
theorem another_base (i : S) (hg : g ∈ C.release) (hb : f i ∈ fixedEdges g) :
    ∃ j : S, j ≠ i ∧ ∃ a ∈ C.release, f j ∈ fixedEdges a := by
  obtain ⟨H,ho,hsub,hout,hcore⟩ := C.expose_transversal h hs hp hr heq
  obtain ⟨hpack,hsize⟩ := C.transversal_packing h hs hp hf hr heq ho hsub hout
  obtain ⟨d,hcl,_⟩ := C.input _ hg
  have hcall : C.Calls (f i) d := ⟨g,hg,hb,hcl⟩
  have hmiss (j : S) : d ∉ p j := fun hm => C.calls_avoid h hs hp heq hcall
    (mem_biUnion.mpr ⟨p j,mem_image_of_mem _ (mem_univ _),hm⟩)
  have hd : d ∉ core (H \ {{S}}) := by
    intro hd'
    obtain ⟨a,ha,hda⟩ := mem_biUnion.mp hd'
    exact hcore i d hcall (mem_biUnion.mpr ⟨a,(mem_sdiff.mp ha).1,hda⟩)
  have hsH := hsub (C.single_ordinary hs)
  obtain ⟨hgi,hgc⟩ := mem_filter.mp (C.ordinary hg)
  have hbook : g ∈ books (H \ {{S}}) := by
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hsub hgi,?_⟩,hgc⟩
    intro he
    obtain rfl := mem_singleton.mp he
    simp at hgc
  obtain ⟨A,ha,hocc,hfree,hbases,hcost⟩ := (ho.feasible.mono
    (show H \ {{S}} ⊆ H from sdiff_subset)).turn_at_cost hbook hcl hd
  have hbill : score H ≤ score A + 4 := by
    have he := score_union (show Disjoint ({{S}} : GroupFamily _) (H \ {{S}})
      from disjoint_sdiff)
    rw [union_sdiff_of_subset (singleton_subset_iff.mpr hsH),score_single] at he
    omega
  have hint (j : S) (e) (he : e ∈ p j) (heo : e ∈ occupied A) : e = f j := by
    have heH := (mem_insert.mp (hocc heo)).resolve_left (fun he' => hmiss j (he' ▸ he))
    rw [heq,mem_insert,mem_insert,mem_singleton] at he
    rcases he with rfl|h'|rfl
    · exact False.elim (disjoint_left.mp (ho.feasible.disjoint_rest hsH)
        (by simp) heH)
    · exact h'
    · exact False.elim (hout j (occupied_mono sdiff_subset heH))
  have hpaid : Disjoint (p i) (occupied A) := by
    refine disjoint_left.mpr fun e he hea => ?_
    exact disjoint_left.mp hfree (hint i _ he hea ▸ hea) hb
  by_contra hnone
  have hother (j : S) (hj : j ≠ i) : f j ∉ bases A := by
    intro hm
    have hfj : f j ∈ p j := by simp [heq]
    have hb' := (mem_insert.mp (hbases hm)).resolve_left (fun he => hmiss j (he ▸ hfj))
    exact hnone ⟨j,hj,C.base_after_orientation hf ho.feasible hsub hb'⟩
  have hadd (t) (ht : t ∈ univ.image p) : Disjoint t (occupied A) ∨ HasPartner A t := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    by_cases hji : j = i
    · exact .inl (hji.symm ▸ hpaid)
    · exact ha.free_or_partner (hint j) (hother j hji)
  have hgain := ho.free_gain (triangles_triple G) ha hpack hadd
  have hpos : 0 < ((univ.image p).filter fun t => Disjoint t (occupied A)).card :=
    card_pos.mpr ⟨p i,mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),hpaid⟩⟩
  omega

include h hs hp hf hr heq in
theorem two_bases :
    ∃ i j : S, i ≠ j ∧ (∃ a ∈ C.release, f i ∈ fixedEdges a) ∧
      ∃ b ∈ C.release, f j ∈ fixedEdges b := by
  obtain ⟨i,a,ha,hfa⟩ := C.exists_released_partner h hs hp hf hr heq
  obtain ⟨j,hji,hb⟩ := C.another_base h hs hp hf hr heq i ha hfa
  exact ⟨i,j,hji.symm,⟨a,ha,hfa⟩,hb⟩

include h hs hp hf hr heq in
/-- Once a contact with a single partner is identified, both remaining
contacts use released bases. -/
theorem pair_of_bases (i : S) (hi : SinglePartner F S (p i)) :
    ∀ j, j ≠ i → ∃ b ∈ C.release, f j ∈ fixedEdges b := by
  obtain ⟨a,b,hab,⟨x,hx,hfx⟩,y,hy,hfy⟩ := C.two_bases h hs hp hf hr heq
  have hai : a ≠ i := fun he => C.no_single_book h hs hr heq a (C.ordinary hx)
    (fixed_subset _ hfx) (he.symm ▸ hi)
  have hbi : b ≠ i := fun he => C.no_single_book h hs hr heq b (C.ordinary hy)
    (fixed_subset _ hfy) (he.symm ▸ hi)
  have hS := triangles_triple G _ ((h.feasible.valid _ hs).subset (mem_singleton_self S))
  have hall : ({a,b,i} : Finset S) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    simp [card_insert_of_notMem,hab,hai,hbi,hS]
  intro j hji
  have hj : j ∈ ({a,b,i} : Finset S) := by rw [hall]; exact mem_univ j
  simp only [mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl|hji'
  · exact ⟨x,hx,hfx⟩
  · exact ⟨y,hy,hfy⟩
  · exact False.elim (hji hji')

end ColorPlan
end Tuza
