import Tuza.OneBase

/-!
# Lemma 2.1 for every family of maximum score

Section 2 introduces blocks for any feasible family attaining the maximum score.
The argument below uses the score alone. Reorienting blocks preserves it, and each
of the exchanges in the one-edge case increases it strictly.
-/

namespace Tuza.ColorPlan
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F A : GroupFamily (Sym2 V)} {g : PageGroup (Sym2 V)}
    {T : Finset (Sym2 V)} {e : Sym2 V} (C : ColorPlan G F)

/-- Replacing the books in the blocks leaves the score unchanged. The requested
edges remain occupied or fixed only if supplied by the unchanged groups. -/
private theorem orient_score (h : IsFeasible (triangles G) F) (X : Finset (Sym2 V))
    (hlocal : ∀ i ∈ C.B, ∃ j, ValidGroup (triangles G) j ∧ j.card = 2 ∧
      support j ⊆ insert (C.extra i) (support i) ∧ Disjoint (support j) X) :
    ∃ F', IsFeasible (triangles G) F' ∧ score F' = score F ∧ F \ C.B ⊆ F' ∧
      (∀ e ∈ X, e ∈ occupied F' → e ∈ occupied (F \ C.B)) ∧
      (∀ e ∈ X, e ∈ core F' → e ∈ core (F \ C.B)) := by
  let B := C.B
  let extra := C.extra
  have hB : B ⊆ books F := C.sub
  have hex : ∀ i ∈ B, extra i ∈ closings G i ∧ extra i ∉ occupied F := C.closes
  have hs : B ⊆ F := Subset.trans hB (filter_subset _ _)
  have h3 := triangles_triple G
  have hpair := h.blocks_disjoint hB hex C.injective
  let f (g : PageGroup (Sym2 V)) := if hg : g ∈ B then (hlocal g hg).choose else g
  have hf (g) (hg : g ∈ B) : ValidGroup (triangles G) (f g) ∧ (f g).card = 2 ∧
      support (f g) ⊆ insert (extra g) (support g) ∧ Disjoint (support (f g)) X := by
    simpa [f, hg] using (hlocal g hg).choose_spec
  have hdis {i j} (hi : i ∈ B) (hj : j ∈ B) (hne : i ≠ j) :
      Disjoint (support (f i)) (support (f j)) :=
    (hpair hi hj hne).mono (hf _ hi).2.2.1 (hf _ hj).2.2.1
  have hfij : Set.InjOn f ↑B := by
    intro i hi j hj heq
    by_contra hne
    obtain ⟨e, he⟩ := (hf i hi).1.support_nonempty h3
    exact disjoint_left.mp (hdis hi hj hne) he (heq ▸ he)
  have hnew : IsFeasible (triangles G) (B.image f) := by
    constructor
    · intro i hi
      obtain ⟨g, hg, rfl⟩ := mem_image.mp hi
      exact (hf g hg).1
    · intro i hi j hj hne
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hj
      exact hdis ha hb (fun he => hne (congrArg f he))
  have hdrest : Disjoint (occupied (B.image f)) (occupied (F \ B)) := by
    refine (disjoint_biUnion_left _ _ _).mpr fun i hi => ?_
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hi
    refine Disjoint.mono_left (hf g hg).2.2.1 (disjoint_insert_left.mpr ⟨?_, ?_⟩)
    · intro hx
      obtain ⟨j, hj, he⟩ := mem_biUnion.mp hx
      exact (hex g hg).2 (support_subset_occupied (mem_sdiff.mp hj).1 he)
    · exact (h.disjoint_parts hs).mono_left (support_subset_occupied hg)
  have hb : books B = B := filter_eq_self.mpr fun _ hg => (mem_filter.mp (hB hg)).2
  have hb' : books (B.image f) = B.image f := by
    refine filter_eq_self.mpr fun i hi => ?_
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hi
    exact (hf g hg).2.1
  have hc := card_image_of_injOn hfij
  have hscore : score (B.image f) = score B := by
    rw [score, score, hb', hb, hc]
  have heq : score (B.image f ∪ (F \ B)) = score F := by
    rw [score_union (hnew.disjoint_of_occupied h3 hdrest), hscore,
      ← score_union disjoint_sdiff, union_sdiff_of_subset hs]
  have hback {i e} (hi : i ∈ B.image f ∪ (F \ B)) (he : e ∈ X) (hei : e ∈ support i) :
      i ∈ F \ B := by
    rcases mem_union.mp hi with hi | hi
    · obtain ⟨g,hg,rfl⟩ := mem_image.mp hi
      exact False.elim (disjoint_left.mp (hf g hg).2.2.2 hei he)
    · exact hi
  refine ⟨_,hnew.union (h.mono sdiff_subset) hdrest,heq,subset_union_right,?_,?_⟩
  · intro e he hm
    obtain ⟨i,hi,hei⟩ := mem_biUnion.mp hm
    exact mem_biUnion.mpr ⟨i,hback hi he hei,hei⟩
  · intro e he hm
    obtain ⟨i,hi,hei⟩ := mem_biUnion.mp hm
    exact mem_biUnion.mpr ⟨i,hback hi he (fixed_subset _ hei),hei⟩

variable (h : IsFeasible (triangles G) F)
    (hmax : ∀ {L}, IsFeasible (triangles G) L → score L ≤ score F)

include hmax in
/-- Inserting a free triangle earns three points, even if freeing it cost one. -/
private theorem score_insert (ht : T ∈ triangles G) (ha : IsFeasible (triangles G) A)
    (hcost : score F ≤ score A + 1) : ¬Disjoint T (occupied A) := by
  intro hd
  have hs : ValidGroup (triangles G) {T} := .inl ⟨_,ht,rfl⟩
  have hdis : Disjoint (occupied {{T}}) (occupied A) := by simpa using hd
  have hb := hmax (hs.feasible.union ha hdis)
  rw [score_union (hs.feasible.disjoint_of_occupied (triangles_triple G) hdis),score_single] at hb
  omega

include h hmax

/-- With at most one ordinary edge, the triangle must meet an ordinary base.
Otherwise it is free, attaches to a single, or replaces a page of a book. -/
private theorem score_lone_base (ht : T ∈ triangles G) (hn : C.Nonface T)
    (hle : (T ∩ occupied (F \ C.B)).card ≤ 1) :
    ∃ e ∈ T, ∃ g ∈ books (F \ C.B), e ∈ fixedEdges g ∧ T ∩ occupied (F \ C.B) = {e} := by
  obtain ⟨H,hH,hs,hsub,hocc,_⟩ := C.orient_score h T (by
    intro i hi
    obtain ⟨a,ha,ha'⟩ := not_subset.mp (hn i hi)
    obtain ⟨hiF,hic⟩ := mem_filter.mp (C.sub hi)
    exact (h.valid i hiF).orient_away hic (C.closes i hi).1 ht ha ha')
  have hhit := score_insert hmax ht hH (by omega)
  obtain ⟨a,hat,hao⟩ := not_disjoint_iff.mp hhit
  have ha := hocc a hat hao
  have hone : T ∩ occupied (F \ C.B) = {a} :=
    eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨hat,ha⟩,fun x hx =>
      card_le_one.mp hle x hx a (mem_inter.mpr ⟨hat,ha⟩)⟩
  have hbase : a ∈ bases H := by
    by_contra hnbase
    have only (x) (hx : x ∈ T) (ho : x ∈ occupied H) : x = a :=
      mem_singleton.mp (hone ▸ mem_inter.mpr ⟨hx,hocc x hx ho⟩)
    have partner := (hH.free_or_partner only hnbase).resolve_left hhit
    have hp : IsPacking (triangles G) {T} := by simp [IsPacking,ht]
    obtain ⟨L,hL,_,hgain,_⟩ := partner_gain (triangles_triple G) hH hp (by simpa using partner)
    rw [card_singleton] at hgain
    have := hmax hL
    omega
  obtain ⟨g,hg,hag⟩ := mem_biUnion.mp hbase
  obtain ⟨i,hi,hai⟩ := mem_biUnion.mp ha
  obtain ⟨hgH,hgc⟩ := mem_filter.mp hg
  obtain rfl := hH.owner (hsub hi) hgH hai (fixed_subset _ hag)
  exact ⟨a,hat,_,mem_filter.mpr ⟨hi,hgc⟩,hag,hone⟩

/-- For a released base, orient its target away from the input as well as
the triangle. Turning the source and keeping an avoiding page in the target
then costs at most one point. -/
private theorem score_released_impossible
    (ht : T ∈ triangles G) (hn : C.Nonface T)
    (hg : g ∈ C.release) (he : e ∈ fixedEdges g)
    (hone : T ∩ occupied (F \ C.B) = {e}) : False := by
  obtain ⟨hgR,hgc⟩ := mem_filter.mp (C.ordinary hg)
  have hvg := h.valid g (mem_sdiff.mp hgR).1
  obtain ⟨d,hd,hdn⟩ := C.input _ hg
  have het : e ∈ T :=
    (mem_inter.mp (show e ∈ T ∩ occupied (F \ C.B) by rw [hone];simp)).1
  have heg := fixed_subset g he
  have hsg : T ∩ support g = {e} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨het,heg⟩,fun f hf => ?_⟩
    exact mem_singleton.mp (hone ▸ inter_subset_inter (Subset.refl T)
      (support_subset_occupied hgR) hf)
  obtain ⟨U,hu,hdu,_,hTU,f,hfu,hfg⟩ := hvg.source_face hgc he hd ht hsg
  have plan (i) (hi : i ∈ C.B) :
      ∃ j, ValidGroup (triangles G) j ∧ j.card = 2 ∧
        support j ⊆ insert (C.extra i) (support i) ∧ Disjoint (support j) (insert d T) := by
    have hm := mem_filter.mp (C.sub hi)
    have hv := h.valid i hm.1
    have hx := (C.closes i hi).1
    by_cases hdi : d ∈ insert (C.extra i) (support i)
    · have hdis := C.rest_disjoint h hgR hi
      have hti := hvg.target_miss hgc he hd ht het hv hm.2 hx hdi hdis
      obtain ⟨j,hj,hc,hsub,havoid⟩ := hv.orient_away hm.2 hx hu hfu
        (disjoint_left.mp hdis hfg)
      exact ⟨j,hj,hc,hsub,disjoint_insert_right.mpr
        ⟨disjoint_right.mp havoid hdu,hti.symm.mono_left hsub⟩⟩
    · obtain ⟨a,ha,ha'⟩ := not_subset.mp (hn i hi)
      obtain ⟨j,hj,hc,hsub,havoid⟩ := hv.orient_away hm.2 hx ht ha ha'
      exact ⟨j,hj,hc,hsub,disjoint_insert_right.mpr ⟨fun he => hdi (hsub he),havoid⟩⟩
  obtain ⟨H,hH,hs,hsub,hocc,hcore⟩ := C.orient_score h (insert d T) plan
  have hdH : d ∉ core H := fun hh => hdn (hcore d (mem_insert_self _ _) hh)
  obtain ⟨A,ha,hoccA,hfree,_,hcost⟩ :=
    hH.turn_at_cost (mem_filter.mpr ⟨hsub hgR,hgc⟩) hd hdH
  refine score_insert hmax ht ha (hs ▸ hcost) (disjoint_left.mpr ?_)
  intro x hxt hxa
  have hxH : x ∈ occupied H := (mem_insert.mp (hoccA hxa)).resolve_left
    (fun heq => disjoint_left.mp hTU hxt (heq.symm ▸ hdu))
  have hxe : x = e := mem_singleton.mp (hone ▸ mem_inter.mpr
    ⟨hxt,hocc x (mem_insert_of_mem hxt) hxH⟩)
  exact disjoint_left.mp hfree hxa (hxe.symm ▸ he)

/-- Lemma 2.1 of the manuscript. Every nonface avoiding compulsory bases has
at least two blue edges. A red edge then makes it a contact. The only
optimization hypothesis is maximal score among feasible families. -/
theorem external_triangle_of_max_score (ht : T ∈ triangles G)
    (hn : C.Nonface T) (hc : Disjoint T C.compulsory) :
    2 ≤ (T ∩ C.blue).card ∧ (∀ r ∈ T, C.Red r → C.Contact T) := by
  have htwo : 2 ≤ (T ∩ C.blue).card := by
    have heq : T ∩ C.blue = T ∩ occupied (F \ C.B) := by
      ext a
      simp only [blue,mem_inter,mem_sdiff]
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,disjoint_left.mp hc h.1⟩⟩
    rw [heq]
    by_contra! hlt
    obtain ⟨a,hat,i,hi,hai,hone⟩ := C.score_lone_base h hmax ht hn (by omega)
    by_cases hr : i ∈ C.release
    · exact C.score_released_impossible h hmax ht hn hr hai hone
    exact disjoint_left.mp hc hat (mem_biUnion.mpr ⟨_,mem_sdiff.mpr ⟨hi,hr⟩,hai⟩)
  refine ⟨htwo,fun r hr hred => ?_⟩
  have hro := C.red_out h hred
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (by omega : 1 < (T ∩ C.blue).card)
  obtain ⟨hat,hac⟩ := mem_inter.mp ha
  obtain ⟨hbt,hbc⟩ := mem_inter.mp hb
  have hao := (mem_sdiff.mp hac).1
  have hbo := (mem_sdiff.mp hbc).1
  obtain ⟨g,hg,hag⟩ := mem_biUnion.mp hao
  obtain ⟨i,hi,hbi⟩ := mem_biUnion.mp hbo
  have har := ne_of_mem_of_not_mem hao hro
  have hbr := ne_of_mem_of_not_mem hbo hro
  refine ⟨r,hr,hred,a,hac,b,hbc,?_,g,hg,i,hi,?_⟩
  · exact (eq_of_subset_of_card_le
      (insert_subset hat (insert_subset hbt (singleton_subset_iff.mpr hr)))
      (by simp [triangles_triple G T ht,card_insert_of_notMem,hab,har,hbr])).symm
  · refine ⟨?_,hag,hbi⟩
    rintro rfl
    exact hab (card_le_one.mp (C.red_inter h ht hr hred hg)
      a (mem_inter.mpr ⟨hat,hag⟩) b (mem_inter.mpr ⟨hbt,hbi⟩))

end Tuza.ColorPlan
