import Tuza.Repeated
import Tuza.Quiet

/-!
# One released base and two single partners (§3.1)

The turned book and the contact using its base recover seven points.
The other two contacts gain at least two points from their partners,
including when they have the same partner. At most one point is lost
on the input at the target.
-/

namespace Tuza
open Finset Sym2

section Savings

variable {E : Type*} [DecidableEq E] {M Q : Finset (Finset E)}
    {H J : GroupFamily E} {A g : PageGroup E} {S T : Finset E} {d : E}

private theorem score_union_le (I J : GroupFamily E) : score (I ∪ J) ≤ score I + score J := by
  have hc := card_union_le I J
  have hb := card_union_le (books I) (books J)
  have he : books (I ∪ J) = books I ∪ books J := filter_union _ _ _
  rw [score,he,score,score]
  omega

/-- Recover seven points at one book contact while sending one request.
Two other contacts having eligible partners then give a strict gain. -/
theorem IsOptimal.no_two_partner_gains (h : IsOptimal M H) (h3 : TripleSystem M)
    (hs : {S} ∈ H) (hg : g ∈ H) (hj : J ⊆ H)
    (hp : IsPacking M Q) (hc : Q.card = 2) (hpartner : ∀ u ∈ Q, HasPartner J u)
    (ht : T ∈ M) (ha : ValidGroup M A) (hA : A.card = 2) (hAT : Disjoint (support A) T)
    (hd : d ∉ core H)
    (hdis : Disjoint (support A ∪ T) (occupied J ∪ Q.biUnion id))
    (he : ∀ e ∈ (support A ∪ T) ∪ Q.biUnion id, e ∈ occupied H →
      e = d ∨ e ∈ occupied J ∨ e ∈ S ∨ e ∈ support g) : False := by
  let R := ({{S}} ∪ {g}) ∪ J
  have hR : R ⊆ H := union_subset (union_subset (singleton_subset_iff.mpr hs)
    (singleton_subset_iff.mpr hg)) hj
  have hscore : score R ≤ 7 + score J := by
    have h1 := score_union_le ({{S}} ∪ {g}) J
    have h2 := score_union_le {{S}} {g}
    rw [score_single,score_unit] at h2
    unfold R
    split at h2 <;> omega
  obtain ⟨L,hL,hpool,hgain,_⟩ := partner_gain h3 (h.feasible.mono hj) hp hpartner
  have ht' : ValidGroup M {T} := .inl ⟨T,ht,rfl⟩
  have hsep : Disjoint (occupied {A}) (occupied {{T}}) := by simpa using hAT
  have hAT' := ha.feasible.union ht'.feasible hsep
  have hocc : occupied ({A} ∪ {{T}}) = support A ∪ T := by rw [occupied_union]; simp
  have hsep' : Disjoint (occupied ({A} ∪ {{T}})) (occupied L) := by
    rw [hocc]
    exact hdis.mono_right hpool
  have hbound (e) (he' : e ∈ occupied (({A} ∪ {{T}}) ∪ L))
      (heH : e ∈ occupied (H \ R)) : e ∈ ({d} : Finset E) := by
    have hn : e ∉ occupied R := disjoint_right.mp (h.feasible.disjoint_parts hR) heH
    have hJ : e ∉ occupied J := fun hem => hn (occupied_mono subset_union_right hem)
    have hS : e ∉ S := fun hem => hn (IsFeasible.single_sub (by simp [R]) hem)
    have hg' : e ∉ support g := fun hem => hn (support_subset_occupied (by simp [R]) hem)
    rw [occupied_union,hocc] at he'
    have hex : e ∈ (support A ∪ T) ∪ Q.biUnion id := by
      rcases mem_union.mp he' with hm | hm
      · exact mem_union_left _ hm
      · exact mem_union_right _ ((mem_union.mp (hpool hm)).resolve_left hJ)
    exact mem_singleton.mpr ((he _ hex (occupied_mono sdiff_subset heH)).resolve_right
      (fun h => h.elim hJ (fun h => h.elim hS hg')))
  have hav := h.feasible.avoid_noncore hd
  have hm := h.exchange_avoidable h3 hR (hAT'.union hL hsep')
    (fun _ hu => hav _ (mem_sdiff.mp hu).1) hbound
  rw [score_union (hAT'.disjoint_of_occupied h3 hsep'),
    score_union (ha.feasible.disjoint_of_occupied h3 hsep),score_single,
    score_unit,ite_eq_left hA,card_singleton] at hm
  omega

end Savings

namespace ColorPlan

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F H : GroupFamily (Sym2 V)} {S : Finset (Sym2 V)} {g : PageGroup (Sym2 V)}
  (C : ColorPlan G F) (h : IsOptimal (triangles G) F) (hs : {S} ∈ F)
  {p : S → Finset (Sym2 V)} {k f r : S → Sym2 V} (hp : C.Transversal S p k)
  (hf : ∀ i, f i ∈ C.blue) (hr : ∀ i, C.Red (r i))
  (heq : ∀ i, p i = {i.val,f i,r i})
  (ho : IsOptimal (triangles G) H) (hsub : F \ C.B ⊆ H)
  (hout : ∀ i, r i ∉ occupied H)
  (hd : ∀ i, ∀ a ∈ C.release, f i ∈ fixedEdges a → ∀ d ∈ closings G a, d ∉ core H)

include h hs hr heq in
theorem single_partner_edge (i : S) (hu : SinglePartner F S (p i)) :
    ∃ U : Finset (Sym2 V), {U} ∈ F ∧ U ≠ S ∧ f i ∈ U := by
  obtain ⟨U,hU,hne,hmeet⟩ := hu
  obtain ⟨e,het,heu⟩ := not_disjoint_iff.mp hmeet
  refine ⟨U,hU,hne,?_⟩
  rw [heq,mem_insert,mem_insert,mem_singleton] at het
  rcases het with rfl|rfl|rfl
  · have hdis : Disjoint (support {S}) (support {U}) := h.feasible.disjoint hs hU (by simpa using hne.symm)
    rw [support_singleton,support_singleton] at hdis
    exact False.elim (disjoint_left.mp hdis i.property heu)
  · exact heu
  · exact False.elim (C.red_out h.feasible (hr i) (IsFeasible.single_sub (C.single_ordinary hU) heu))

include h hs hr heq in
theorem no_single_book (i : S) (hg : g ∈ books (F \ C.B)) (hfg : f i ∈ support g) :
    ¬SinglePartner F S (p i) := by
  intro hn
  obtain ⟨U,hU,_,hfu⟩ := C.single_partner_edge h hs hr heq i hn
  obtain ⟨hgi,hc⟩ := mem_filter.mp hg
  have hne : g ≠ {U} := by rintro rfl; simp at hc
  exact disjoint_left.mp (h.feasible.disjoint (mem_sdiff.mp hgi).1 hU hne)
    hfg (by simpa using hfu)

include h hs hp hf hr heq ho hsub hout in
/-- A contact on a released base cannot have two single-partner contacts
as the rest of its transversal. The distinguished input is the only edge
whose status in the reoriented core is used. -/
theorem no_base_two_singles (i : S) (hg : g ∈ C.release) (hb : f i ∈ fixedEdges g)
    {d : Sym2 V} (hcl : d ∈ closings G g) (hd' : d ∉ core H)
    (hother : ∀ j, j ≠ i → SinglePartner F S (p j)) : False := by
  let J := (F \ C.B).filter fun a => a.card = 1 ∧ a ≠ {S}
  have hj : J ⊆ H := Subset.trans (filter_subset _ _) hsub
  have hsj : {S} ∉ J := by simp [J]
  obtain ⟨hgi,hgc⟩ := mem_filter.mp (C.ordinary hg)
  have hgj : g ∉ J := fun h => by have := (mem_filter.mp h).2.1; omega
  have hsH := hsub (C.single_ordinary hs)
  have hgH := hsub hgi
  have hsd : Disjoint S (occupied J) := by
    rw [← support_singleton S]
    exact (disjoint_biUnion_right _ _ _).mpr fun a ha =>
      ho.feasible.disjoint hsH (hj ha) (fun he => hsj (he ▸ ha))
  have hgd : Disjoint (support g) (occupied J) :=
    (disjoint_biUnion_right _ _ _).mpr fun a ha =>
      ho.feasible.disjoint hgH (hj ha) (fun he => hgj (he ▸ ha))
  have hdj : d ∉ occupied J := by
    intro hm
    obtain ⟨a,ha,hda⟩ := mem_biUnion.mp hm
    obtain ⟨u,rfl⟩ := card_eq_one.mp (mem_filter.mp ha).2.1
    exact hd' (mem_biUnion.mpr ⟨_,hj ha,by simpa using hda⟩)
  have hgs : g ≠ {S} := by rintro rfl; simp at hgc
  have hgs' : Disjoint S (support g) := by
    rw [← support_singleton S]
    exact ho.feasible.disjoint hsH hgH hgs.symm
  have hv := ho.feasible.valid _ hgH
  have htri := (hp.2 i).1
  have hS := (ho.feasible.valid _ hsH).subset (mem_singleton_self S)
  have hmiss (j : S) : d ∉ p j :=
    hv.closing_misses hgc hb hcl hS hgs' htri (by rw [heq]; simp) i.property
      (by rw [heq]; simp) (hp.2 j).1 j.property (by rw [heq]; simp)
  have hi : i.val ∈ p i := by rw [heq]; simp
  have hno : i.val ∉ insert d (support g) := by
    intro hm
    exact (mem_insert.mp hm).elim (fun he => hmiss i (he ▸ hi))
      (disjoint_left.mp hgs' i.property)
  obtain ⟨A,hA,hcA,hsA,hdA⟩ := hv.orient_away hgc hcl htri hi hno
  obtain ⟨hpack,hpc⟩ := C.transversal_packing h hs hp hf hr heq ho hsub hout
  let Q := (univ.image p).erase (p i)
  have hmem (j : S) : p j ∈ univ.image p := mem_image_of_mem p (mem_univ j)
  have hc : Q.card = 2 := by unfold Q; rw [card_erase_of_mem (hmem i),hpc]
  have hsubQ : Q ⊆ univ.image p := erase_subset _ _
  have hpartners (t) (ht : t ∈ Q) : HasPartner J t := by
    obtain ⟨hne,ht'⟩ := mem_erase.mp ht
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht'
    obtain ⟨U,hU,hUS,hfU⟩ :=
      C.single_partner_edge h hs hr heq j (hother j (fun he => hne (congrArg p he)))
    have hU' := C.single_ordinary hU
    have hUJ : {U} ∈ J := mem_filter.mpr ⟨hU',card_singleton _,by simpa using hUS⟩
    have hfu : f j ∈ support {U} := by simpa using hfU
    refine ⟨{U},hUJ,⟨?_,by simp⟩,?_⟩
    · exact le_antisymm (C.red_inter h.feasible (hp.2 j).1 (by rw [heq]; simp) (hr j) hU')
        (card_pos.mpr ⟨f j,mem_inter.mpr ⟨by rw [heq]; simp,hfu⟩⟩)
    · intro a ha hne
      refine disjoint_left.mpr fun e he hea => ?_
      rw [heq,mem_insert,mem_insert,mem_singleton] at he
      rcases he with rfl|rfl|rfl
      · exact disjoint_left.mp hsd j.property (support_subset_occupied ha hea)
      · exact disjoint_left.mp (ho.feasible.disjoint (hj ha) (hj hUJ) hne) hea hfu
      · exact hout j (support_subset_occupied (hj ha) hea)
  have hpool (e) (he : e ∈ Q.biUnion id) (heH : e ∈ occupied H) : e ∈ occupied J ∨ e ∈ S := by
    obtain ⟨t,ht,het⟩ := mem_biUnion.mp he
    obtain ⟨hne,ht'⟩ := mem_erase.mp ht
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht'
    obtain ⟨U,hU,hUS,hfU⟩ :=
      C.single_partner_edge h hs hr heq j (hother j (fun he => hne (congrArg p he)))
    have hUJ : {U} ∈ J := mem_filter.mpr ⟨C.single_ordinary hU,card_singleton _,by simpa using hUS⟩
    change e ∈ p j at het
    rw [heq,mem_insert,mem_insert,mem_singleton] at het
    rcases het with rfl|rfl|rfl
    · exact .inr j.property
    · exact .inl (IsFeasible.single_sub hUJ hfU)
    · exact False.elim (hout j heH)
  have hused (e) (he : e ∈ support A ∪ p i) (heH : e ∈ occupied H) :
      e = d ∨ e ∈ S ∨ e ∈ support g := by
    rcases mem_union.mp he with h | h
    · exact (mem_insert.mp (hsA h)).imp_right Or.inr
    rw [heq,mem_insert,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact .inr (.inl i.property)
    · exact .inr (.inr (fixed_subset g hb))
    · exact False.elim (hout i heH)
  have hdis : Disjoint (support A ∪ p i) (occupied J ∪ Q.biUnion id) := by
    refine disjoint_left.mpr fun e he he' => ?_
    rcases mem_union.mp he' with hj' | hq
    · rcases hused _ he (occupied_mono hj hj') with rfl|hem|hem
      · exact hdj hj'
      · exact disjoint_left.mp hsd hem hj'
      · exact disjoint_left.mp hgd hem hj'
    rcases mem_union.mp he with ha|ht
    · rcases mem_insert.mp (hsA ha) with rfl|hem
      · obtain ⟨t,ht,het⟩ := mem_biUnion.mp hq
        obtain ⟨j,_,rfl⟩ := mem_image.mp (hsubQ ht)
        exact hmiss j het
      rcases hpool _ hq (support_subset_occupied hgH hem) with hem'|hem'
      · exact disjoint_left.mp hgd hem hem'
      · exact disjoint_left.mp hgs' hem' hem
    obtain ⟨t,ht',het⟩ := mem_biUnion.mp hq
    exact disjoint_left.mp (hpack.2 (hsubQ ht') (hmem i) (mem_erase.mp ht').1) het ht
  apply ho.no_two_partner_gains (triangles_triple G) hsH hgH hj
    (hpack.restrictTo hsubQ) hc hpartners htri hA hcA hdA hd' hdis
  intro e he heH
  rcases mem_union.mp he with hea|heq'
  · exact (hused _ hea heH).imp_right Or.inr
  · exact .inr ((hpool _ heq' heH).imp_right Or.inl)

include h hs hp hf hr heq in
/-- Identify the particular partner edge and the released book in the
no-spoke obstruction. -/
theorem exists_released_partner : ∃ i, ∃ a ∈ C.release, f i ∈ fixedEdges a := by
  obtain ⟨i,hb⟩ := C.transversal_base h hs hp
  obtain ⟨e,he,hbase⟩ := not_disjoint_iff.mp hb
  obtain ⟨a,ha,hea⟩ := mem_biUnion.mp hbase
  have hfg : f i ∈ fixedEdges a := by
    rw [heq,mem_insert,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · obtain ⟨hg,hc⟩ := mem_filter.mp ha
      have hne : ({S} : PageGroup _) ≠ a := by rintro rfl; simp at hc
      exact False.elim (disjoint_left.mp (h.feasible.disjoint hs (mem_sdiff.mp hg).1 hne)
        (by simp) (fixed_subset a hea))
    · exact hea
    · exact False.elim (C.red_out h.feasible (hr i) (bases_subset _ hbase))
  refine ⟨i,a,?_,hfg⟩
  by_contra hn
  exact (mem_sdiff.mp (hf i)).2 (mem_biUnion.mpr ⟨a,mem_sdiff.mpr ⟨ha,hn⟩,hfg⟩)

include h hs hp hf hr heq ho hsub hout hd in
/-- Apart from a partner on a released base, there is at least one
further partner that is a book. -/
theorem two_non_single_partners :
    ∃ i j : S, i ≠ j ∧ ¬SinglePartner F S (p i) ∧ ¬SinglePartner F S (p j) ∧
      ∃ a ∈ C.release, f i ∈ fixedEdges a := by
  obtain ⟨i,a,ha,hfa⟩ := C.exists_released_partner h hs hp hf hr heq
  have hni := C.no_single_book h hs hr heq i (C.ordinary ha) (fixed_subset _ hfa)
  have hmore : ∃ j : S, i ≠ j ∧ ¬ SinglePartner F S (p j) := by
    by_contra! hnone
    obtain ⟨d,hcl,_⟩ := C.input _ ha
    exact C.no_base_two_singles h hs hp hf hr heq ho hsub hout i ha hfa hcl
      (hd i _ ha hfa _ hcl) (fun j hj => hnone j hj.symm)
  obtain ⟨j,hij,hj⟩ := hmore
  exact ⟨i,j,hij,hni,hj,a,ha,hfa⟩

include h hs hp hf hr heq ho hsub hout hd in
/-- At most one contact in the transversal has a single partner. -/
theorem unique_single_partner {i j : S} (hi : SinglePartner F S (p i))
    (hj : SinglePartner F S (p j)) : i = j := by
  obtain ⟨a,b,hab,ha,hb,_⟩ := C.two_non_single_partners h hs hp hf hr heq ho hsub hout hd
  by_contra hij
  have hai : a ≠ i := fun he => ha (he.symm ▸ hi)
  have haj : a ≠ j := fun he => ha (he.symm ▸ hj)
  have hbi : b ≠ i := fun he => hb (he.symm ▸ hi)
  have hbj : b ≠ j := fun he => hb (he.symm ▸ hj)
  have hcard : ({a,b,i,j} : Finset S).card = 4 := by
    simp [card_insert_of_notMem,hab,hai,haj,hbi,hbj,hij]
  have hh := card_le_univ ({a,b,i,j} : Finset S)
  rw [hcard,Fintype.card_coe,triangles_triple G _ ((h.feasible.valid _ hs).subset
    (mem_singleton_self S))] at hh
  omega

include h hs hp hf hr heq ho hsub hout hd in
/-- If every book partner is used on its base, two distinct contacts
use released bases. -/
theorem two_released_of_no_spoke
    (hns : ∀ i, ¬SinglePartner F S (p i) → ∀ a ∈ books (F \ C.B),
      f i ∈ support a → f i ∈ fixedEdges a) :
    ∃ i j : S, i ≠ j ∧ (∃ a ∈ C.release, f i ∈ fixedEdges a) ∧
      ∃ b ∈ C.release, f j ∈ fixedEdges b := by
  obtain ⟨i,j,hij,_,hj,hi⟩ := C.two_non_single_partners h hs hp hf hr heq ho hsub hout hd
  obtain ⟨b,hb,hfb⟩ := mem_biUnion.mp (mem_sdiff.mp (hf j)).1
  have hbook : b ∈ books (F \ C.B) := by
    refine mem_filter.mpr ⟨hb,?_⟩
    rcases h.feasible.valid b (mem_sdiff.mp hb).1 with ⟨U,hu,rfl⟩ | ⟨T,_,U,_,hne,_,rfl⟩
    · rw [support_singleton] at hfb
      have hne : U ≠ S := fun he => C.partner_outside_single h hs hp hr heq j (he ▸ hfb)
      exact False.elim (hj ⟨U,(mem_sdiff.mp hb).1,hne,
        not_disjoint_iff.mpr ⟨f j,by rw [heq]; simp,hfb⟩⟩)
    · exact card_pair hne
  have hbase := hns j hj b hbook hfb
  refine ⟨i,j,hij,hi,b,?_,hbase⟩
  by_contra hn
  exact (mem_sdiff.mp (hf j)).2 (mem_biUnion.mpr ⟨b,mem_sdiff.mpr ⟨hbook,hn⟩,hbase⟩)

include h hs hp hf hr heq ho hsub hout hd in
theorem two_distinct_sources
    (hns : ∀ i, ¬SinglePartner F S (p i) → ∀ a ∈ books (F \ C.B),
      f i ∈ support a → f i ∈ fixedEdges a) :
    ∃ i j : S, i ≠ j ∧ ∃ a ∈ C.release, ∃ b ∈ C.release, a ≠ b ∧
      f i ∈ fixedEdges a ∧ f j ∈ fixedEdges b := by
  obtain ⟨i,j,hij,⟨a,ha,hfa⟩,b,hb,hfb⟩ :=
    C.two_released_of_no_spoke h hs hp hf hr heq ho hsub hout hd hns
  refine ⟨i,j,hij,a,ha,b,hb,?_,hfa,hfb⟩
  rintro rfl
  obtain ⟨hgi,hgc⟩ := mem_filter.mp (C.ordinary ha)
  have hcard := (h.feasible.valid a (mem_sdiff.mp hgi).1).fixed_card (triangles_triple G)
  rw [ite_eq_left hgc] at hcard
  have hfe := card_le_one.mp (by omega : (fixedEdges a).card ≤ 1) _ hfa _ hfb
  have hdis := (C.transversal_packing h hs hp hf hr heq ho hsub hout).1.2
    (mem_image_of_mem p (mem_univ i)) (mem_image_of_mem p (mem_univ j))
    ((C.transversal_injective h hs hp hr heq).ne hij)
  exact disjoint_left.mp hdis (by rw [heq]; simp : f i ∈ p i) (by rw [heq,hfe]; simp)

end ColorPlan
end Tuza
