import Tuza.RepeatedData

/-!
# Repeated partners in a transversal (§3.1)

Drop the single and its at most two partner books. The three contact
triangles already score nine. With two distinct partners, the book used
only once can keep a page or be turned to its closing, retaining at least
three points after the cost at the target. The repeated book can therefore
be dropped entirely.
-/

namespace Tuza
open Finset Sym2

section Exchange

variable {E : Type*} [DecidableEq E] {M : Finset (Finset E)} {H R L : GroupFamily E}
    {X : Finset E}

/-- In a local exchange, extra edges that the remaining groups can avoid
cost at most one point per touched group. -/
theorem IsOptimal.exchange_avoidable (h : IsOptimal M H) (h3 : TripleSystem M)
    (hR : R ⊆ H) (hL : IsFeasible M L) (ha : Avoidable (H \ R) X)
    (he : ∀ e ∈ occupied L, e ∈ occupied (H \ R) → e ∈ X) :
    score L ≤ score R + X.card := by
  let A := touched (H \ R) X
  have has : A ⊆ H \ R := filter_subset _ _
  have har : A ⊆ H := Subset.trans has sdiff_subset
  have ha' : Avoidable A X := fun g hg => ha g (has hg)
  have hsize : A.card ≤ X.card :=
    ((h.feasible.mono (show H \ R ⊆ H from sdiff_subset)).card_touched X).trans
      (card_le_card inter_subset_left)
  obtain ⟨Q,hQ,hc,hsel⟩ := (h.feasible.mono har).select_pages h3 (Disjoint X) ha'
  have hsat : Disjoint (occupied L) (occupied (allSingles Q)) := by
    rw [occupied_allSingles]
    refine (disjoint_biUnion_right _ _ _).mpr fun t ht => disjoint_left.mpr ?_
    intro e heL het
    exact disjoint_left.mp (hsel _ ht).1 (he _ heL (occupied_mono has ((hsel _ ht).2 het))) het
  have hsub := union_subset hR har
  have hrest : Disjoint (occupied L) (occupied (H \ (R ∪ A))) := by
    have eq : H \ (R ∪ A) = (H \ R) \ A := by
      ext i
      simp only [mem_sdiff,mem_union]
      tauto
    rw [eq]
    refine disjoint_left.mpr fun e heL her => ?_
    exact disjoint_left.mp (disjoint_untouched (H \ R) X)
      (he _ heL (occupied_mono sdiff_subset her)) her
  have hsQ : occupied (allSingles Q) ⊆ occupied (R ∪ A) := by
    rw [occupied_allSingles]
    exact biUnion_subset.mpr fun t ht =>
      Subset.trans (hsel t ht).2 (occupied_mono subset_union_right)
  have hd : Disjoint (occupied (L ∪ allSingles Q)) (occupied (H \ (R ∪ A))) := by
    rw [occupied_union]
    exact disjoint_union_left.mpr ⟨hrest,(h.feasible.disjoint_parts hsub).mono_left hsQ⟩
  have hm := (h.exchange h3 hsub (hL.union hQ.feasible hsat) hd).1
  have hdis : Disjoint R A := disjoint_sdiff_self_right.mono_right has
  rw [score_union (hL.disjoint_of_occupied h3 hsat),score_allSingles,hc,score_union hdis] at hm
  have hbooks : (books A).card ≤ A.card := card_filter_le _ _
  have hs : score A ≤ 3 * A.card + X.card := by unfold score; omega
  omega

theorem IsFeasible.avoid_noncore (h : IsFeasible M H) {d : E} (hd : d ∉ core H) :
    Avoidable H {d} := by
  intro g hg
  by_contra! hn
  have hall (t) (ht : t ∈ g) : d ∈ t := by simpa using hn t ht
  obtain ⟨t,ht⟩ := (h.valid _ hg).nonempty
  exact hd (mem_biUnion.mpr ⟨g,hg,mem_fixed_iff.mpr ⟨subset_support ht (hall t ht),hall⟩⟩)

end Exchange

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F H : GroupFamily (Sym2 V)} {S T U : Finset (Sym2 V)}
  {A : PageGroup (Sym2 V)} {b d e f : Sym2 V}

private theorem edges_meet (ht : T ∈ triangles G) (he : e ∈ T) (hf : f ∈ T) :
    ∃ x ∈ e, x ∈ f := by
  obtain ⟨a,b,c,_,_,_,rfl⟩ := (mem_triangles G).mp ht
  simp only [tri,mem_insert,mem_singleton] at he hf
  rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl <;>
    first | (refine ⟨a,?_,?_⟩ <;> simp; done)
          | (refine ⟨b,?_,?_⟩ <;> simp; done)
          | (refine ⟨c,?_,?_⟩ <;> simp)

theorem ValidGroup.base_to_closing (h : ValidGroup (triangles G) A)
    (hc : A.card = 2) (hb : b ∈ fixedEdges A) (hd : d ∈ closings G A)
    {x y : V} (hx : x ∈ b) (hy : y ∈ d) : x ≠ y ∧ s(x,y) ∈ support A := by
  obtain ⟨u,v,w,z,rfl,_,hfix⟩ := h.shape hc
  rw [fixed_pair,hfix,mem_singleton] at hb
  subst b
  have heq := mem_singleton.mp (closing_subset G u v w z hd)
  subst d
  obtain ⟨_,hvw,hwu⟩ := tri_distinct (h.subset (by simp : tri u v w ∈ _))
  obtain ⟨_,hvz,hzu⟩ := tri_distinct (h.subset (by simp : tri u v z ∈ _))
  rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl <;>
    simp only [support_pair,mem_union,tri,mem_insert,mem_singleton,Sym2.eq_iff] <;> grind only

/-- The closing of a base partner misses every triangle touching a
demand of S. Its endpoints cannot belong to S, since otherwise a spoke
of the partner would lie on S. -/
theorem ValidGroup.closing_misses (h : ValidGroup (triangles G) A)
    (hc : A.card = 2) (hb : b ∈ fixedEdges A) (hd : d ∈ closings G A)
    (hs : S ∈ triangles G) (hdis : Disjoint S (support A))
    (ht : T ∈ triangles G) (hbt : b ∈ T) (he : e ∈ S) (het : e ∈ T)
    (hu : U ∈ triangles G) (hf : f ∈ S) (hfu : f ∈ U) : d ∉ U := by
  intro hdu
  obtain ⟨x,hx,hxe⟩ := edges_meet ht hbt het
  obtain ⟨y,hy,hyf⟩ := edges_meet hu hdu hfu
  obtain ⟨hne,hxy⟩ := h.base_to_closing hc hb hd hx hy
  obtain ⟨a,b,c,_,_,_,rfl⟩ := (mem_triangles G).mp hs
  exact disjoint_left.mp hdis (edge_of_endpoints (endpoint_of_tri he hxe)
    (endpoint_of_tri hf hyf) hne) hxy

namespace ColorPlan

variable (C : ColorPlan G F) (h : IsOptimal (triangles G) F) (hs : {S} ∈ F)
  {p : S → Finset (Sym2 V)} {k f r : S → Sym2 V} {g : S → PageGroup (Sym2 V)}
  (hp : C.Transversal S p k) (hf : ∀ i, f i ∈ C.blue) (hr : ∀ i, C.Red (r i))
  (heq : ∀ i, p i = {i.val,f i,r i}) (hg : ∀ i, g i ∈ books (F \ C.B))
  (hfg : ∀ i, f i ∈ support (g i))
  (ho : IsOptimal (triangles G) H) (hsub : F \ C.B ⊆ H)
  (hout : ∀ i, r i ∉ occupied H)
  (hd : ∀ i, ∀ a ∈ C.release, f i ∈ fixedEdges a → ∀ d ∈ closings G a, d ∉ core H)

include h hs hp hf hr heq hg hfg ho hd in
/-- A partner used just once retains three points or more after the
additional purchase at its target. -/
theorem partner_keep (i : S) :
    ∃ (A : PageGroup (Sym2 V)) (X : Finset (Sym2 V)),
      ValidGroup (triangles G) A ∧ 3 + X.card ≤ score {A} ∧ Avoidable H X ∧
      support A ⊆ X ∪ support (g i) ∧ Disjoint (support A) (p i) ∧
      ∀ j, Disjoint X (p j) := by
  obtain ⟨hgi,hc⟩ := mem_filter.mp (hg i)
  have hgiF := (mem_sdiff.mp hgi).1
  have hv := h.feasible.valid _ hgiF
  have ht := (hp.2 i).1
  have hfi : f i ∈ p i := by rw [heq]; simp
  have hinter := C.red_inter h.feasible ht (by rw [heq]; simp) (hr i) hgi
  by_cases hb : f i ∈ fixedEdges (g i)
  · have hrel : g i ∈ C.release := by
      by_contra hn
      exact (mem_sdiff.mp (hf i)).2
        (mem_biUnion.mpr ⟨g i,mem_sdiff.mpr ⟨hg i,hn⟩,hb⟩)
    obtain ⟨d,hcl,_⟩ := C.input _ hrel
    have hne : ({S} : PageGroup _) ≠ g i := by
      intro he
      rw [← he,card_singleton] at hc
      contradiction
    have hds : Disjoint S (support (g i)) := by
      simpa using (show Disjoint (support {S}) (support (g i)) from
        h.feasible.disjoint hs hgiF hne)
    have hS := (h.feasible.valid _ hs).subset (mem_singleton_self S)
    have hmiss (j : S) : d ∉ p j :=
      hv.closing_misses hc hb hcl hS hds ht hfi i.property (by rw [heq]; simp)
        (hp.2 j).1 j.property (by rw [heq]; simp)
    have hi : i.val ∈ p i := by rw [heq]; simp
    have hno : i.val ∉ insert d (support (g i)) := by
      intro hm
      exact (mem_insert.mp hm).elim (fun he => hmiss i (he ▸ hi))
        (disjoint_left.mp hds i.property)
    obtain ⟨A,hA,hcA,hsA,hdA⟩ := hv.orient_away hc hcl ht hi hno
    exact ⟨A,{d},hA,by simp [score_unit,hcA],
      ho.feasible.avoid_noncore (hd i _ hrel hb d hcl),by simpa using hsA,hdA,
      fun j => disjoint_singleton_left.mpr (hmiss j)⟩
  · have hn : ¬∀ t ∈ g i, f i ∈ t := fun hall => hb (mem_fixed_iff.mpr ⟨hfg i,hall⟩)
    push Not at hn
    obtain ⟨t,htg,hn⟩ := hn
    have hdt : Disjoint t (p i) := by
      refine disjoint_left.mpr fun e het hei => ?_
      have hfe := card_le_one.mp hinter _ (mem_inter.mpr ⟨hei,subset_support htg het⟩) _
        (mem_inter.mpr ⟨hfi,hfg i⟩)
      exact hn (hfe ▸ het)
    refine ⟨{t},∅,Or.inl ⟨t,hv.subset htg,rfl⟩,by simp [score_single],?_,
      by simpa using subset_support htg,by simpa using hdt,fun _ => by simp⟩
    intro a ha
    obtain ⟨u,hu⟩ := (ho.feasible.valid _ ha).nonempty
    exact ⟨u,hu,by simp⟩

include h hs hp hf hr heq hg hfg ho hsub hout hd in
/-- If the red edges are free and each requested closing is outside the
new core, the three book partners of a transversal must be distinct. -/
theorem partners_injective (hpack : IsPacking (triangles G) (univ.image p)) :
    Function.Injective g := by
  intro i j hij
  by_contra hne
  have h3 := triangles_triple G
  have hS := h3 _ ((h.feasible.valid _ hs).subset (mem_singleton_self S))
  have hcard : (univ : Finset S).card = 3 := by rw [card_univ,Fintype.card_coe,hS]
  have hns : ¬ (univ : Finset S) ⊆ {i,j} := by
    intro hh
    have := (card_le_card hh).trans card_le_two
    omega
  obtain ⟨l,_,hl⟩ := not_subset.mp hns
  simp only [mem_insert,mem_singleton,not_or] at hl
  have hall : ({l,i,j} : Finset S) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    simp [card_insert_of_notMem,hne,hl.1,hl.2,hS]
  have cases (x : S) : x = l ∨ g x = g i := by
    have hx : x ∈ ({l,i,j} : Finset S) := by rw [hall]; exact mem_univ _
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
    · exact .inr hij.symm
  have hsH := hsub (C.single_ordinary hs)
  have hgH (x) := hsub (mem_filter.mp (hg x)).1
  have hsne (x) : ({S} : PageGroup _) ≠ g x := by
    intro he
    have hc := (mem_filter.mp (hg x)).2
    rw [← he,card_singleton] at hc
    contradiction
  let R : GroupFamily (Sym2 V) := {{S},g i,g l}
  let P := univ.image p
  have hR : R ⊆ H := insert_subset hsH (insert_subset (hgH i) (singleton_subset_iff.mpr (hgH l)))
  have hscore : score R = 3 + score {g i,g l} := by
    have hdg : Disjoint ({{S}} : GroupFamily _) {g i,g l} := by
      simp [hsne]
    simpa only [score_single,singleton_union,R] using score_union hdg
  have hP : P.card = 3 := by
    rw [show P = univ.image p from rfl,
      card_image_of_injective _ (C.transversal_injective h hs hp hr heq),hcard]
  have hocc : Disjoint (occupied (allSingles P)) (occupied (H \ R)) := by
    rw [occupied_allSingles]
    have hdR := ho.feasible.disjoint_parts hR
    refine (disjoint_biUnion_left _ _ _).mpr ?_
    intro t ht
    obtain ⟨x,_,rfl⟩ := mem_image.mp ht
    have hx : g x ∈ R := by
      rcases cases x with rfl|he
      · simp [R]
      · simp [R,he]
    have he : x.val ∈ occupied R := IsFeasible.single_sub (by simp [R]) x.property
    have hfx := support_subset_occupied hx (hfg x)
    refine disjoint_left.mpr fun e hem heo => ?_
    change e ∈ p x at hem
    rw [heq,mem_insert,mem_insert,mem_singleton] at hem
    rcases hem with rfl|rfl|rfl
    · exact disjoint_left.mp hdR he heo
    · exact disjoint_left.mp hdR hfx heo
    · exact hout x (in_old_support heo)
  by_cases hli : g l = g i
  · have hm := (ho.exchange h3 hR hpack.feasible hocc).1
    rw [score_allSingles,hP,hscore,hli,insert_eq_of_mem (mem_singleton_self _),score_unit] at hm
    split at hm <;> omega
  obtain ⟨A,X,hA,hscoreA,havoid,hAs,hAd,hX⟩ :=
    C.partner_keep h hs hp hf hr heq hg hfg ho hd l
  have hpart (x) (hx : g x = g i) : Disjoint (support (g l)) (p x) := by
    have hdS := ho.feasible.disjoint (hgH l) hsH (hsne l).symm
    have hdx := ho.feasible.disjoint (hgH l) (hgH x) (by rwa [hx])
    refine disjoint_left.mpr fun e he het => ?_
    rw [heq,mem_insert,mem_insert,mem_singleton] at het
    rcases het with rfl|rfl|rfl
    · exact disjoint_left.mp hdS he (by simp)
    · exact disjoint_left.mp hdx he (hfg x)
    · exact hout x (support_subset_occupied (hgH l) he)
  have hdis : Disjoint (occupied {A}) (occupied (allSingles P)) := by
    rw [occupied_singleton,occupied_allSingles]
    refine (disjoint_biUnion_right _ _ _).mpr ?_
    intro t ht
    obtain ⟨x,_,rfl⟩ := mem_image.mp ht
    rcases cases x with rfl|hx
    · exact hAd
    · exact (disjoint_union_left.mpr ⟨hX x,hpart x hx⟩).mono_left hAs
  have hval := hA.feasible.union hpack.feasible hdis
  have he (e) (heL : e ∈ occupied ({A} ∪ allSingles P)) (heH : e ∈ occupied (H \ R)) :
      e ∈ X := by
    rw [occupied_union,occupied_singleton,mem_union] at heL
    have heA := heL.resolve_right (fun hh => disjoint_left.mp hocc hh heH)
    exact (mem_union.mp (hAs heA)).resolve_right (fun heg =>
      disjoint_left.mp (ho.feasible.disjoint_parts hR)
        (support_subset_occupied (by simp [R] : g l ∈ R) heg) heH)
  have hm := ho.exchange_avoidable h3 hR hval (fun a ha =>
    havoid a (mem_sdiff.mp ha).1) he
  rw [score_union (hA.feasible.disjoint_of_occupied h3 hdis),score_allSingles,hP,hscore] at hm
  have hle : score {g i,g l} ≤ 8 := by
    have ht : (books {g i,g l}).card ≤ 2 := (card_filter_le _ _).trans card_le_two
    unfold score
    have := (card_le_two (a := g i) (b := g l))
    omega
  omega

include h hs hp hf hr heq ho hsub hout hd in
/-- The repeated-partner alternatives are excluded without selecting
the partner map in advance or assuming the contacts form a packing. -/
theorem distinct_book_partners (hn : ∀ i, ¬ SinglePartner F S (p i)) :
    ∃ g : S → PageGroup (Sym2 V), (∀ i, g i ∈ books (F \ C.B)) ∧
      (∀ i, f i ∈ support (g i)) ∧ Function.Injective g := by
  obtain ⟨a,ha,hfa⟩ := C.book_partners h hs hp hf hr heq hn
  have hpack := (C.transversal_packing h hs hp hf hr heq ho hsub hout).1
  exact ⟨a,ha,hfa,C.partners_injective h hs hp hf hr heq ha hfa ho hsub hout hd hpack⟩

end ColorPlan
end Tuza
