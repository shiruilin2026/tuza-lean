import Tuza.Residual

/-!
# Opposite spokes and double pages

We work with the entire residual family on a designated set of books.
The same geometric arguments apply if a spoke is already in the supplement.
-/

namespace Tuza
open Finset Sym2

variable {E : Type*} [DecidableEq E] {H : Finset (Finset E)} {F R : GroupFamily E}
  {t u : Finset E} {e f : E} {g : PageGroup E}

/-- The edges use opposite pages of a common book. The last condition
means that no page of that book can be retained while freeing both edges. -/
def Opposed (F : GroupFamily E) (e f : E) : Prop :=
  ∃ g ∈ F, e ∈ support g ∧ f ∈ support g ∧ ∀ v ∈ g, e ∈ v ∨ f ∈ v

theorem Opposed.symm (h : Opposed F e f) : Opposed F f e := by
  obtain ⟨g, hg, he, hf, hall⟩ := h
  exact ⟨g, hg, hf, he, fun v hv => (hall v hv).symm⟩

theorem Opposed.incompatible (h : Opposed F e f) (he : e ∈ t) (hf : f ∈ u) :
    ¬Avoidable F (t ∪ u) := by
  obtain ⟨g, hg, _, _, hall⟩ := h
  intro ha
  obtain ⟨v, hv, hd⟩ := ha g hg
  exact (hall v hv).elim (disjoint_left.mp hd (mem_union_left _ he))
    (disjoint_left.mp hd (mem_union_right _ hf))

theorem IsFeasible.owner (h : IsFeasible H F) {i : PageGroup E}
    (hg : g ∈ F) (hi : i ∈ F) (he : e ∈ support g) (he' : e ∈ support i) : g = i := by
  by_contra hn
  exact disjoint_left.mp (h.disjoint hg hi hn) he he'

theorem IsOptimal.same_book_edge (h : IsOptimal H F) (h3 : TripleSystem H)
    (ht : t ∈ residual H F R) (hg : g ∈ F) (he : e ∈ t) (hf : f ∈ t)
    (heg : e ∈ support g) (hfg : f ∈ support g) : e = f := by
  obtain ⟨htH, ha, _⟩ := mem_residual.mp ht
  have hc := (h.avoidable_structure h3 htH ha).1
  have hle := h.feasible.one_per_group (hc.trans (h3 _ htH).symm) hg
  exact card_le_one.mp hle e (mem_inter.mpr ⟨he, heg⟩) f (mem_inter.mpr ⟨hf, hfg⟩)

/-- Disjoint residual triangles using a common book have opposed spokes. -/
theorem IsOptimal.opposed_edges (h : IsOptimal H F) (h3 : TripleSystem H)
    (ht : t ∈ residual H F R) (hu : u ∈ residual H F R) (hd : Disjoint t u)
    (hshare : ¬Disjoint (touched F t) (touched F u)) :
    ∃ e ∈ t, ∃ f ∈ u, Opposed F e f := by
  obtain ⟨htH, hat, _⟩ := mem_residual.mp ht
  obtain ⟨huH, hau, _⟩ := mem_residual.mp hu
  have hbad := h.shared_book h3 htH hat huH hau hd hshare
  unfold Avoidable at hbad
  push Not at hbad
  obtain ⟨g, hg, hh⟩ := hbad
  obtain ⟨a, ha, hta⟩ := hat g hg
  obtain ⟨b, hb, hub⟩ := hau g hg
  obtain ⟨e, he, heb⟩ := not_disjoint_iff.mp (fun hte =>
    hh b hb (disjoint_union_left.mpr ⟨hte, hub⟩))
  obtain ⟨f, hf, hfa⟩ := not_disjoint_iff.mp (fun huf =>
    hh a ha (disjoint_union_left.mpr ⟨hta, huf⟩))
  have heg := subset_support hb heb
  have hfg := subset_support ha hfa
  refine ⟨e, he, f, hf, g, hg, heg, hfg, fun v hv => ?_⟩
  obtain ⟨i, hi, hiv⟩ := not_disjoint_iff.mp (hh v hv)
  rcases mem_union.mp hi with hit | hiu
  · exact .inl ((h.same_book_edge h3 ht hg hit he (subset_support hv hiv) heg) ▸ hiv)
  · exact .inr ((h.same_book_edge h3 hu hg hiu hf (subset_support hv hiv) hfg) ▸ hiv)

/-- A residual triangle through a spoke for which no opposite-page purchase
can replace the indicated edge. -/
def Necessary (T : Finset (Finset E)) (F : GroupFamily E) (t : Finset E) (e : E) : Prop :=
  ∃ u ∈ T, u ≠ t ∧ e ∈ u ∧ Avoidable F (t ∪ u)

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {L K : GroupFamily (Sym2 V)} {P Q : PageGroup (Sym2 V)}
  {x y a b c d r s w : V}

private theorem in_book (h : ValidGroup (triangles G) P) (hc : P.card = 2)
    (hx : OnGroup P x) (hy : OnGroup P y) (hxy : x ≠ y) (hnot : s(x,y) ∉ support P) :
    ∃ a b, P = {tri a b x, tri a b y} := by
  obtain ⟨a,b,c,d,rfl,hcd,_⟩ := h.shape hc
  have h₁ := on_pair.mp hx
  have h₂ := on_pair.mp hy
  rw [support_pair, mem_union, not_or] at hnot
  have h₃ := @edge_of_endpoints V _ a b c x y
  have h₄ := @edge_of_endpoints V _ a b d x y
  have he : (x = c ∧ y = d) ∨ (x = d ∧ y = c) := by grind only
  refine ⟨a,b,?_⟩
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact pair_comm _ _

/-- Four distinct vertices force the other two vertices to be the base. -/
theorem ValidGroup.tips (h : ValidGroup (triangles G) P) (hc : P.card = 2)
    (hxr : s(x,r) ∈ support P) (hys : s(y,s) ∈ support P)
    (hxy : x ≠ y) (hnot : s(x,y) ∉ support P)
    (hrx : r ≠ x) (hry : r ≠ y) (hsx : s ≠ x) (hsy : s ≠ y) (hrs : r ≠ s) :
    P = {tri r s x, tri r s y} := by
  obtain ⟨a,b,hp⟩ := in_book h hc ⟨_,hxr,by simp⟩ ⟨_,hys,by simp⟩ hxy hnot
  have hr := on_pair.mp (show OnGroup {tri a b x, tri a b y} r from
    hp ▸ (show OnGroup P r from ⟨_,hxr,by simp⟩))
  have hs := on_pair.mp (show OnGroup {tri a b x, tri a b y} s from
    hp ▸ (show OnGroup P s from ⟨_,hys,by simp⟩))
  have he : (r = a ∧ s = b) ∨ (r = b ∧ s = a) := by grind only
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hp
  · rw [hp, tri_swap s r x, tri_swap s r y]

/-- If one vertex is incident with an opposed pair of spokes, the second
spoke is uniquely determined by the first. -/
theorem IsFeasible.opposed_unique (h : IsFeasible (triangles G) L)
    (h₁ : Opposed L s(x,w) s(x,r)) (h₂ : Opposed L s(x,w) s(x,s))
    (hw : s(x,w) ∉ core L) (hr : s(x,r) ∉ core L) (hs : s(x,s) ∉ core L)
    (hxr : x ≠ r) (hxs : x ≠ s) : r = s := by
  obtain ⟨g, hg, hgw, hgr, hga⟩ := h₁
  obtain ⟨i, hi, hiw, _, hia⟩ := h₂
  obtain rfl := h.owner hg hi hgw hiw
  have hav : ∃ v ∈ g, s(x,w) ∉ v := by
    by_contra! hall
    exact hw (mem_biUnion.mpr ⟨g, hg, by simpa only [fixedEdges, mem_filter] using And.intro hgw hall⟩)
  obtain ⟨v, hv, hnv⟩ := hav
  have hrv := (hga v hv).resolve_left hnv
  have hsv := (hia v hv).resolve_left hnv
  have hrn : s(x,r) ∉ fixedEdges g := fun h' => hr (mem_biUnion.mpr ⟨g, hg, h'⟩)
  have hsn : s(x,s) ∉ fixedEdges g := fun h' => hs (mem_biUnion.mpr ⟨g, hg, h'⟩)
  have hcard : g.card = 2 := by
    rcases h.valid g hg with ⟨t,_,rfl⟩ | ⟨a,_,b,_,hne,_,rfl⟩
    · rw [support_singleton] at hgw
      exact False.elim (hnv ((mem_singleton.mp hv).symm ▸ hgw))
    · exact card_pair hne
  obtain ⟨a,b,c,d,rfl,hcd,hbase⟩ := (h.valid g hg).shape hcard
  rw [fixed_pair, hbase, mem_singleton, Sym2.eq_iff] at hrn hsn
  rw [support_pair, mem_union] at hgw
  rcases mem_insert.mp hv with hv | hv
  · subst v
    have hw' := endpoint_of_tri (hgw.resolve_left hnv) (by simp : x ∈ s(x,w))
    have hx := endpoint_of_tri hrv (by simp : x ∈ s(x,r))
    have hr' := endpoint_of_tri hrv (by simp : r ∈ s(x,r))
    have hs' := endpoint_of_tri hsv (by simp : s ∈ s(x,s))
    grind only
  · obtain rfl := mem_singleton.mp hv
    have hw' := endpoint_of_tri (hgw.resolve_right hnv) (by simp : x ∈ s(x,w))
    have hx := endpoint_of_tri hrv (by simp : x ∈ s(x,r))
    have hr' := endpoint_of_tri hrv (by simp : r ∈ s(x,r))
    have hs' := endpoint_of_tri hsv (by simp : s ∈ s(x,s))
    grind only

omit [Fintype V] in
theorem tri_edges (a b c : V) : tri a b c = {s(a,b), s(b,c), s(a,c)} := by
  unfold tri
  rw [Sym2.eq_swap (a := c) (b := a)]

private theorem avoid_second {g₁ g₂ : Finset (Sym2 V)} {t : Finset (Sym2 V)}
    (ht : t ∈ residual (triangles G) L K) (hg : {g₁,g₂} ∈ L) {e : Sym2 V}
    (he : e ∈ t) (he' : e ∈ g₁) : Disjoint t g₂ := by
  obtain ⟨v, hv, hd⟩ := (mem_residual.mp ht).2.1 _ hg
  rcases mem_insert.mp hv with rfl | h
  · exact False.elim (disjoint_left.mp hd he he')
  · exact mem_singleton.mp h ▸ hd

private theorem outside_page (h : IsOptimal (triangles G) L)
    (hp : {tri a b x, tri a b y} ∈ L)
    (ht : tri a x r ∈ residual (triangles G) L K) : r ≠ b := by
  rintro rfl
  have hd := tri_distinct (mem_residual.mp ht).1
  have he : s(a,x) = s(x,r) := h.same_book_edge (triangles_triple G) ht hp
    (by simp [tri]) (by simp [tri])
    (by simp [tri_edges]) (by simp [tri_edges, Sym2.eq_swap (a := x) (b := r)])
  rw [Sym2.eq_iff] at he
  grind only

set_option maxHeartbeats 450000 in
/-- Double-page alternatives. When two different third vertices occur
on its two spokes, either the outer edges form a second book or the two
edges at the old tip are opposed. -/
theorem IsOptimal.double_alternatives (h : IsOptimal (triangles G) L)
    (hp : {tri a b x, tri a b y} ∈ L)
    (ht : tri a x r ∈ residual (triangles G) L K)
    (hu : tri b x s ∈ residual (triangles G) L K) (hrs : r ≠ s) :
    ({tri r s a, tri r s b} ∈ L ∧ Opposed L s(a,r) s(b,s)) ∨
      Opposed L s(x,r) s(x,s) := by
  let P : PageGroup (Sym2 V) := {tri a b x, tri a b y}
  have hp' : P ∈ L := hp
  obtain ⟨hab,hbx,hxa⟩ := tri_distinct ((h.feasible.valid _ hp).subset
    (by simp : tri a b x ∈ _))
  obtain ⟨_,hxr,hra⟩ := tri_distinct (mem_residual.mp ht).1
  obtain ⟨_,hxs,hsb⟩ := tri_distinct (mem_residual.mp hu).1
  have hrb := outside_page h hp ht
  have hsa := outside_page (b := a) (y := y) h (by rw [tri_swap b a x, tri_swap b a y]; exact hp) hu
  have hax : s(a,x) ∈ support P := by simp [P,tri_edges]
  have hbx' : s(b,x) ∈ support P := by simp [P,tri_edges]
  have hab' : s(a,b) ∈ support P := by simp [P,tri_edges]
  have hd : Disjoint (tri a x r) (tri b x s) := by
    rw [disjoint_left]
    simp only [tri_edges, mem_insert, mem_singleton]
    intro e he he'
    rcases he with rfl | rfl | rfl <;> simp only [Sym2.eq_iff] at he' <;> grind only
  have hshare : ¬Disjoint (touched L (tri a x r)) (touched L (tri b x s)) :=
    not_disjoint_iff.mpr ⟨P,
      mem_filter.mpr ⟨hp', not_disjoint_iff.mpr ⟨_, by simp [tri], hax⟩⟩,
      mem_filter.mpr ⟨hp', not_disjoint_iff.mpr ⟨_, by simp [tri], hbx'⟩⟩⟩
  obtain ⟨e, he, f, hf, hop⟩ := h.opposed_edges (triangles_triple G) ht hu hd hshare
  obtain ⟨g, hg, heg, hfg, hall⟩ := hop
  have hne : g ≠ P := by
    rintro rfl
    have hda := avoid_second ht hp (by simp [tri] : s(a,x) ∈ _) (by simp [tri_edges])
    have hdb := avoid_second hu hp (by simp [tri] : s(b,x) ∈ _) (by simp [tri_edges])
    exact (hall (tri a b y) (by simp [P])).elim
      (disjoint_left.mp hda he) (disjoint_left.mp hdb hf)
  have hdis := h.feasible.disjoint hg hp' hne
  have haxn := disjoint_right.mp hdis hax
  have hbxn := disjoint_right.mp hdis hbx'
  have habn := disjoint_right.mp hdis hab'
  have hgc : g.card = 2 := (mem_filter.mp
    ((h.avoidable_structure (triangles_triple G) (mem_residual.mp ht).1
      (mem_residual.mp ht).2.1).2.1
      (mem_filter.mpr ⟨hg, not_disjoint_iff.mpr ⟨e, he, heg⟩⟩))).2
  have hv := h.feasible.valid _ hg
  simp only [tri_edges, mem_insert, mem_singleton] at he hf
  rcases he with rfl | rfl | rfl
  · contradiction
  · rcases hf with rfl | rfl | rfl
    · contradiction
    · exact Or.inr ⟨g,hg,heg,hfg,hall⟩
    · have hg' := hv.tips hgc hfg heg hbx hbxn hsb hxs.symm hrb hxr.symm hrs.symm
      have hxs' : s(x,s) ∈ support g := by rw [hg']; simp [tri_edges, Sym2.eq_swap (a := x) (b := s)]
      have := h.same_book_edge (triangles_triple G) hu hg
        (by simp [tri_edges]) (by simp [tri_edges]) hfg hxs'
      rw [Sym2.eq_iff] at this
      grind only
  · rcases hf with rfl | rfl | rfl
    · contradiction
    · have hg' := hv.tips hgc heg hfg hxa.symm haxn hra hxr.symm hsa hxs.symm hrs
      have hxr' : s(x,r) ∈ support g := by rw [hg']; simp [tri_edges, Sym2.eq_swap (a := x) (b := r)]
      have := h.same_book_edge (triangles_triple G) ht hg
        (by simp [tri_edges]) (by simp [tri_edges]) heg hxr'
      rw [Sym2.eq_iff] at this
      grind only
    · have hg' := hv.tips hgc heg hfg hab habn hra hrb hsa hsb hrs
      exact Or.inl ⟨hg' ▸ hg, g, hg, heg, hfg, hall⟩

end Tuza
