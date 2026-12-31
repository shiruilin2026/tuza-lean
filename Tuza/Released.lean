import Tuza.Exterior
import Tuza.DoublePages

/-! # Released bases and the external triangle lemma (§2) -/

namespace Tuza
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F B : GroupFamily (Sym2 V)} {g i : PageGroup (Sym2 V)}
  {T U : Finset (Sym2 V)} {e d r : Sym2 V}
  {extra : PageGroup (Sym2 V) → Sym2 V}

/-- Blocks, released ordinary bases and red block edges. A released base has
a closing outside the fixed edges of the groups that are not blocks, so its
input is either an ordinary spoke or a block edge. -/
structure ColorPlan (G : SimpleGraph V) (F : GroupFamily (Sym2 V)) where
  B : GroupFamily (Sym2 V)
  extra : PageGroup (Sym2 V) → Sym2 V
  sub : B ⊆ books F
  closes : ∀ i ∈ B, extra i ∈ closings G i ∧ extra i ∉ occupied F
  injective : Set.InjOn extra ↑B
  covers : B.image extra = supplement G F \ occupied F
  release : GroupFamily (Sym2 V)
  ordinary : release ⊆ books (F \ B)
  input : ∀ g ∈ release, ∃ d ∈ closings G g, d ∉ core (F \ B)
  marks : Finset (Sym2 V)
  inBlock : ∀ e ∈ marks, ∃ i ∈ B, e ∈ insert (extra i) (support i)
  noInput : ∀ g ∈ books (F \ B), Disjoint marks (closings G g)

namespace ColorPlan
variable (C : ColorPlan G F)

def compulsory : Finset (Sym2 V) := (books (F \ C.B) \ C.release).biUnion fixedEdges
def blue : Finset (Sym2 V) := occupied (F \ C.B) \ C.compulsory
def Red (e : Sym2 V) : Prop := e ∉ extended G F ∨ e ∈ C.marks
def Nonface (T : Finset (Sym2 V)) : Prop :=
  ∀ g ∈ C.B, ¬T ⊆ insert (C.extra g) (support g)

def Contact (T : Finset (Sym2 V)) : Prop :=
  ∃ r ∈ T, C.Red r ∧ ∃ e ∈ C.blue, ∃ f ∈ C.blue, T = {e,f,r} ∧
    ∃ g ∈ F \ C.B, ∃ i ∈ F \ C.B, g ≠ i ∧ e ∈ support g ∧ f ∈ support i

theorem rest_disjoint (h : IsFeasible (triangles G) F)
    (hg : g ∈ F \ C.B) (hi : i ∈ C.B) :
    Disjoint (support g) (insert (C.extra i) (support i)) := by
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hg
  exact disjoint_insert_right.mpr ⟨fun he => (C.closes _ hi).2 (support_subset_occupied hm he),
    h.disjoint hm (mem_filter.mp (C.sub hi)).1 (fun he => hn (he ▸ hi))⟩

theorem red_out (h : IsFeasible (triangles G) F) (hr : C.Red r) :
    r ∉ occupied (F \ C.B) := by
  intro hm
  rcases hr with hr | hr
  · exact hr (mem_union_left _ (in_old_support hm))
  obtain ⟨g,hg,hgr⟩ := mem_biUnion.mp hm
  obtain ⟨i,hi,hir⟩ := C.inBlock _ hr
  exact disjoint_left.mp (C.rest_disjoint h hg hi) hgr hir

theorem red_inter (h : IsFeasible (triangles G) F)
    (ht : T ∈ triangles G) (hr : r ∈ T) (hred : C.Red r)
    (hg : g ∈ F \ C.B) : (T ∩ support g).card ≤ 1 := by
  have hrn : r ∉ support g := fun he => C.red_out h hred (support_subset_occupied hg he)
  by_contra! hlt
  have hh {x} (hx : x ∈ r) := endpoints_of_two ht hlt hr hx
  by_cases hc : g.card = 2
  · have hclose := mem_closings.mpr ⟨triangle_subset_edges G ht hr,hrn,fun _ hx => hh hx⟩
    rcases hred with hro | hm
    · have hcore : r ∉ core F := fun he => hro (mem_union_left _ (core_subset F he))
      exact hro (mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr
        ⟨g,mem_filter.mpr ⟨(mem_sdiff.mp hg).1,hc⟩,hclose⟩,hcore⟩))
    · exact disjoint_left.mp (C.noInput _ (mem_filter.mpr ⟨hg,hc⟩)) hm hclose
  rcases h.valid g (mem_sdiff.mp hg).1 with ⟨u,hu,rfl⟩ | ⟨u,_,v,_,hne,_,rfl⟩
  · obtain ⟨a,b,c,_,_,_,rfl⟩ := (mem_triangles G).mp hu
    induction r using Sym2.ind with | h x y =>
    have hne := (show G.Adj x y from triangle_subset_edges G ht hr).ne
    have hm (z) (hz : z ∈ s(x,y)) : z = a ∨ z = b ∨ z = c := by
      obtain ⟨d,hd,hz'⟩ := hh hz
      rw [support_singleton] at hd
      exact endpoint_of_tri hd hz'
    rw [support_singleton] at hrn
    exact hrn (edge_of_endpoints (hm x (by simp)) (hm y (by simp)) hne)
  · exact hc (card_pair hne)

end ColorPlan

/-- If a triangle meets just one old edge, a distinct triangle that uses
only the same group and one additional edge forces that edge into the core. -/
theorem IsOptimal.forced_input (h : IsOptimal (triangles G) F)
    (ht : T ∈ triangles G) (hu : U ∈ triangles G) (hg : g ∈ F)
    (htg : T ∩ occupied F ⊆ support g) (hus : U ⊆ insert d (support g))
    (hd : Disjoint T U) : d ∈ core F := by
  by_contra hdnc
  let R := touched F {d}
  let A := R.erase g
  let J := insert g A
  have h3 := triangles_triple G
  have ha : A ⊆ F := Subset.trans (erase_subset _ _) (filter_subset _ _)
  have hj : J ⊆ F := insert_subset hg ha
  have hsize : A.card ≤ 1 := by
    apply (card_le_card (erase_subset _ _)).trans
    exact (h.feasible.card_touched {d}).trans
      ((card_le_card inter_subset_left).trans (card_singleton _).le)
  have hjc : J.card = A.card + 1 := card_insert_of_notMem (notMem_erase _ _)
  have havoid : Avoidable A {d} := by
    intro i hi
    by_contra! hall
    obtain ⟨w,hw⟩ := (h.feasible.valid _ (ha hi)).nonempty
    have hmem (v) (hv : v ∈ i) : d ∈ v := by
      obtain ⟨a,hax,hav⟩ := not_disjoint_iff.mp (hall _ hv)
      exact mem_singleton.mp hax ▸ hav
    apply hdnc
    exact mem_biUnion.mpr ⟨i,ha hi,mem_fixed_iff.mpr
      ⟨subset_support hw (hmem w hw),hmem⟩⟩
  obtain ⟨P,hp,hc,hsel⟩ := (h.feasible.mono ha).select_pages h3 (Disjoint {d}) havoid
  have hrest : Disjoint T (occupied (F \ {g})) := by
    refine disjoint_left.mpr fun e he he' => ?_
    exact disjoint_left.mp (h.feasible.disjoint_rest hg)
      (htg (mem_inter.mpr ⟨he,in_old_support he'⟩)) he'
  have hat : A ⊆ F \ {g} := fun a hi =>
    mem_sdiff.mpr ⟨ha hi,fun hm => (mem_erase.mp hi).1 (mem_singleton.mp hm)⟩
  have hpU (v) (hv : v ∈ P) : Disjoint U v := by
    have hvs := Subset.trans (hsel _ hv).2 (occupied_mono hat)
    exact (disjoint_insert_left.mpr ⟨disjoint_left.mp (hsel _ hv).1 (mem_singleton_self _),
      (h.feasible.disjoint_rest hg).mono_right hvs⟩).mono_left hus
  have hpT (v) (hv : v ∈ P) : Disjoint T v :=
    hrest.mono_right (Subset.trans (hsel _ hv).2 (occupied_mono hat))
  have hp' : IsPacking (triangles G) (insert T (insert U P)) := by
    refine (hp.insert hu hpU).insert ht fun v hv => ?_
    rcases mem_insert.mp hv with rfl | hv
    · exact hd
    · exact hpT v hv
  have huP : U ∉ P := by
    intro hm
    obtain ⟨a,ha⟩ := h3.ne hu
    exact disjoint_left.mp (hpU _ hm) ha ha
  have htP : T ∉ insert U P := by
    intro hm
    obtain ⟨a,ha⟩ := h3.ne ht
    rcases mem_insert.mp hm with he | hm
    · exact disjoint_left.mp hd ha (he ▸ ha)
    · exact disjoint_left.mp (hpT _ hm) ha ha
  have hsub : F \ J ⊆ F \ {g} := by
    intro i hi
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,fun hm => (mem_sdiff.mp hi).2
      (mem_insert.mpr (.inl (mem_singleton.mp hm)))⟩
  have hdu : d ∉ occupied (F \ J) := by
    intro hm
    obtain ⟨i,hi,hdi⟩ := mem_biUnion.mp hm
    have hir : i ∈ R := mem_filter.mpr ⟨(mem_sdiff.mp hi).1,
      not_disjoint_iff.mpr ⟨d,mem_singleton_self _,hdi⟩⟩
    apply (mem_sdiff.mp hi).2
    by_cases he : i = g
    · exact mem_insert.mpr (.inl he)
    · exact mem_insert.mpr (.inr (mem_erase.mpr ⟨he,hir⟩))
  have hdnew : Disjoint (occupied (allSingles (insert T (insert U P)))) (occupied (F \ J)) := by
    rw [occupied_allSingles,biUnion_insert,biUnion_insert]
    have hs := h.feasible.disjoint_parts hj
    refine disjoint_union_left.mpr ⟨hrest.mono_right (occupied_mono hsub),
      disjoint_union_left.mpr ⟨?_,?_⟩⟩
    · exact (disjoint_insert_left.mpr ⟨hdu,hs.mono_left
        (support_subset_occupied (mem_insert_self _ _))⟩).mono_left hus
    · exact (disjoint_biUnion_left _ _ _).mpr fun v hv => hs.mono_left
        (Subset.trans (hsel _ hv).2 (occupied_mono (subset_insert _ _)))
  have hh := (h.exchange h3 hj hp'.feasible hdnew).1
  rw [score_allSingles,card_insert_of_notMem htP,card_insert_of_notMem huP,hc,score] at hh
  have hb : (books J).card ≤ J.card := card_filter_le _ _
  omega

namespace ColorPlan
variable (C : ColorPlan G F)

/-- Replace every block by a book supported there and avoiding the prescribed edges. -/
theorem orient (h : IsOptimal (triangles G) F) (X : Finset (Sym2 V))
    (hlocal : ∀ i ∈ C.B, ∃ j, ValidGroup (triangles G) j ∧ j.card = 2 ∧
      support j ⊆ insert (C.extra i) (support i) ∧ Disjoint (support j) X) :
    ∃ F', IsOptimal (triangles G) F' ∧ F \ C.B ⊆ F' ∧
      (∀ e ∈ X, e ∈ occupied F' → e ∈ occupied (F \ C.B)) ∧
      (∀ e ∈ X, e ∈ core F' → e ∈ core (F \ C.B)) := by
  let B := C.B
  let extra := C.extra
  have hB : B ⊆ books F := C.sub
  have hex : ∀ i ∈ B, extra i ∈ closings G i ∧ extra i ∉ occupied F := C.closes
  have hs : B ⊆ F := Subset.trans hB (filter_subset _ _)
  have h3 := triangles_triple G
  have hpair := h.feasible.blocks_disjoint hB hex C.injective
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
    · exact (h.feasible.disjoint_parts hs).mono_left (support_subset_occupied hg)
  have hb : books B = B := filter_eq_self.mpr fun _ hg => (mem_filter.mp (hB hg)).2
  have hb' : books (B.image f) = B.image f := by
    refine filter_eq_self.mpr fun i hi => ?_
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hi
    exact (hf g hg).2.1
  have hc := card_image_of_injOn hfij
  have hscore : score (B.image f) = score B := by
    rw [score, score, hb', hb, hc]
  have hopt := h.exchange_optimal h3 hs hnew hdrest hscore hc
  have hback {i e} (hi : i ∈ B.image f ∪ (F \ B)) (he : e ∈ X) (hei : e ∈ support i) :
      i ∈ F \ B := by
    rcases mem_union.mp hi with hi | hi
    · obtain ⟨g,hg,rfl⟩ := mem_image.mp hi
      exact False.elim (disjoint_left.mp (hf g hg).2.2.2 hei he)
    · exact hi
  refine ⟨_,hopt,subset_union_right,?_,?_⟩
  · intro e he hm
    obtain ⟨i,hi,hei⟩ := mem_biUnion.mp hm
    exact mem_biUnion.mpr ⟨i,hback hi he hei,hei⟩
  · intro e he hm
    obtain ⟨i,hi,hei⟩ := mem_biUnion.mp hm
    exact mem_biUnion.mpr ⟨i,hback hi he (fixed_subset _ hei),hei⟩

theorem orient_nonface (h : IsOptimal (triangles G) F)
    (ht : T ∈ triangles G) (hn : C.Nonface T) :
    ∃ F', IsOptimal (triangles G) F' ∧ F \ C.B ⊆ F' ∧
      (∀ e ∈ T, e ∈ occupied F' → e ∈ occupied (F \ C.B)) ∧
      (∀ e ∈ T, e ∈ core F' → e ∈ core (F \ C.B)) := by
  refine C.orient h T fun i hi => ?_
  obtain ⟨e,he,he'⟩ := not_subset.mp (hn i hi)
  have hmem := mem_filter.mp (C.sub hi)
  exact (h.feasible.valid i hmem.1).orient_away hmem.2 (C.closes i hi).1 ht he he'

end ColorPlan

theorem ValidGroup.block_contains (h : ValidGroup (triangles G) i) (hc : i.card = 2)
    {k : Sym2 V} (hk : k ∈ closings G i) {a x : V}
    (ha : OnGroup i a) (hx : OnGroup i x) (hadj : s(a,x) ∈ G.edgeSet) :
    s(a,x) ∈ insert k (support i) := by
  by_cases hmem : s(a,x) ∈ support i
  · exact mem_insert_of_mem hmem
  have he : s(a,x) ∈ closings G i := by
    refine mem_closings.mpr ⟨hadj,hmem,?_⟩
    intro z hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact ha
    · exact hx
  exact mem_insert.mpr (.inl (card_le_one.mp (h.closings_card hc) _ he _ hk))

theorem block_endpoint {k : Sym2 V} (hk : k ∈ closings G i)
    (he : e ∈ insert k (support i)) {a : V} (ha : a ∈ e) : OnGroup i a := by
  rcases mem_insert.mp he with rfl | hm
  · exact (mem_closings.mp hk).2.2 _ ha
  · exact ⟨_,hm,ha⟩

theorem ValidGroup.source_face (h : ValidGroup (triangles G) g) (hc : g.card = 2)
    (he : e ∈ fixedEdges g) (hd : d ∈ closings G g)
    (ht : T ∈ triangles G) (hT : T ∩ support g = {e}) :
    ∃ U ∈ triangles G, d ∈ U ∧ U ⊆ insert d (support g) ∧ Disjoint T U ∧
      ∃ f ∈ U, f ∈ support g := by
  obtain ⟨a,b,x,y,rfl,rfl,hU,_⟩ := h.block_faces hc hd
  have ha := h.subset (by simp : tri a b x ∈ _)
  have hb := h.subset (by simp : tri a b y ∈ _)
  obtain ⟨_,hbx,hxa⟩ := tri_distinct ha
  obtain ⟨_,hby,hya⟩ := tri_distinct hb
  have hbase : e = s(a,b) := by
    have hm := h.fixed_card (triangles_triple G)
    rw [ite_eq_left hc] at hm
    exact card_le_one.mp (by omega : (fixedEdges {tri a b x,tri a b y}).card ≤ 1)
      _ he _ (by rw [fixed_pair]; simp [tri])
  subst e
  have hmem : s(a,b) ∈ T := (mem_inter.mp (show s(a,b) ∈ T ∩ support {tri a b x,tri a b y}
    by rw [hT]; simp)).1
  have hs : tri x y a ⊆ insert s(x,y) (support {tri a b x,tri a b y}) := by
    rw [support_pair]
    exact insert_subset (mem_insert_self _ _) (insert_subset (by simp [tri])
      (singleton_subset_iff.mpr (by rw [Sym2.eq_swap]; simp [tri])))
  refine ⟨_,hU,by simp [tri],hs,?_,s(y,a),by simp [tri],by simp [tri]⟩
  obtain ⟨l,m,n,_,_,_,rfl⟩ := (mem_triangles G).mp ht
  obtain ⟨z,hz⟩ := page_form hmem
  have hn : s(x,y) ∉ tri l m n := by
    rw [hz]
    simp only [tri,mem_insert, mem_singleton,Sym2.eq_iff]
    grind only
  have hn' : s(a,b) ∉ tri x y a := by
    simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]
    grind only
  refine disjoint_left.mpr fun f hf hfu => ?_
  have hfg := (mem_insert.mp (hs hfu)).resolve_left (fun hxy => hn (hxy ▸ hf))
  have heq : f = s(a,b) := mem_singleton.mp (hT ▸ mem_inter.mpr ⟨hf,hfg⟩)
  exact hn' (heq ▸ hfu)

/-- A target block of the input has neither endpoint of the released base.
Otherwise the complete block would contain a spoke of the source. -/
theorem ValidGroup.target_miss (h : ValidGroup (triangles G) g) (hc : g.card = 2)
    (he : e ∈ fixedEdges g) (hd : d ∈ closings G g)
    (ht : T ∈ triangles G) (het : e ∈ T)
    (hi : ValidGroup (triangles G) i) (hci : i.card = 2)
    {k : Sym2 V} (hk : k ∈ closings G i) (hdi : d ∈ insert k (support i))
    (hdis : Disjoint (support g) (insert k (support i))) :
    Disjoint T (insert k (support i)) := by
  obtain ⟨a,b,x,y,rfl,rfl,_,_⟩ := h.block_faces hc hd
  have ha := h.subset (by simp : tri a b x ∈ _)
  have hbase : e = s(a,b) := by
    have hm := h.fixed_card (triangles_triple G)
    rw [ite_eq_left hc] at hm
    exact card_le_one.mp (by omega : (fixedEdges {tri a b x,tri a b y}).card ≤ 1)
      _ he _ (by rw [fixed_pair]; simp [tri])
  subst e
  have hx := block_endpoint hk hdi (by simp : x ∈ s(x,y))
  have hnot (z : V) (hze : s(z,x) ∈ tri a b x) (hz : OnGroup i z) : False :=
    disjoint_left.mp hdis (by rw [support_pair]; exact mem_union_left _ hze)
      (hi.block_contains hci hk hz hx (triangle_subset_edges G ha hze))
  have hna := hnot a (tip_edge a b x)
  have hnb := hnot b (by simp [tri])
  obtain ⟨l,m,n,_,_,_,rfl⟩ := (mem_triangles G).mp ht
  obtain ⟨z,hz⟩ := page_form het
  rw [hz]
  refine disjoint_left.mpr fun f hf hfi => ?_
  simp only [tri,mem_insert,mem_singleton] at hf
  rcases hf with rfl | rfl | rfl
  · exact hna (block_endpoint hk hfi (by simp))
  · exact hnb (block_endpoint hk hfi (by simp))
  · exact hna (block_endpoint hk hfi (by simp))

namespace ColorPlan
variable (C : ColorPlan G F)

/-- If the only remaining support edge is a released base, orient its target
away from the input as well. Its two source spokes certify that this is
possible even if the target's original base was the requested edge. -/
theorem released_impossible (h : IsOptimal (triangles G) F)
    (ht : T ∈ triangles G) (hn : C.Nonface T)
    (hg : g ∈ C.release) (he : e ∈ fixedEdges g)
    (hone : T ∩ occupied (F \ C.B) = {e}) : False := by
  obtain ⟨hgR,hgc⟩ := mem_filter.mp (C.ordinary hg)
  have hvg := h.feasible.valid g (mem_sdiff.mp hgR).1
  obtain ⟨d,hd,hdn⟩ := C.input _ hg
  have het : e ∈ T :=
    (mem_inter.mp (show e ∈ T ∩ occupied (F \ C.B) by rw [hone];simp)).1
  have heg := fixed_subset g he
  have hsg : T ∩ support g = {e} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨het,heg⟩,fun f hf => ?_⟩
    exact mem_singleton.mp (hone ▸ inter_subset_inter (Subset.refl T)
      (support_subset_occupied hgR) hf)
  obtain ⟨U,hu,hdu,hus,hTU,f,hfu,hfg⟩ := hvg.source_face hgc he hd ht hsg
  have plan (i) (hi : i ∈ C.B) :
      ∃ j, ValidGroup (triangles G) j ∧ j.card = 2 ∧
        support j ⊆ insert (C.extra i) (support i) ∧ Disjoint (support j) (insert d T) := by
    have hm := mem_filter.mp (C.sub hi)
    have hv := h.feasible.valid i hm.1
    have hx := (C.closes i hi).1
    by_cases hdi : d ∈ insert (C.extra i) (support i)
    · have hdis := C.rest_disjoint h.feasible hgR hi
      have hti := hvg.target_miss hgc he hd ht het hv hm.2 hx hdi hdis
      obtain ⟨j,hj,hc,hsub,havoid⟩ := hv.orient_away hm.2 hx hu hfu
        (disjoint_left.mp hdis hfg)
      exact ⟨j,hj,hc,hsub,disjoint_insert_right.mpr
        ⟨disjoint_right.mp havoid hdu,hti.symm.mono_left hsub⟩⟩
    · obtain ⟨a,ha,ha'⟩ := not_subset.mp (hn i hi)
      obtain ⟨j,hj,hc,hsub,havoid⟩ := hv.orient_away hm.2 hx ht ha ha'
      exact ⟨j,hj,hc,hsub,disjoint_insert_right.mpr ⟨fun he => hdi (hsub he),havoid⟩⟩
  obtain ⟨F',hopt,hsub,hocc,hcore⟩ := C.orient h (insert d T) plan
  have htgs : T ∩ occupied F' ⊆ support g := by
    intro a ha
    obtain ⟨hat,hao⟩ := mem_inter.mp ha
    have har := hocc a (mem_insert_of_mem hat) hao
    have hae : a = e := mem_singleton.mp (hone ▸ mem_inter.mpr ⟨hat,har⟩)
    exact hae ▸ heg
  exact hdn (hcore _ (mem_insert_self _ _)
    (hopt.forced_input ht hu (hsub hgR) htgs hus hTU))

theorem two_blue (h : IsOptimal (triangles G) F) (ht : T ∈ triangles G)
    (hn : C.Nonface T) (hc : Disjoint T C.compulsory) :
    2 ≤ (T ∩ C.blue).card := by
  obtain ⟨F',ho,hsub,hocc,_⟩ := C.orient_nonface h ht hn
  have h3 := triangles_triple G
  have heq : T ∩ C.blue = T ∩ occupied (F \ C.B) := by
    ext a
    simp only [blue,mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,disjoint_left.mp hc h.1⟩⟩
  rw [heq]
  by_contra! hlt
  obtain ⟨a,ha,ha'⟩ := ho.occupied_cover h3 _ ht
  have hmem := hocc _ ha ha'
  have haR : T ∩ occupied (F \ C.B) = {a} :=
    eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨ha,hmem⟩,fun e he =>
      card_le_one.mp (by omega : (T ∩ occupied (F \ C.B)).card ≤ 1)
        e he a (mem_inter.mpr ⟨ha,hmem⟩)⟩
  have haF : T ∩ occupied F' = {a} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨ha,ha'⟩,fun e he => ?_⟩
    obtain ⟨het,heo⟩ := mem_inter.mp he
    exact mem_singleton.mp (haR ▸ mem_inter.mpr ⟨het,hocc _ het heo⟩)
  obtain ⟨u,v,hg,hne,hbase⟩ := ho.only_base h3 ht haF
  have haf : a ∈ fixedEdges {u,v} := by rw [fixed_pair,hbase]; simp
  obtain ⟨i,hi,hai⟩ := mem_biUnion.mp hmem
  have hig := ho.feasible.owner (hsub hi) hg hai (fixed_subset _ haf)
  subst i
  by_cases hr : ({u,v} : PageGroup _) ∈ C.release
  · exact C.released_impossible h ht hn hr haf haR
  · exact disjoint_left.mp hc ha (mem_biUnion.mpr
      ⟨_,mem_sdiff.mpr ⟨mem_filter.mpr ⟨hi,card_pair hne⟩,hr⟩,haf⟩)

/-- The external triangle lemma for all permitted choices of releases
and all block colorings with no red input. -/
theorem external_triangle (h : IsOptimal (triangles G) F) (ht : T ∈ triangles G)
    (hn : C.Nonface T) (hc : Disjoint T C.compulsory) :
    2 ≤ (T ∩ C.blue).card ∧ (∀ r ∈ T, C.Red r → C.Contact T) := by
  have htwo := C.two_blue h ht hn hc
  refine ⟨htwo,fun r hr hred => ?_⟩
  have hro := C.red_out h.feasible hred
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
    exact hab (card_le_one.mp (C.red_inter h.feasible ht hr hred hg)
      a (mem_inter.mpr ⟨hat,hag⟩) b (mem_inter.mpr ⟨hbt,hbi⟩))

end ColorPlan
end Tuza
