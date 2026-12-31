import Tuza.Funding
import Tuza.FullCut
import Tuza.FullColor

/-!
# The fair cut on the normalized optimum

The contact hypotheses here are the structural statements of §3. They
refer to actual triangles, their single partners and their red classes.
Discarding dispensable incidences gives the matching obstruction. The
two-demand bound follows from the geometry of disjoint supports.
-/

namespace Tuza
open Finset Sym2 FullCut
noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F O B : GroupFamily (Sym2 V)} {S T : Edges V} {e f q r : Sym2 V}

namespace ColorPlan
variable (C : ColorPlan G F)

/-- Exterior classes are keyed by their sole edge, block classes by the
unique closing of the block. -/
def Tag (r q : Sym2 V) : Prop :=
  (r ∉ extended G F ∧ r = q) ∨
  ∃ g ∈ C.B, q = C.extra g ∧ r ∈ insert (C.extra g) (support g)

theorem tag_of_red (hr : C.Red r) : ∃ q, C.Tag r q := by
  rcases hr with h | h
  · exact ⟨r,.inl ⟨h,rfl⟩⟩
  obtain ⟨g,hg,he⟩ := C.inBlock r h
  exact ⟨_,.inr ⟨g,hg,rfl,he⟩⟩

/-- One incidence of a contact, with demand e and class q. -/
def Incidence (S T : Edges V) (e q : Sym2 V) : Prop :=
  T ∈ triangles G ∧ C.Contact T ∧ e ∈ S ∧ e ∈ C.blue ∧
    ∃ f ∈ C.blue, ∃ r, C.Red r ∧ C.Tag r q ∧ T = {e,f,r}

def Transversal (S : Edges V) (p : S → Edges V) (k : S → Sym2 V) : Prop :=
  Function.Injective k ∧ ∀ i, C.Incidence S (p i) i.val (k i)

/-- The partner of the single S at T is another single. -/
def SinglePartner (F : GroupFamily (Sym2 V)) (S T : Edges V) : Prop :=
  ∃ U : Edges V, {U} ∈ F ∧ U ≠ S ∧ ¬ Disjoint T U

def Dispensable (S T : Edges V) : Prop :=
  SinglePartner F S T ∧ ∃ p k, C.Transversal S p k ∧ ∃ i, p i = T

/-- Only the consequences of the two exchange lemmas used for the
preliminary cut. No restrictions on counts or probabilities are needed. -/
structure Structural : Prop where
  meets : ∀ T ∈ triangles G, C.Contact T → ∃ S : Edges V, {S} ∈ F ∧ ¬ Disjoint T S
  partner : ∀ S : Edges V, {S} ∈ F → ∀ p k, C.Transversal S p k →
    ∃ i, SinglePartner F S (p i)
  unique : ∀ T ∈ triangles G, C.Contact T → ∀ S U : Edges V, {S} ∈ F → {U} ∈ F →
    C.Dispensable S T → C.Dispensable U T → S = U

def retained (S : Edges V) (e q : Sym2 V) : Prop :=
  ∃ T, C.Incidence S T e q ∧ ¬ C.Dispensable S T

variable {C}

theorem Structural.unmatched (h : C.Structural) (hs : {S} ∈ F) :
    ¬ ∃ k : S → Sym2 V, Function.Injective k ∧ ∀ i, C.retained S i.val (k i) := by
  rintro ⟨k,hk,hinc⟩
  choose p hp hn using hinc
  have ht : C.Transversal S p k := ⟨hk,hp⟩
  obtain ⟨i,hi⟩ := h.partner _ hs p k ht
  exact hn i ⟨hi,p,k,ht,i,rfl⟩

theorem Structural.kept (h : C.Structural) (ht : T ∈ triangles G) (hc : C.Contact T) :
    ∃ S : Edges V, {S} ∈ F ∧ ¬ Disjoint T S ∧ ¬ C.Dispensable S T := by
  obtain ⟨A,ha,hit⟩ := h.meets _ ht hc
  by_cases hd : C.Dispensable A T
  · obtain ⟨U,hu,hne,hU⟩ := hd.1
    exact ⟨U,hu,hU,fun h' => hne (h.unique _ ht hc U A hu ha h' hd)⟩
  exact ⟨A,ha,hit,hd⟩

theorem single_ordinary (C : ColorPlan G F) (hs : {S} ∈ F) : {S} ∈ F \ C.B := by
  refine mem_sdiff.mpr ⟨hs,fun h => ?_⟩
  have := (mem_filter.mp (C.sub h)).2
  simp at this

theorem Structural.demand (h : C.Structural) (hf : IsFeasible (triangles G) F)
    (ht : T ∈ triangles G) (hc : C.Contact T) :
    ∃ S : Edges V, {S} ∈ F ∧ ∃ e q, C.retained S e q ∧ C.Incidence S T e q := by
  obtain ⟨A,ha,hit,hn⟩ := h.kept ht hc
  obtain ⟨a,hat,haa⟩ := not_disjoint_iff.mp hit
  obtain ⟨r,_,hr,b,hb,c,hc',heq,_⟩ := id hc
  obtain ⟨q,hq⟩ := C.tag_of_red hr
  have hrA : r ∉ A := fun hr' =>
    C.red_out hf hr (IsFeasible.single_sub (C.single_ordinary ha) hr')
  have hi : C.Incidence A T a q := by
    refine ⟨ht,hc,haa,?_⟩
    rw [heq,mem_insert,mem_insert,mem_singleton] at hat
    rcases hat with rfl | rfl | rfl
    · exact ⟨hb,c,hc',r,hr,hq,heq⟩
    · exact ⟨hc',b,hb,r,hr,hq,heq.trans (insert_comm _ _ _)⟩
    · exact False.elim (hrA haa)
  exact ⟨A,ha,a,q,⟨T,hi,hn⟩,hi⟩

/-- Label the class keys by block indices for the cut algorithm. -/
def index (C : ColorPlan G F) (ι : Fin B.card ≃ B) (q : Sym2 V) :
    Option (Fin B.card) := by
  classical
  exact if h : ∃ j, q = C.extra (ι j).val then some h.choose else none

theorem tag_index (hb : C.B = B) (ι : Fin B.card ≃ B) (h : C.Tag r q) :
    match C.index ι q with
    | none => r = q
    | some j => r ∈ insert (C.extra (ι j).val) (support (ι j).val) := by
  classical
  have hm (j) : (ι j).val ∈ C.B := by rw [hb]; exact (ι j).property
  unfold index
  by_cases hh : ∃ j, q = C.extra (ι j).val
  · rw [dite_eq_left hh]
    change r ∈ insert (C.extra (ι hh.choose).val) (support (ι hh.choose).val)
    rcases h with ⟨ho,rfl⟩ | ⟨g,hg,hq,hr⟩
    · have he : C.extra (ι hh.choose).val ∈ extended G F := by
        have hi := mem_image_of_mem C.extra (hm hh.choose)
        rw [C.covers] at hi
        exact mem_union_right _ (mem_sdiff.mp hi).1
      exact False.elim (ho (hh.choose_spec ▸ he))
    · have heq : g = (ι hh.choose).val :=
        C.injective hg (hm _) (hq.symm.trans hh.choose_spec)
      rwa [← heq]
  · rw [dite_eq_right hh]
    rcases h with ⟨_,he⟩ | ⟨g,hg,hq,_⟩
    · exact he
    rw [hb] at hg
    exact False.elim (hh ⟨ι.symm ⟨g,hg⟩,by simpa using hq⟩)

private theorem meet_vertex (ht : T ∈ triangles G) (he : e ∈ T) (hr : r ∈ T) :
    ∃ x ∈ e, x ∈ r := by
  obtain ⟨a,b,c,_,_,_,rfl⟩ := (mem_triangles G).mp ht
  simp only [tri,mem_insert,mem_singleton] at he hr
  rcases he with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl <;>
    first | (refine ⟨a,?_,?_⟩ <;> simp; done)
          | (refine ⟨b,?_,?_⟩ <;> simp; done)
          | (refine ⟨c,?_,?_⟩ <;> simp)

/-- Geometric restriction on the red classes of a single. A block can
meet at most one vertex of the single, hence at most two demands. -/
theorem two (hf : IsFeasible (triangles G) F) (hs : {S} ∈ F)
    (hb : C.B = B) (ι : Fin B.card ≃ B) (j : Fin B.card)
    (hj : C.index ι q = some j) :
    ∃ E : Edges V, E.card ≤ 2 ∧ ∀ e ∈ S, C.retained S e q → e ∈ E := by
  let g := (ι j).val
  have hg : g ∈ C.B := by rw [hb]; exact (ι j).property
  have hcl := (C.closes _ hg).1
  have hd := C.rest_disjoint hf (C.single_ordinary hs) hg
  rw [support_singleton] at hd
  obtain ⟨hm,hcard⟩ := mem_filter.mp (C.sub hg)
  have hit (e) (h : C.retained S e q) : ∃ v ∈ e, OnGroup g v := by
    obtain ⟨T,⟨ht,_,_,_,f,_,r,_,htag,heq⟩,_⟩ := h
    have hr := tag_index hb ι htag
    rw [hj] at hr
    obtain ⟨v,hve,hvr⟩ := meet_vertex ht (by simp [heq] : e ∈ T) (by simp [heq] : r ∈ T)
    exact ⟨v,hve,block_endpoint hcl hr hvr⟩
  have hS := (hf.valid _ hs).subset (mem_singleton_self S)
  obtain ⟨a,b,c,hab,hbc,hca,rfl⟩ := (mem_triangles G).mp hS
  have avoid {x y : V} (h : s(x,y) ∈ tri a b c) (hx : OnGroup g x) (hy : OnGroup g y) :
      False := disjoint_left.mp hd h ((hf.valid _ hm).block_contains hcard hcl hx hy
        (triangle_subset_edges G hS h))
  have key (x y : V) (hx : ¬OnGroup g x) (hy : ¬OnGroup g y) :
      ¬ C.retained (tri a b c) s(x,y) q := by
    intro hr
    obtain ⟨z,hz,hg'⟩ := hit _ hr
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact hx hg'
    · exact hy hg'
  by_cases ha : OnGroup g a
  · have hn := key b c (avoid (by simp [tri]) ha)
      (fun hc => avoid (by simp [tri]) hc ha)
    refine ⟨{s(a,b),s(c,a)},card_le_two,fun e he hr => ?_⟩
    simp only [tri,mem_insert,mem_singleton] at he ⊢
    grind only
  by_cases hb' : OnGroup g b
  · have hn := key c a (avoid (by simp [tri]) hb') ha
    refine ⟨{s(a,b),s(b,c)},card_le_two,fun e he hr => ?_⟩
    simp only [tri,mem_insert,mem_singleton] at he ⊢
    grind only
  have hn := key a b ha hb'
  refine ⟨{s(b,c),s(c,a)},card_le_two,fun e he hr => ?_⟩
  simp only [tri,mem_insert,mem_singleton] at he ⊢
  grind only

end ColorPlan

namespace FullCut.Block

theorem face_of_subset (K : Block V) (h4 : ({K.u,K.v,K.w,K.z} : Finset V).card = 4)
    (ht : T ∈ triangles G) (hs : T ⊆ K.edges) : K.face T := by
  obtain ⟨x,y,z,hxy,hyz,hzx,rfl⟩ := (mem_triangles G).mp ht
  have vertex {a b : V} (he : s(a,b) ∈ tri x y z) : a ∈ ({K.u,K.v,K.w,K.z} : Finset V) := by
    have := hs he
    simp only [edges,mem_insert,mem_singleton,Sym2.eq_iff] at this ⊢
    grind only
  have hX := vertex (by simp [tri] : s(x,y) ∈ tri x y z)
  have hY := vertex (by simp [tri] : s(y,z) ∈ tri x y z)
  have hZ := vertex (by simp [tri] : s(z,x) ∈ tri x y z)
  have eq {a b c : V} (hx : x = a ∨ x = b ∨ x = c)
      (hy : y = a ∨ y = b ∨ y = c) (hz : z = a ∨ z = b ∨ z = c) :
      tri x y z = tri a b c := by
    apply eq_of_subset_of_card_le
    · exact insert_subset (edge_of_endpoints hx hy hxy.ne)
        (insert_subset (edge_of_endpoints hy hz hyz.ne)
        (singleton_subset_iff.mpr (edge_of_endpoints hz hx hzx.ne)))
    · rw [triangles_triple G _ ht]
      exact card_le_three
  have hns : ¬ ({K.u,K.v,K.w,K.z} : Finset V) ⊆ {x,y,z} := by
    intro h
    have : ({K.u,K.v,K.w,K.z} : Finset V).card ≤ 3 := (card_le_card h).trans card_le_three
    omega
  obtain ⟨a,ha,hn⟩ := not_subset.mp hns
  simp only [mem_insert,mem_singleton] at hX hY hZ ha hn
  rcases ha with rfl|rfl|rfl|rfl
  · exact .inr (.inr (.inr (eq (by grind only) (by grind only) (by grind only))))
  · exact .inr (.inr (.inl (eq (by grind only) (by grind only) (by grind only))))
  · exact .inr (.inl (eq (by grind only) (by grind only) (by grind only)))
  · exact .inl (eq (by grind only) (by grind only) (by grind only))

end FullCut.Block

namespace NormalBlocks

variable (N : NormalBlocks G O B)

include N in
theorem realize (i : B) :
    ∃ K : Block V, K.inputs = blockInputs G O i.val ∧ K.edges = blockSet G i.val ∧
      ∀ T ∈ triangles G, T ⊆ blockSet G i.val → K.face T := by
  obtain ⟨g,hg⟩ := i
  have hv := N.optimal.feasible.valid _ (mem_union_left O hg)
  have hc := (mem_filter.mp (N.blocks_sub hg)).2
  obtain ⟨e,he⟩ := N.closing g hg
  obtain ⟨a,b,c,d,rfl,rfl,hcd,_⟩ := hv.block_faces hc he
  obtain ⟨hab,hbc,hca⟩ := tri_distinct (hv.subset (by simp : tri a b c ∈ _))
  obtain ⟨_,hbd,hda⟩ := tri_distinct (hv.subset (by simp : tri a b d ∈ _))
  let K : Block V := ⟨a,b,c,d,blockInputs G O {tri a b c,tri a b d}⟩
  have h4 : ({K.u,K.v,K.w,K.z} : Finset V).card = 4 := by
    simp [K,card_insert_of_notMem,hab,hbc,hca.symm,hbd,hda.symm,(tri_distinct hcd).1]
  have heq : K.edges = blockSet G {tri a b c,tri a b d} := by
    rw [hv.blockSet_eq hc he,support_pair]
    ext i
    simp only [K,Block.edges,tri,mem_union,mem_insert,mem_singleton,
      Sym2.eq_swap (a := c) (b := a),Sym2.eq_swap (a := d) (b := a)]
    tauto
  exact ⟨K,rfl,heq,fun _ ht hs => K.face_of_subset h4 ht (heq.symm ▸ hs)⟩

private theorem enumerate_singles (hf : IsFeasible (triangles G) F) :
    ∃ d : Fin (singleCount F) → Edges V, ∀ S, {S} ∈ F ↔ ∃ i, d i = S := by
  let A := (triangles G).filter fun S => {S} ∈ F
  have ha (S) : S ∈ A ↔ {S} ∈ F := by
    exact ⟨fun h => (mem_filter.mp h).2, fun h =>
      mem_filter.mpr ⟨(hf.valid _ h).subset (mem_singleton_self S), h⟩⟩
  have hall : allSingles A = F \ books F := by
    ext i
    constructor
    · intro hi
      obtain ⟨S,hs,rfl⟩ := mem_image.mp hi
      exact mem_sdiff.mpr ⟨(ha S).mp hs, by simp [books]⟩
    · intro hi
      obtain ⟨hm,hn⟩ := mem_sdiff.mp hi
      rcases hf.valid _ hm with ⟨S,_,rfl⟩ | ⟨U,_,W,_,hne,_,rfl⟩
      · exact mem_image.mpr ⟨S,(ha S).mpr hm,rfl⟩
      · exact False.elim (hn (mem_filter.mpr ⟨hm,card_pair hne⟩))
  have hc : A.card = singleCount F := by
    rw [← card_image_of_injective A (singleton_injective (α := Edges V))]
    change (allSingles A).card = _
    rw [hall,card_sdiff_of_subset (show books F ⊆ F from filter_subset _ _)]
    rfl
  let ι := (finCongr hc.symm).trans A.equivFin.symm
  refine ⟨fun i => (ι i).val,fun S => ?_⟩
  rw [← ha]
  constructor
  · intro h
    exact ⟨ι.symm ⟨S,h⟩,by simp⟩
  · rintro ⟨i,rfl⟩
    exact (ι i).property

omit [DecidableEq V] [Fintype V] in
private theorem sum_blocks (ι : Fin B.card ≃ B) (f : PageGroup (Sym2 V) → ℕ) :
    (∑ j, f (ι j).val) = ∑ i ∈ B, f i := by
  exact (Fintype.sum_equiv ι (fun j => f (ι j).val) (fun i => f i.val)
    (fun _ => rfl)).trans (sum_coe_sort B f)

private theorem inputless_sum (ι : Fin B.card ≃ B) :
    (∑ j, if blockInputs G O (ι j).val = ∅ then 1 else 0) = (inputless G O B).card := by
  rw [sum_blocks ι (fun g => if blockInputs G O g = ∅ then 1 else 0)]
  rw [inputless,card_filter]
  apply sum_congr rfl
  intro g _
  simp only [blockInputs,← disjoint_iff_inter_eq_empty]
  simp only [disjoint_comm]

include N in
/-- Full coloring for any given choice of one source per input. -/
theorem coloring_for (X : Sources G O) (hn : Nonempty V) :
    ∃ C : ColorPlan G (B ∪ O), C.B = B ∧
      C.marks = B.biUnion (blockSet G) \ supplement G O ∧
      C.release = (supplement G O).image X.source := by
  obtain ⟨C,hb,hm,_⟩ := N.full_plan hn
  let J := (supplement G O).image X.source
  have hJ : J ⊆ books ((B ∪ O) \ C.B) := by
    rw [hb,N.ordinary_eq]
    intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    exact (X.closing e he).1
  have hI : ∀ g ∈ J, ∃ d ∈ closings G g, d ∉ core ((B ∪ O) \ C.B) := by
    rw [hb,N.ordinary_eq]
    intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    exact ⟨e,(X.closing _ he).2,(mem_sdiff.mp he).2⟩
  exact ⟨{ C with release := J, ordinary := hJ, input := hI },hb,hm,rfl⟩

/-- Assemble the fair-coin plan using the actual normalized blocks, their
input graphs and the retained incidences of the actual singles. -/
def partialPlan (C : ColorPlan G (B ∪ O)) (hb : C.B = B)
    (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
    (h : C.Structural) :
    Plan G (singleCount (B ∪ O)) (books O).card B.card
      (C.release.card + (inputless G O B).card) := by
  let ι : Fin B.card ≃ B := B.equivFin.symm
  let K (j) := (N.realize (ι j)).choose
  have hi (j) : (K j).inputs = blockInputs G O (ι j).val := (N.realize (ι j)).choose_spec.1
  have he (j) : (K j).edges = blockSet G (ι j).val := (N.realize (ι j)).choose_spec.2.1
  let d := (enumerate_singles N.optimal.feasible).choose
  have hd (S) : {S} ∈ B ∪ O ↔ ∃ i, d i = S := (enumerate_singles N.optimal.feasible).choose_spec S
  have hd' (i) := (hd (d i)).mpr ⟨i,rfl⟩
  let L (i : Fin (singleCount (B ∪ O))) : Single V B.card := {
    demands := d i
    rel := C.retained (d i)
    kind := C.index ι
    three := triangles_triple G _ ((N.optimal.feasible.valid _ (hd' i)).subset
      (mem_singleton_self (d i)))
    unmatched := h.unmatched (hd' i)
    two := fun _ j hj => ColorPlan.two N.optimal.feasible (hd' i) hb ι j hj }
  refine ⟨C.compulsory,C.blue,K,L,C.release.card,?_,?_,?_,?_⟩
  · intro j
    rw [hi,he]
    exact inter_subset_right
  · have hcount := N.released_count C hb
    have hbook : books (B ∪ O) = B ∪ books O := by
      have hN := N.book
      unfold books at hN ⊢
      rw [filter_union,hN]
    have hbdis : Disjoint B (books O) := N.apart.mono_right (filter_subset _ _)
    have hv : (books (B ∪ O)).card = B.card + (books O).card := by
      rw [hbook,card_union_of_disjoint hbdis]
    unfold singleCount
    omega
  · simp only [hi,inputless_sum,le_refl]
  · intro T ht
    rcases N.full_pattern C hb hm ht with hc | ⟨g,hg,htg⟩ | hsub | hc
    · exact .inl hc
    · obtain ⟨j,hj⟩ := ι.surjective ⟨g,hg⟩
      refine .inr (.inl ⟨j,(N.realize (ι j)).choose_spec.2.2 T ht ?_⟩)
      rwa [hj]
    · refine .inr (.inr (.inl (Subset.trans hsub (union_subset_union (Subset.refl _) ?_))))
      intro e hE
      obtain ⟨g,hg,he⟩ := mem_biUnion.mp hE
      obtain ⟨j,hj⟩ := ι.surjective ⟨g,hg⟩
      exact mem_biUnion.mpr ⟨j,mem_univ _,by rwa [hi,hj]⟩
    obtain ⟨S,hS,e,q,hreq,_,_,heS,heC,f,hf,r,_,htag,heq⟩ :=
      h.demand N.optimal.feasible ht hc
    obtain ⟨i,rfl⟩ := (hd S).mp hS
    refine .inr (.inr (.inr ⟨i,e,f,r,q,heS,hreq,heC,hf,heq,?_⟩))
    have hj := ColorPlan.tag_index hb ι htag
    rw [show (L i).kind q = C.index ι q from rfl]
    cases hq : C.index ι q with
    | none => rw [hq] at hj; exact hj
    | some j =>
      have hg := (ι j).property
      have hB : (ι j).val ∈ C.B := by rwa [hb]
      have hvalid := N.optimal.feasible.valid _ (mem_union_left O hg)
      rw [hq] at hj
      change r ∈ (K j).edges
      rw [he,hvalid.blockSet_eq (mem_filter.mp (N.blocks_sub hg)).2 (C.closes _ hB).1]
      exact hj

include N

/-- Partial releases save one half per release, plus the inputless blocks. -/
theorem partial_cut (C : ColorPlan G (B ∪ O)) (hb : C.B = B)
    (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
    (h : C.Structural) :
    2 * coveringNumber G + (C.release.card + (inputless G O B).card) ≤
      5 * (B ∪ O).card + (books (B ∪ O)).card := by
  have hcut := (N.partialPlan C hb hm h).fair_cut
  have hbook : books (B ∪ O) = B ∪ books O := by
    have hN := N.book
    unfold books at hN ⊢
    rw [filter_union,hN]
  have hdis : Disjoint B (books O) := N.apart.mono_right (filter_subset _ _)
  have hv : (books (B ∪ O)).card = B.card + (books O).card := by
    rw [hbook,card_union_of_disjoint hdis]
  have := singleCount_add (B ∪ O)
  omega

/-- Equation (price) of §3, on a normalized family. -/
theorem fair_cut (C : ColorPlan G (B ∪ O)) (hb : C.B = B)
    (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
    (hr : C.release.card = (supplement G O).card)
    (h : C.Structural) :
    2 * coveringNumber G + (supplement G (B ∪ O)).card ≤
      5 * (B ∪ O).card + (books (B ∪ O)).card := by
  have hcut := N.partial_cut C hb hm h
  have hD := N.supplement_bound
  omega

theorem fair_cut_for_sources (X : Sources G O) (C : ColorPlan G (B ∪ O)) (hb : C.B = B)
    (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
    (hr : C.release = (supplement G O).image X.source)
    (h : C.Structural) :
    2 * coveringNumber G + (supplement G (B ∪ O)).card ≤
      5 * (B ∪ O).card + (books (B ∪ O)).card :=
  N.fair_cut C hb hm ((congrArg card hr).trans (card_image_of_injOn X.inj)) h

end NormalBlocks

open Components

/-- Comparing the fair and six-edge covers preserves one full supplement
term and seven units per unit of deficit. -/
theorem NormalBlocks.fair_six (N : NormalBlocks G O B) (C : ColorPlan G (B ∪ O))
    (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
    (hr : C.release.card = (supplement G O).card)
    (h : C.Structural) :
    5 * coveringNumber G + 7 * deficit (triangles G) + (supplement G (B ∪ O)).card ≤
      13 * packingNumber G := by
  have hcut := N.fair_cut C hb hm hr h
  have hdet := N.optimal.deterministic_six
  have hp : (B ∪ O).card ≤ packingNumber G :=
    N.optimal.feasible.card_le_nu (triangles_triple G)
  rw [deficit_eq N.optimal]
  unfold packingNumber at *
  omega

/-- Graph reduction to the exchange assertions of §3. Selection of the
optimum, normalization, coloring and pricing are supplied by the proof. -/
theorem fair_cut_reduction (G : SimpleGraph V)
    (make : ∀ O B, NormalBlocks G O B → ∀ (X : Sources G O) (C : ColorPlan G (B ∪ O)),
      C.B = B → C.marks = B.biUnion (blockSet G) \ supplement G O →
      C.release = (supplement G O).image X.source → C.Structural) :
    5 * coveringNumber G + 7 * deficit (triangles G) ≤ 13 * packingNumber G := by
  obtain ⟨F,h⟩ := exists_optimal (triangles G)
  by_cases ht : (triangles G).Nonempty
  · obtain ⟨t,ht⟩ := ht
    obtain ⟨v,_⟩ := (mem_triangles G).mp ht
    obtain ⟨O,B,N,_⟩ := h.normalized ⟨v⟩
    obtain ⟨X⟩ := N.sources
    obtain ⟨C,hb,hm,hr⟩ := N.coloring_for X ⟨v⟩
    have hcount := (congrArg card hr).trans (card_image_of_injOn X.inj)
    have := N.fair_six C hb hm hcount (make O B N X C hb hm hr)
    omega
  · have h0 : IsCover (triangles G) ∅ := fun t h => False.elim (ht ⟨t,h⟩)
    have hc : coveringNumber G ≤ 0 := h0.tau_le
    rw [deficit_eq h]
    unfold packingNumber
    omega

end
end Tuza
