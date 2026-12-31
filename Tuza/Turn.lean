import Tuza.Transit

/-! # Rotating the requested books and counting the losses at targets -/
namespace Tuza
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F H : GroupFamily (Sym2 V)} {S : Finset (Sym2 V)}
  {b : PageGroup (Sym2 V)} {e : Sym2 V}

/-- Interchange the base and closing. The spokes are unchanged. -/
theorem ValidGroup.turn (h : ValidGroup (triangles G) b) (hb : b.card = 2)
    (he : e ∈ closings G b) :
    ∃ j, ValidGroup (triangles G) j ∧ score {j} = score {b} ∧ fixedEdges j = {e} ∧
      support j ⊆ insert e (support b) ∧ Disjoint (support j) (fixedEdges b) := by
  obtain ⟨j,a,hj,hc,_,heq,he'⟩ := h.orient_base hb he (mem_insert_self _ _)
  have hh := hj.fixed_card (triangles_triple G)
  rw [ite_eq_left hc] at hh
  refine ⟨j,hj,by rw [score_unit,score_unit,hc,hb],
    eq_singleton_iff_unique_mem.mpr ⟨he',fun _ ha =>
      card_le_one.mp (by omega : (fixedEdges j).card ≤ 1) _ ha _ he'⟩,?_,?_⟩
  · rw [← heq]; exact subset_insert _ _
  · refine disjoint_left.mpr ?_
    intro f hf hfb
    obtain ⟨t,ht,hft⟩ := mem_biUnion.mp hf
    have het := (mem_fixed_iff.mp he').2 _ ht
    obtain ⟨v,hv,hv'⟩ := common_vertex_in_triangle (hj.subset ht) hft het
    exact (h.base_to_tip hb hfb he hv hv').1 rfl

namespace ColorPlan
variable (C : ColorPlan G F)
    (h : IsOptimal (triangles G) F) (hs : {S} ∈ F)
    {p : S → Finset (Sym2 V)} {k f r : S → Sym2 V} {g : S → PageGroup (Sym2 V)}
    (hp : C.Transversal S p k) (hf : ∀ i, f i ∈ C.blue)
    (hr : ∀ i, C.Red (r i)) (heq : ∀ i, p i = {i.val,f i,r i})
    (hg : ∀ i, g i ∈ books (F \ C.B)) (hfg : ∀ i, f i ∈ support (g i))

include hf hg hfg in
theorem targets (ho : IsOptimal (triangles G) H) (hsub : F \ C.B ⊆ H)
    (hc : ∀ i d, C.Calls (f i) d → d ∉ core H) :
    ∃ q : S → Sym2 V, (∀ i, q i ∉ core H) ∧
      (∀ i, f i ∈ fixedEdges (g i) → q i ∈ closings G (g i)) ∧
      (∀ i, f i ∉ fixedEdges (g i) → q i = f i) := by
  have hq (i : S) : ∃ a, a ∉ core H ∧ (f i ∈ fixedEdges (g i) → a ∈ closings G (g i)) ∧
      (f i ∉ fixedEdges (g i) → a = f i) := by
    by_cases hb : f i ∈ fixedEdges (g i)
    · have hm := C.released_base (hg i) (hf i) hb
      obtain ⟨a,ha,_⟩ := C.input _ hm
      exact ⟨a,hc _ _ ⟨_,hm,hb,ha⟩,fun _ => ha,fun hn => False.elim (hn hb)⟩
    · refine ⟨f i,?_,fun h' => False.elim (hb h'),fun _ => rfl⟩
      intro he
      obtain ⟨j,hj,hfj⟩ := mem_biUnion.mp he
      obtain rfl := ho.feasible.owner hj (hsub (mem_filter.mp (hg i)).1)
        (fixed_subset _ hfj) (hfg i)
      exact hb hfj
  choose q hq hd he using hq
  exact ⟨q,hq,hd,he⟩


include h hs hp hf hr heq hg hfg in
/-- All three partners cannot be books. This one argument also works
when several contacts use the same book. -/
theorem all_books_impossible (hinj : C.DistinctInputs) : False := by
  classical
  obtain ⟨H,ho,hsub,hout,hc⟩ := C.expose_transversal h hs hp hr heq
  obtain ⟨hpack,hsize⟩ := C.transversal_packing h hs hp hf hr heq ho hsub hout
  obtain ⟨q,hq,hclose,hsp⟩ := C.targets hf hg hfg ho hsub hc
  let Z := univ.image q
  let B := (univ.filter fun i => f i ∈ fixedEdges (g i)).image g
  let extra (j : PageGroup (Sym2 V)) := if j ∈ B then closings G j else ∅
  have hsH := hsub (C.single_ordinary hs)
  have hz : Z.card ≤ 3 := by
    apply card_image_le.trans
    rw [card_univ,Fintype.card_coe]
    exact (triangles_triple G _ ((h.feasible.valid _ hs).subset (mem_singleton_self S))).le
  have hB (j : PageGroup (Sym2 V)) (hj : j ∈ B) : j ∈ C.release := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact C.released_base (hg i) (hf i) (mem_filter.mp hi).2
  have huse {j a} (hj : j ∈ H \ {{S}}) (ha : a ∈ support j)
      (hpa : a ∈ (univ.image p).biUnion id) : ∃ i, j = g i ∧ a = f i := by
    obtain ⟨t,ht,hat⟩ := mem_biUnion.mp hpa
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    obtain ⟨hjH,hjne⟩ := mem_sdiff.mp hj
    change a ∈ p i at hat
    rw [heq,mem_insert,mem_insert,mem_singleton] at hat
    rcases hat with rfl|rfl|rfl
    · exact False.elim (hjne (mem_singleton.mpr
        (ho.feasible.owner hjH hsH ha (by simp))))
    · exact ⟨i,ho.feasible.owner hjH (hsub (mem_filter.mp (hg i)).1) ha (hfg i),rfl⟩
    · exact False.elim (hout i (support_subset_occupied hjH ha))
  apply Request.obstruction (triangles_triple G) ho hsH hpack hsize hz extra
  · intro j hj a ha
    by_cases hb : j ∈ B
    · simp only [extra,ite_eq_left hb] at ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      have hfix := (mem_filter.mp hi).2
      have hv := ho.feasible.valid _ (mem_sdiff.mp hj).1
      have hea := card_le_one.mp (hv.closings_card (mem_filter.mp (hg i)).2)
        _ ha _ (hclose i hfix)
      have hc' : C.Calls (f i) a := ⟨_,C.released_base (hg i) (hf i) hfix,hfix,ha⟩
      exact mem_sdiff.mpr ⟨mem_image.mpr ⟨i,mem_univ _,hea.symm⟩,
        C.calls_avoid h hs hp heq hc'⟩
    · simp [extra,hb] at ha
  · intro j _ l _ hne
    change Disjoint (extra j) (extra l)
    by_cases hj : j ∈ B
    · by_cases hl : l ∈ B
      · simp only [extra,ite_eq_left hj,ite_eq_left hl]
        exact hinj (hB j hj) (hB l hl) hne
      · simp [extra,hl]
    · simp [extra,hj]

  · intro j hj
    have hv := ho.feasible.valid _ (mem_sdiff.mp hj).1
    by_cases hb : j ∈ B
    · have hbook := (mem_filter.mp (C.ordinary (hB _ hb))).2
      obtain ⟨i,hi,hij⟩ := mem_image.mp hb
      have hei : q i ∈ closings G j := hij ▸ hclose i (mem_filter.mp hi).2
      obtain ⟨l,hl,hlc,hlf,hlsub,hld⟩ := hv.turn hbook hei
      refine ⟨l,hl,hlc,?_,?_⟩
      · rw [hlf]
        exact disjoint_singleton_right.mpr fun hm =>
          (mem_closings.mp hei).2.1 (mem_inter.mp hm).1
      · intro a ha
        rcases mem_insert.mp (hlsub ha) with rfl|ha'
        · left
          simpa only [extra,ite_eq_left hb] using hei
        · right
          refine ⟨ha',fun hpa => ?_⟩
          obtain ⟨m,rfl,rfl⟩ := huse hj ha' hpa
          have hn : f m ∉ fixedEdges (g m) := disjoint_left.mp hld ha
          exact mem_image.mpr ⟨m,mem_univ _,hsp m hn⟩
    · refine ⟨j,hv,rfl,disjoint_left.mpr ?_,?_⟩
      · intro a ha hfix
        obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_inter.mp ha).2
        exact hq i (mem_biUnion.mpr ⟨j,(mem_sdiff.mp hj).1,hfix⟩)
      · intro a ha
        right
        refine ⟨ha,fun hpa => ?_⟩
        obtain ⟨m,rfl,rfl⟩ := huse hj ha hpa
        have hn : f m ∉ fixedEdges (g m) := fun hm =>
          hb (mem_image.mpr ⟨m,mem_filter.mpr ⟨mem_univ _,hm⟩,rfl⟩)
        exact mem_image.mpr ⟨m,mem_univ _,hsp m hn⟩

include h hs hp in
theorem transversal_partner (hinj : C.DistinctInputs) :
    ∃ i, SinglePartner F S (p i) := by
  by_contra! hn
  choose f hf r hr _ heq using fun i => (hp.2 i).2.2.2.2
  obtain ⟨g,hg,hfg⟩ := C.book_partners h hs hp hf hr heq hn
  exact C.all_books_impossible h hs hp hf hr heq hg hfg hinj

end ColorPlan
end Tuza
