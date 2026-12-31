import Tuza.Paired
import Tuza.Turn

/-! # Orienting blocks with two incident requests (§3.2)

Within a block omit one request, giving priority to the red edge. The
new base is the edge opposite the omitted one, so an incident second
request can only be a spoke. Track the selected omissions globally to
control the number of remaining requests on every new book.
-/

namespace Tuza
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {b : PageGroup (Sym2 V)}
    {d k : Sym2 V} {R X : Finset (Sym2 V)}

/-- A prescribed block edge can be omitted, and its opposite becomes
the only fixed edge. -/
theorem ValidGroup.omit_opposite (h : ValidGroup (triangles G) b) (hc : b.card = 2)
    (hk : k ∈ closings G b) (hd : d ∈ insert k (support b)) :
    ∃ j, ValidGroup (triangles G) j ∧ j.card = 2 ∧
      support j ⊆ insert k (support b) ∧ d ∉ support j ∧
      ∀ e ∈ fixedEdges j, Apart d e := by
  obtain ⟨i,a,hi,hic,ha,heq,hdi⟩ := h.orient_base hc hk hd
  obtain ⟨j,hj,hs,hfix,hsub,hdis⟩ := hi.turn hic ha
  have hjc : j.card = 2 := by
    rw [score_unit,score_unit,ite_eq_left hic] at hs
    by_contra hn
    simp [hn] at hs
  refine ⟨j,hj,hjc,heq ▸ hsub,disjoint_right.mp hdis hdi,?_⟩
  intro e he
  rw [hfix,mem_singleton] at he
  subst e
  exact fun z hz hz' => (hi.base_to_tip hic hdi ha hz hz').1 rfl

namespace ColorPlan
variable (C : ColorPlan G F)

private theorem priority (hb : b ∈ C.B) (hr : (R ∩ C.zone b).card ≤ 1)
    (X : Finset (Sym2 V)) :
    ∃ d ∈ C.zone b, (∀ e ∈ R ∩ C.zone b, e = d) ∧
      (((R ∪ X) ∩ C.zone b).Nonempty → d ∈ (R ∪ X) ∩ C.zone b) := by
  by_cases hn : (R ∩ C.zone b).Nonempty
  · obtain ⟨d,hd⟩ := hn
    obtain ⟨hrd,hdz⟩ := mem_inter.mp hd
    exact ⟨_,hdz,fun e he => card_le_one.mp hr _ he _ hd,fun _ =>
      mem_inter.mpr ⟨mem_union_left _ hrd,hdz⟩⟩
  have hv (e) (he : e ∈ R ∩ C.zone b) : False := hn ⟨e,he⟩
  by_cases hm : ((R ∪ X) ∩ C.zone b).Nonempty
  · obtain ⟨d,hd⟩ := hm
    exact ⟨_,(mem_inter.mp hd).2,fun e he => (hv _ he).elim,fun _ => hd⟩
  exact ⟨C.extra b,by simp [zone,hb],fun e he => (hv _ he).elim,fun he => (hm he).elim⟩

/-- Expose the red edges and leave at most one nonfixed request on
each reoriented block. -/
theorem incident_requests (h : IsOptimal (triangles G) F)
    (hl : ∀ b ∈ C.B, (R ∩ C.zone b).card ≤ 1 ∧ ((R ∪ X) ∩ C.zone b).card ≤ 2 ∧
      ∀ q ∈ (R ∪ X) ∩ C.zone b, ∀ q' ∈ (R ∪ X) ∩ C.zone b, q ≠ q' → ¬Apart q q')
    (hr : ∀ e ∈ R, e ∉ occupied (F \ C.B)) (hx : ∀ e ∈ X, e ∉ core (F \ C.B)) :
    ∃ H, IsOptimal (triangles G) H ∧ F \ C.B ⊆ H ∧
      (∀ e ∈ R, e ∉ occupied H) ∧ (∀ e ∈ X, e ∉ core H) ∧
      ∀ j ∈ H, j ∉ F \ C.B → (X ∩ support j).card ≤ 1 := by
  let f (b : PageGroup (Sym2 V)) :=
    if hb : b ∈ C.B then (C.priority hb (hl _ hb).1 X).choose else C.extra b
  have hf (b) (hb : b ∈ C.B) : f b ∈ C.zone b ∧
      (∀ e ∈ R ∩ C.zone b, e = f b) ∧
      (((R ∪ X) ∩ C.zone b).Nonempty → f b ∈ (R ∪ X) ∩ C.zone b) := by
    simpa only [f,dite_eq_left hb] using (C.priority hb (hl _ hb).1 X).choose_spec
  have hz (b) (hb : b ∈ C.B) : C.zone b = insert (C.extra b) (support b) := by
    simp [zone,hb]
  have hsub : C.B ⊆ F := Subset.trans C.sub (filter_subset _ _)
  let T := R ∪ C.B.image f
  have hlocal (b) (hb : b ∈ C.B) :
      ∃ j, ValidGroup (triangles G) j ∧ j.card = 2 ∧
        support j ⊆ insert (C.extra b) (support b) ∧ Disjoint (support j) T ∧
        Disjoint (fixedEdges j) X := by
    obtain ⟨hfb,hred,hreq⟩ := hf b hb
    obtain ⟨j,hj,hjc,hs,hn,hbase⟩ :=
      (h.feasible.valid _ (hsub hb)).omit_opposite (mem_filter.mp (C.sub hb)).2
        (C.closes _ hb).1 (show f b ∈ insert (C.extra b) (support b) by rw [← hz b hb]; exact hfb)
    have hs' : support j ⊆ C.zone b := by rw [hz b hb]; exact hs
    refine ⟨_,hj,hjc,hs,disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩
    · intro e hej het
      have heq : e = f b := by
        rcases mem_union.mp het with her|hem
        · exact hred e (mem_inter.mpr ⟨her,hs' hej⟩)
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hem
        exact congrArg f (zone_owner h.feasible (hsub hi) (hsub hb) (hf i hi).1 (hs' hej))
      exact hn (heq ▸ hej)
    · intro e hef hex
      have hej := fixed_subset j hef
      have hem : e ∈ (R ∪ X) ∩ C.zone b := mem_inter.mpr ⟨mem_union_right _ hex,hs' hej⟩
      exact (hl _ hb).2.2 _ (hreq ⟨e,hem⟩) e hem
        (ne_of_mem_of_not_mem hej hn).symm (hbase e hef)
  obtain ⟨H,ho,hO,hs,hc,htrack⟩ := C.orient_tracked h hlocal
  refine ⟨H,ho,hO,fun e he hm => hr e he (hs e (mem_union_left _ he) hm),
    fun e he hm => hx e he (hc _ he hm),?_⟩
  intro j hj hn
  obtain ⟨b,hb,hjb⟩ := (htrack j hj).resolve_left hn
  rw [← hz b hb] at hjb
  have hnot : f b ∉ support j := by
    intro hm
    have hft : f b ∈ T := mem_union_right _ (mem_image_of_mem _ hb)
    obtain ⟨i,hi,hfi⟩ := mem_biUnion.mp (hs _ hft (support_subset_occupied hj hm))
    exact disjoint_left.mp (C.rest_disjoint h.feasible hi hb) hfi
      (by rw [← hz b hb]; exact (hf b hb).1)
  have hs' : X ∩ support j ⊆ (R ∪ X) ∩ C.zone b :=
    inter_subset_inter subset_union_right hjb
  by_cases hem : (X ∩ support j).Nonempty
  · have hle := (hl b hb).2.1
    have hmem := (hf b hb).2.2 (hem.mono hs')
    have hsub' : X ∩ support j ⊆ ((R ∪ X) ∩ C.zone b).erase (f b) :=
      fun _ he => mem_erase.mpr ⟨ne_of_mem_of_not_mem (mem_inter.mp he).2 hnot,hs' he⟩
    have hcard := card_le_card hsub'
    rw [card_erase_of_mem hmem] at hcard
    omega
  · simp [not_nonempty_iff_eq_empty.mp hem]

end ColorPlan
end Tuza
