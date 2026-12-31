import Tuza.InputEdge
import Tuza.MeetsOrient
import Tuza.Target

/-! # Simultaneous block choices for a transversal

Each requested input avoids the single. If its target is a block, the
whole block avoids the single. One can therefore move the core away from
all the requests and free every chosen red edge at the same time. -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {S : Finset (Sym2 V)}
  {a d d' : Sym2 V} {g : PageGroup (Sym2 V)}
  (C : ColorPlan G F)

def Calls (a d : Sym2 V) : Prop :=
  ∃ g ∈ C.release, a ∈ fixedEdges g ∧ d ∈ closings G g

theorem released_base (hg : g ∈ books (F \ C.B)) (ha : a ∈ C.blue)
    (hbase : a ∈ fixedEdges g) : g ∈ C.release := by
  by_contra hn
  exact (mem_sdiff.mp ha).2 (mem_biUnion.mpr ⟨g,mem_sdiff.mpr ⟨hg,hn⟩,hbase⟩)

theorem calls_unique (h : IsFeasible (triangles G) F) (h₁ : C.Calls a d)
    (h₂ : C.Calls a d') : d = d' := by
  obtain ⟨i,hi,ha,hd⟩ := h₁
  obtain ⟨j,hj,hb,he⟩ := h₂
  obtain ⟨hi,hic⟩ := mem_filter.mp (C.ordinary hi)
  have hj := (mem_filter.mp (C.ordinary hj)).1
  have hiF := (mem_sdiff.mp hi).1
  obtain rfl := h.owner hiF (mem_sdiff.mp hj).1 (fixed_subset _ ha) (fixed_subset _ hb)
  exact card_le_one.mp ((h.valid _ hiF).closings_card hic) _ hd _ he

theorem calls_free (h : IsFeasible (triangles G) F) (hcall : C.Calls a d) :
    d ∉ core (F \ C.B) := by
  obtain ⟨i,hi,ha,hd⟩ := hcall
  obtain ⟨e,he,hne⟩ := C.input i hi
  exact (C.calls_unique h ⟨i,hi,ha,he⟩ ⟨i,hi,ha,hd⟩) ▸ hne

variable (h : IsOptimal (triangles G) F) (hs : {S} ∈ F)
    {p : S → Finset (Sym2 V)} {k f r : S → Sym2 V}
    (hp : C.Transversal S p k) (hr : ∀ i, C.Red (r i))
    (heq : ∀ i, p i = {i.val,f i,r i})

include h hs hp heq in
theorem calls_avoid {i : S} (hcall : C.Calls (f i) d) :
    d ∉ (univ.image p).biUnion id := by
  obtain ⟨a,ha,hf,hd⟩ := hcall
  obtain ⟨ha,hac⟩ := mem_filter.mp (C.ordinary ha)
  intro hm
  obtain ⟨t,ht,hdt⟩ := mem_biUnion.mp hm
  obtain ⟨j,_,rfl⟩ := mem_image.mp ht
  obtain ⟨v,hv,hdv⟩ := common_vertex_in_triangle (hp.2 j).1
    (by simp [heq] : j.val ∈ p j) hdt
  have hh : a ∈ books F := mem_filter.mpr ⟨(mem_sdiff.mp ha).1,hac⟩
  exact h.feasible.input_off_single hs hh hf hd i.property (hp.2 i).1
    (by simp [heq]) (by simp [heq]) hdv ⟨j.val,by simp,hv⟩

include h hs hp hr heq in
theorem split_targets {b : PageGroup (Sym2 V)} (hb : b ∈ C.B) {i j : S}
    (hcall : C.Calls (f i) d) (hd : d ∈ insert (C.extra b) (support b)) :
    r j ∉ insert (C.extra b) (support b) := by
  intro hm
  obtain ⟨v,hv,hvr⟩ := common_vertex_in_triangle (hp.2 j).1
    (by simp [heq] : j.val ∈ p j) (by simp [heq] : r j ∈ p j)
  obtain ⟨g,hg,hf,hdg⟩ := hcall
  have ht := (hp.2 i).1
  rw [heq] at ht
  exact C.target_misses_single h (C.single_ordinary hs) i.property (C.ordinary hg)
    hf (hr i) ht hb hdg hd v ⟨block_endpoint (C.closes _ hb).1 hm hvr,
    ⟨j.val,by simp,hv⟩⟩


include h hs hp hr heq in
theorem expose_tracked :
    ∃ H, IsOptimal (triangles G) H ∧ F \ C.B ⊆ H ∧
      (∀ i, r i ∉ occupied H) ∧ (∀ i d, C.Calls (f i) d → d ∉ core H) ∧
      ∀ j ∈ H, j ∈ F \ C.B ∨ ∃ b ∈ C.B, support j ⊆ insert (C.extra b) (support b) := by
  classical
  let R := univ.image r
  let Y (i : S) := univ.filter (C.Calls (f i))
  let X := univ.biUnion Y
  have hy (i : S) : (Y i).card ≤ 1 := by
    apply card_le_one.mpr
    exact fun _ he _ he' => C.calls_unique h.feasible (mem_filter.mp he).2 (mem_filter.mp he').2
  have hxc : X.card ≤ 3 := by
    apply (card_biUnion_le (s := univ) (t := Y)).trans
    have hh := sum_le_sum (s := univ) (fun i _ => hy i)
    have hc := triangles_triple G _ ((h.feasible.valid _ hs).subset (mem_singleton_self S))
    simpa [hc] using hh
  have local_ok (b) (hb : b ∈ C.B) :
      ∃ j, ValidGroup (triangles G) j ∧ j.card = 2 ∧
        support j ⊆ insert (C.extra b) (support b) ∧ Disjoint (support j) R ∧
        Disjoint (fixedEdges j) X := by
    obtain ⟨hbF,hbc⟩ := mem_filter.mp (C.sub hb)
    have hv := h.feasible.valid b hbF
    have he := (C.closes b hb).1
    by_cases hdis : Disjoint R (insert (C.extra b) (support b))
    · have hns : ¬insert (C.extra b) (support b) ⊆ X := by
        intro hsub
        have := card_le_card hsub
        rw [hv.block_size hbc he] at this
        omega
      obtain ⟨a,ha,han⟩ := not_subset.mp hns
      obtain ⟨j,k,hj,hjc,_,heq,haj⟩ := hv.orient_base hbc he ha
      have hsub : support j ⊆ insert (C.extra b) (support b) := by
        rw [← heq]
        exact subset_insert _ _
      refine ⟨j,hj,hjc,hsub,hdis.symm.mono_left hsub,disjoint_left.mpr fun d hd hdx => ?_⟩
      have hcard := hj.fixed_card (triangles_triple G)
      rw [ite_eq_left hjc] at hcard
      exact han (card_le_one.mp (by omega : (fixedEdges j).card ≤ 1) d hd a haj ▸ hdx)
    · obtain ⟨e,heR,heb⟩ := not_disjoint_iff.mp hdis
      obtain ⟨i,_,rfl⟩ := mem_image.mp heR
      have hi : i.val ∉ insert (C.extra b) (support b) :=
        disjoint_left.mp (C.rest_disjoint h.feasible (C.single_ordinary hs) hb) (by simp)
      obtain ⟨j,hj,hjc,hsub,hd⟩ := hv.orient_away hbc he (hp.2 i).1 (by simp [heq]) hi
      refine ⟨j,hj,hjc,hsub,disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩
      · intro a ha haR
        obtain ⟨l,_,rfl⟩ := mem_image.mp haR
        have tag := C.transversal_red_tag h hp hr heq
        obtain rfl := hp.1 (C.tag_same_block h.feasible hb heb (hsub ha) (tag i) (tag l))
        exact disjoint_left.mp hd ha (by simp [heq])
      · intro d hd hdx
        obtain ⟨l,_,hl⟩ := mem_biUnion.mp hdx
        exact C.split_targets h hs hp hr heq hb (i := l) (mem_filter.mp hl).2
          (hsub (fixed_subset _ hd)) heb
  obtain ⟨H,ho,hsub,ho',hc',htrack⟩ := C.orient_tracked h local_ok
  refine ⟨H,ho,hsub,fun i hm => C.red_out h.feasible (hr i)
    (ho' _ (mem_image_of_mem _ (mem_univ i)) hm),?_,htrack⟩
  intro i d hcall hd
  exact C.calls_free h.feasible hcall (hc' d
    (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hcall⟩⟩) hd)

include h hs hp hr heq in
theorem expose_transversal :
    ∃ H, IsOptimal (triangles G) H ∧ F \ C.B ⊆ H ∧
      (∀ i, r i ∉ occupied H) ∧ (∀ i d, C.Calls (f i) d → d ∉ core H) := by
  obtain ⟨H,ho,hsub,hout,hc,_⟩ := C.expose_tracked h hs hp hr heq
  exact ⟨H,ho,hsub,hout,hc⟩

end Tuza.ColorPlan
