import Tuza.MarkedContacts
import Tuza.Tags

/-! # Transversals with no partner on a released base
All their red edges can be avoided by one simultaneous reorientation.
The obstruction for the basic cut then applies to the reoriented optimum. -/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F H : GroupFamily (Sym2 V)} {S : Finset (Sym2 V)} {e f r : Sym2 V}
  (C : ColorPlan G F)

theorem lift_incidence (h : IsFeasible (triangles G) F) (hH : IsFeasible (triangles G) H)
    (hs : {S} ∈ F \ C.B) (hsub : F \ C.B ⊆ H)
    (he : e ∈ S) (hf : f ∈ occupied (F \ C.B) \ bases (F \ C.B))
    (hr : C.Red r) (hout : r ∉ occupied H) (ht : {e,f,r} ∈ triangles G) :
    BasicInc G H S e r := by
  obtain ⟨hfo,hfb⟩ := mem_sdiff.mp hf
  have hne : e ≠ f := by
    rintro rfl
    have ht3 := triangles_triple G _ ht
    rw [insert_idem] at ht3
    have hle : ({e,r} : Finset (Sym2 V)).card ≤ 2 := card_le_two
    omega
  have hfn : f ∉ S := by
    intro hfs
    apply hne
    exact card_le_one.mp (C.red_inter h ht (by simp) hr hs) _ (mem_inter.mpr
      ⟨by simp,by simpa using he⟩) _ (mem_inter.mpr ⟨by simp,by simpa using hfs⟩)
  obtain ⟨g,hg,hfg⟩ := mem_biUnion.mp hfo
  have hgH := hsub hg
  have hsH := hsub hs
  have hgs : g ≠ {S} := by
    rintro rfl
    exact hfn (by simpa using hfg)
  have hes : e ∈ support {S} := by simpa using he
  have hno : e ∉ support g := fun he' => disjoint_left.mp (hH.disjoint hgH hsH hgs) he' hes
  refine ⟨hout,f,support_subset_occupied hgH hfg,hfn,ht,g,
    mem_sdiff.mpr ⟨hgH,by simpa using hgs⟩,⟨?_,?_⟩,?_⟩
  · exact le_antisymm (C.red_inter h ht (by simp) hr hg)
      (card_pos.mpr ⟨f,mem_inter.mpr ⟨by simp,hfg⟩⟩)
  · intro hc
    have hn : ¬∀ u ∈ g, f ∈ u := fun hh => hfb (mem_biUnion.mpr
      ⟨g,mem_filter.mpr ⟨hg,hc⟩,mem_fixed_iff.mpr ⟨hfg,hh⟩⟩)
    push Not at hn
    obtain ⟨u,hu,hfu⟩ := hn
    refine ⟨u,hu,disjoint_left.mpr ?_⟩
    intro a ha hau
    have hag : a ∈ support g := mem_biUnion.mpr ⟨u,hu,hau⟩
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact hno hag
    · exact hfu hau
    · exact hout (support_subset_occupied hgH hag)
  · intro j hj hjg
    obtain ⟨hjH,hns⟩ := mem_sdiff.mp hj
    have hjs : j ≠ {S} := by simpa using hns
    refine disjoint_left.mpr ?_
    intro a ha haj
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact disjoint_left.mp (hH.disjoint hjH hsH hjs) haj hes
    · exact disjoint_left.mp (hH.disjoint hjH hgH hjg) haj hfg
    · exact hout (support_subset_occupied hjH haj)


/-- Every transversal in the full coloring uses a released base. -/
theorem no_spoke_transversal (h : IsOptimal (triangles G) F) (hs : {S} ∈ F \ C.B)
    {k f r : S → Sym2 V} (hk : Function.Injective k) (hr : ∀ a, C.Red (r a))
    (ht : ∀ a, C.TagKey (r a) (k a))
    (hf : ∀ a, f a ∈ occupied (F \ C.B) \ bases (F \ C.B))
    (hp : ∀ a, {a.val, f a, r a} ∈ triangles G) : False := by
  let X := univ.image r
  have hu : Function.Injective r := by
    intro a b hab
    apply hk
    exact C.tag_unique h.feasible (ht a) (hab.symm ▸ ht b)
  have hlocal : ∀ i ∈ C.B, ∃ j, ValidGroup (triangles G) j ∧ j.card = 2 ∧
      support j ⊆ insert (C.extra i) (support i) ∧ Disjoint (support j) X := by
    intro i hi
    obtain ⟨hiF,hi2⟩ := mem_filter.mp (C.sub hi)
    have hv := h.feasible.valid _ hiF
    by_cases hh : ∃ a, r a ∈ insert (C.extra i) (support i)
    · obtain ⟨a,ha⟩ := hh
      have he : a.val ∉ insert (C.extra i) (support i) :=
        disjoint_left.mp (C.rest_disjoint h.feasible hs hi) (by simp)
      obtain ⟨j,hj,hc,hsub,hd⟩ := hv.orient_away hi2 (C.closes _ hi).1 (hp a)
        (mem_insert_self _ _) he
      refine ⟨j,hj,hc,hsub,disjoint_left.mpr ?_⟩
      intro e he' hem
      obtain ⟨b,_,rfl⟩ := mem_image.mp hem
      obtain rfl := hk (C.tag_same_block h.feasible hi ha (hsub he') (ht a) (ht b))
      exact disjoint_left.mp hd he' (by simp)
    · refine ⟨i,hv,hi2,subset_insert _ _,disjoint_left.mpr ?_⟩
      intro e he hem
      obtain ⟨a,_,rfl⟩ := mem_image.mp hem
      exact hh ⟨a,mem_insert_of_mem he⟩
  obtain ⟨H,ho,hsub,hout,_⟩ := C.orient h X hlocal
  refine ho.no_basic_transversal (hsub hs) ⟨r,hu,?_⟩
  intro a
  exact C.lift_incidence h.feasible ho.feasible hs hsub a.property (hf a) (hr a)
    (fun hm => C.red_out h.feasible (hr a) (hout _ (mem_image_of_mem _ (mem_univ a)) hm)) (hp a)

end Tuza.ColorPlan
