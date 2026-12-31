import Tuza.Contacts
import Tuza.Blocks
import Tuza.Rotate

/-! # Triangles using an exterior edge, basic coloring (§§2 and 4) -/
namespace Tuza
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F K F' : GroupFamily (Sym2 V)} {g : PageGroup (Sym2 V)}
  {T S : Finset (Sym2 V)} {e f r : Sym2 V}

theorem mem_fixed_iff {E : Type*} [DecidableEq E] {i : PageGroup E} {a : E} :
    a ∈ fixedEdges i ↔ a ∈ support i ∧ ∀ t ∈ i, a ∈ t := by
  simp only [fixedEdges,mem_filter]

theorem endpoints_of_two (ht : T ∈ triangles G) (h : 2 ≤ (T ∩ support g).card)
    (he : e ∈ T) {x : V} (hx : x ∈ e) : OnGroup g x := by
  obtain ⟨a,b,c,_,_,_,rfl⟩ := (mem_triangles G).mp ht
  by_contra hn
  have hsmall (y z w : V) (hy : x = y) (hte : tri a b c = tri y z w) :
      (tri a b c ∩ support g).card ≤ 1 := by
    subst y
    have hsub : tri a b c ∩ support g ⊆ {s(z,w)} := by
      rw [hte]
      intro d hd
      obtain ⟨hd,hm⟩ := mem_inter.mp hd
      simp only [tri,mem_insert,mem_singleton] at hd
      rcases hd with rfl|rfl|rfl
      · exact False.elim (hn ⟨_,hm,by simp⟩)
      · simp
      · exact False.elim (hn ⟨_,hm,by simp⟩)
    simpa only [card_singleton] using card_le_card hsub
  rcases endpoint_of_tri he hx with hx|hx|hx
  · exact (by omega : ¬(tri a b c ∩ support g).card ≤ 1) (hsmall a b c hx rfl)
  · exact (by omega : ¬(tri a b c ∩ support g).card ≤ 1) (hsmall b c a hx (tri_rotate _ _ _))
  · exact (by omega : ¬(tri a b c ∩ support g).card ≤ 1)
      (hsmall c a b hx (tri_rotate c a b).symm)

theorem IsFeasible.external_inter (h : IsFeasible (triangles G) F)
    (ht : T ∈ triangles G) (hr : r ∈ T) (hout : r ∉ extended G F) (hg : g ∈ F) :
    (T ∩ support g).card ≤ 1 := by
  by_contra! hlt
  have hh {x} (hx : x ∈ r) := endpoints_of_two ht hlt hr hx
  have hn : r ∉ support g := fun he => hout (mem_union_left _ (support_subset_occupied hg he))
  by_cases hc : g.card = 2
  · have hclose := mem_closings.mpr ⟨triangle_subset_edges G ht hr,hn,fun _ hx => hh hx⟩
    have hcore : r ∉ core F := fun he => hout (mem_union_left _ (core_subset F he))
    exact hout (mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr
      ⟨g,mem_filter.mpr ⟨hg,hc⟩,hclose⟩,hcore⟩))
  rcases h.valid g hg with ⟨u,hu,rfl⟩ | ⟨u,_,v,_,hne,_,rfl⟩
  · obtain ⟨a,b,c,_,_,_,rfl⟩ := (mem_triangles G).mp hu
    induction r using Sym2.ind with | h x y =>
    have hne := (show G.Adj x y from triangle_subset_edges G ht hr).ne
    have hm (z) (hz : z ∈ s(x,y)) : z = a ∨ z = b ∨ z = c := by
      obtain ⟨d,hd,hz'⟩ := hh hz
      rw [support_singleton] at hd
      exact endpoint_of_tri hd hz'
    rw [support_singleton] at hn
    exact hn (edge_of_endpoints (hm x (by simp)) (hm y (by simp)) hne)
  · exact hc (card_pair hne)

/-- If every page meets an exterior triangle, the contact edge belongs to
all the pages. -/
theorem IsFeasible.common_edge (h : IsFeasible (triangles G) F)
    (ht : T ∈ triangles G) (hr : r ∈ T) (hout : r ∉ extended G F) (hg : g ∈ F)
    (hh : ∀ u ∈ g, ¬Disjoint T u) : ∃ e ∈ T, e ∈ fixedEdges g := by
  obtain ⟨u,hu⟩ := (h.valid g hg).nonempty
  obtain ⟨e,he,he'⟩ := not_disjoint_iff.mp (hh u hu)
  have hm := subset_support hu he'
  refine ⟨e,he,?_⟩
  rw [mem_fixed_iff]
  refine ⟨hm,?_⟩
  intro v hv
  obtain ⟨f,hf,hf'⟩ := not_disjoint_iff.mp (hh v hv)
  have heq := card_le_one.mp (h.external_inter ht hr hout hg) e
    (mem_inter.mpr ⟨he,hm⟩) f (mem_inter.mpr ⟨hf,subset_support hv hf'⟩)
  exact heq.symm ▸ hf'


/-- If one partner edge lies on a book, the other page can be kept. -/
theorem IsFeasible.partner (h : IsFeasible (triangles G) F)
    (ht : T ∈ triangles G) (hr : r ∈ T) (hout : r ∉ extended G F)
    (hd : Disjoint T (bases (F \ K))) (hs : {S} ∈ F) (he : e ∈ S)
    (heT : e ∈ T) (hf : f ∈ occupied (F \ K)) (hfT : f ∈ T)
    (hne : e ≠ f) (heq : T = {e,f,r}) : f ∉ S ∧ HasPartner (F \ {{S}}) T := by
  have hfn : f ∉ S := fun hfs => hne (card_le_one.mp (h.external_inter ht hr hout hs)
    e (mem_inter.mpr ⟨heT,by simpa using he⟩) f (mem_inter.mpr ⟨hfT,by simpa using hfs⟩))
  obtain ⟨i,hi,hfi⟩ := mem_biUnion.mp hf
  have hiF := (mem_sdiff.mp hi).1
  have hine : i ≠ {S} := by
    intro heq'
    rw [heq',support_singleton] at hfi
    exact hfn hfi
  refine ⟨hfn,i,mem_sdiff.mpr ⟨hiF,by simpa using hine⟩,⟨?_,?_⟩,?_⟩
  · exact le_antisymm (h.external_inter ht hr hout hiF)
      (card_pos.mpr ⟨f,mem_inter.mpr ⟨hfT,hfi⟩⟩)
  · intro hic
    by_contra! hall
    obtain ⟨a,ha,ha'⟩ := h.common_edge ht hr hout hiF hall
    exact disjoint_left.mp hd ha (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,hic⟩,ha'⟩)
  · intro j hj hji
    have hjF := (mem_sdiff.mp hj).1
    have hjs : j ≠ {S} := by simpa using (mem_sdiff.mp hj).2
    have he' : e ∈ support {S} := by simpa using he
    have hro : r ∉ occupied F := fun hr' => hout (mem_union_left _ hr')
    rw [heq]
    refine disjoint_left.mpr ?_
    intro a ha ha'
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact disjoint_left.mp (h.disjoint hjF hs hjs) ha' he'
    · exact disjoint_left.mp (h.disjoint hjF hiF hji) ha' hfi
    · exact hro (support_subset_occupied hjF ha')


omit [Fintype V] in
theorem in_old_support {a : Sym2 V} (ha : a ∈ occupied (F \ K)) : a ∈ occupied F := by
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp ha
  exact support_subset_occupied (mem_sdiff.mp hi).1 he

/-- In the basic coloring a triangle outside the enlarged support
and avoiding the compulsory bases yields one of the recorded demands. -/
theorem IsOptimal.basic_contact (h : IsOptimal (triangles G) F) (hK : K ⊆ books F)
    {extra : PageGroup (Sym2 V) → Sym2 V}
    (hex : ∀ g ∈ K, extra g ∈ closings G g ∧ extra g ∉ occupied F)
    (hinj : Set.InjOn extra ↑K) (ht : T ∈ triangles G) (hr : r ∈ T)
    (hout : r ∉ extended G F) (hd : Disjoint T (bases (F \ K))) :
    ∃ S : Finset (Sym2 V), {S} ∈ F ∧ ∃ e ∈ S, ∃ f ∈ occupied F,
      e ≠ f ∧ T = {e,f,r} ∧ BasicInc G F S e r := by
  obtain ⟨F',ho,hsub,hint,_,hkeep⟩ := h.rotate_blocks hK hex hinj ht hr hout
  have hro : r ∉ occupied F := fun h => hout (mem_union_left _ h)
  have hro' : r ∉ occupied F' := fun h => hro (in_old_support
    (mem_inter.mp (hint ▸ mem_inter.mpr ⟨h,hr⟩ : r ∈ occupied (F \ K) ∩ T)).1)
  have hle : (T ∩ occupied F').card ≤ 2 := by
    have hs : T ∩ occupied F' ⊆ T.erase r := by
      intro x hx
      exact mem_erase.mpr ⟨ne_of_mem_of_not_mem (mem_inter.mp hx).2 hro',(mem_inter.mp hx).1⟩
    apply (card_le_card hs).trans
    rw [card_erase_of_mem hr,triangles_triple G _ ht]
  obtain ⟨g,hg,hall⟩ := ho.meets_all_pages (triangles_triple G) ht hle
  obtain ⟨u,hu⟩ := (ho.feasible.valid g hg).nonempty
  have hg' := hkeep g hg (fun hd => hall u hu (hd.mono_right (subset_support hu)))
  obtain ⟨e,he,he'⟩ := h.feasible.common_edge ht hr hout (mem_sdiff.mp hg').1 hall
  have hne : g.card ≠ 2 := fun hc => disjoint_left.mp hd he
    (mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨hg',hc⟩,he'⟩)
  obtain ⟨S,rfl⟩ : ∃ S, g = {S} := by
    rcases ho.feasible.valid g hg with ⟨S,_,rfl⟩ | ⟨t,_,v,_,htv,_,rfl⟩
    · exact ⟨S,rfl⟩
    · exact False.elim (hne (card_pair htv))
  rw [fixed_single] at he'
  have htwo := ho.single_two (triangles_triple G) hg he' ht he
  have hpf : ∃ f ∈ T ∩ occupied F', e ≠ f := by
    by_contra! hn
    have hs : T ∩ occupied F' ⊆ {e} :=
      fun x hx => mem_singleton.mpr (hn x hx).symm
    have := card_le_card hs
    rw [card_singleton] at this
    omega
  obtain ⟨f,hf,hef⟩ := hpf
  obtain ⟨hfT,hf'⟩ := mem_inter.mp hf
  have hfK := (mem_inter.mp (hint ▸ mem_inter.mpr ⟨hf',hfT⟩ : f ∈ occupied (F \ K) ∩ T)).1
  have hfr := ne_of_mem_of_not_mem hf' hro'
  have her := ne_of_mem_of_not_mem (IsFeasible.single_sub hg he') hro'
  have heq : T = {e,f,r} := (eq_of_subset_of_card_le
    (insert_subset he (insert_subset hfT (singleton_subset_iff.mpr hr)))
    (by simp [triangles_triple G T ht,card_insert_of_notMem,hef,hfr,her])).symm
  have hs := (mem_sdiff.mp hg').1
  obtain ⟨hn,hp⟩ := h.feasible.partner ht hr hout hd hs he' he hfK hfT hef heq
  exact ⟨S,hs,e,he',f,in_old_support hfK,hef,heq,hro,f,in_old_support hfK,
    hn,heq ▸ ht,heq ▸ hp⟩

end Tuza
