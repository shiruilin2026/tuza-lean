import Tuza.Structured
import Tuza.Requests

/-!
# Two base contacts on different demands (§4.1)

Expose just the two chosen red edges. Blocks receiving inputs miss
the single, so they can choose a base different from either input.
The two-contact trade then forces a common target with no free page.
The geometric exchange on that target gives opposite inputs.
-/

namespace Tuza
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T U X : Finset (Sym2 V)} {b : PageGroup (Sym2 V)}
  {e e' f g r s k l d a : Sym2 V}

namespace ColorPlan

/-- No edge of any triangle meeting a demand can be in a target block
of this base contact. -/
theorem Calls.block_misses (hcall : C.Calls f d) (h : IsOptimal (triangles G) F)
    (hs : {S} ∈ F) (he : e ∈ S) (hr : C.Red r) (ht : {e,f,r} ∈ triangles G)
    (hb : b ∈ C.B) (hd : d ∈ C.zone b)
    (hu : U ∈ triangles G) (he' : e' ∈ S) (heu : e' ∈ U) (hsu : s ∈ U) :
    s ∉ C.zone b := by
  obtain ⟨i,hi,hfi,hdi⟩ := hcall
  intro hsb
  obtain ⟨v,hv,hv'⟩ := common_vertex_in_triangle hu heu hsu
  rw [zone,ite_eq_left hb] at hd hsb
  exact C.target_misses_single h (C.single_ordinary hs) he (C.ordinary hi) hfi hr ht hb hdi hd v
    ⟨block_endpoint (C.closes _ hb).1 hsb hv',e',by simpa using he',hv⟩

variable (C)

/-- Expose edges in two different classes. Requests outside the two
classes need only stay off the new bases. -/
theorem expose_two_classes (h : IsOptimal (triangles G) F)
    (hr : r ∉ occupied (F \ C.B)) (hs : s ∉ occupied (F \ C.B))
    (hkr : C.Tag r k) (hls : C.Tag s l) (hkl : k ≠ l)
    (hc : X.card < 6) (hX : ∀ x ∈ X, x ∉ core (F \ C.B))
    (hsep : ∀ b ∈ C.B, ∀ x ∈ X, x ∈ C.zone b → r ∉ C.zone b ∧ s ∉ C.zone b) :
    ∃ H, IsOptimal (triangles G) H ∧ F \ C.B ⊆ H ∧
      r ∉ occupied H ∧ s ∉ occupied H ∧ (∀ x ∈ X, x ∉ core H) ∧
      ∀ j ∈ H, j ∈ F \ C.B ∨ ∃ b ∈ C.B, support j ⊆ C.zone b := by
  let R : Finset (Sym2 V) := {r,s}
  have hloc (b) (hb : b ∈ C.B) :
      ∃ j, ValidGroup (triangles G) j ∧ j.card = 2 ∧
        support j ⊆ insert (C.extra b) (support b) ∧ Disjoint (support j) R ∧
        Disjoint (fixedEdges j) X := by
    obtain ⟨hbF,hcB⟩ := mem_filter.mp (C.sub hb)
    have hv := h.feasible.valid _ hbF
    have he := (C.closes _ hb).1
    have hz : C.zone b = insert (C.extra b) (support b) := by rw [zone,ite_eq_left hb]
    by_cases hd : Disjoint R (C.zone b)
    · have hn : ¬ C.zone b ⊆ X := by
        intro hsub
        have hle := card_le_card hsub
        rw [hz,hv.block_size hcB he] at hle
        omega
      obtain ⟨x,hxz,hxn⟩ := not_subset.mp hn
      rw [hz] at hxz hd
      obtain ⟨j,y,hj,hcJ,_,heq,hfx⟩ := hv.orient_base hcB he hxz
      have hjsub : support j ⊆ insert (C.extra b) (support b) := by
        rw [← heq]
        exact subset_insert _ _
      refine ⟨j,hj,hcJ,hjsub,hd.symm.mono_left hjsub,disjoint_left.mpr ?_⟩
      intro z hf hX'
      have hcard := hj.fixed_card (triangles_triple G)
      rw [ite_eq_left hcJ] at hcard
      exact hxn (card_le_one.mp (by omega : (fixedEdges j).card ≤ 1) _ hf _ hfx ▸ hX')
    obtain ⟨x,hx,hxz⟩ := not_disjoint_iff.mp hd
    have hone : (R ∩ C.zone b).card ≤ 1 := by
      have ht := (C.tag_separation h.feasible hkr hls hkl).2 b hb
      rw [← hz] at ht
      refine card_le_one.mpr ?_
      intro y hy z hz'
      simp only [R,mem_inter,mem_insert,mem_singleton] at hy hz'
      grind only
    obtain ⟨j,hj,hcJ,hsub,hn,_⟩ := hv.omit_opposite hcB he (hz ▸ hxz)
    have hjsub : support j ⊆ C.zone b := by rwa [hz]
    refine ⟨j,hj,hcJ,hsub,disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩
    · intro y hy hyR
      have heq := card_le_one.mp hone _ (mem_inter.mpr ⟨hyR,hjsub hy⟩) _
        (mem_inter.mpr ⟨hx,hxz⟩)
      exact hn (heq ▸ hy)
    · intro y hy hyX
      obtain ⟨hnr,hns⟩ := hsep b hb y hyX (hjsub (fixed_subset _ hy))
      simp only [R,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact hnr hxz
      · exact hns hxz
  obtain ⟨H,ho,hsub,hout,hcore,htrack⟩ := C.orient_tracked h hloc
  refine ⟨H,ho,hsub,fun hm => hr (hout r (by simp [R]) hm),
    fun hm => hs (hout s (by simp [R]) hm),fun x hx hm => hX x hx (hcore _ hx hm),?_⟩
  intro j hj
  rcases htrack j hj with hm|⟨b,hb,hsb⟩
  · exact .inl hm
  · exact .inr ⟨b,hb,by rwa [zone,ite_eq_left hb]⟩

end ColorPlan

/-- Two distinct requests on a single with exposed, different red edges
give a packing. Avoiding their closings would allow a score-improving
exchange, removing the single and turning the two sources. -/
theorem IsOptimal.two_contact_obstruction {A B : PageGroup (Sym2 V)}
    (ho : IsOptimal (triangles G) H) (hs : {S} ∈ H)
    (he : e ∈ S) (he' : e' ∈ S) (hne : e ≠ e')
    (ht : T ∈ triangles G) (hu : U ∈ triangles G) (hT : T = {e,f,r}) (hU : U = {e',g,s})
    (hr : r ∉ occupied H) (hz : s ∉ occupied H) (hrs : r ≠ s)
    (hA : A ∈ books H) (hB : B ∈ books H)
    (hf : f ∈ fixedEdges A) (hg : g ∈ fixedEdges B)
    (hd : d ∈ closings G A) (ha : a ∈ closings G B) (hinj : A ≠ B → d ≠ a) :
    Disjoint T U ∧ ¬ Avoidable H {d,a} := by
  obtain ⟨hAH,hAc⟩ := mem_filter.mp hA
  obtain ⟨hBH,hBc⟩ := mem_filter.mp hB
  have hAS : A ≠ {S} := by rintro rfl; simp at hAc
  have hBS : B ≠ {S} := by rintro rfl; simp at hBc
  have hds : Disjoint S (support A) := by
    rw [← support_singleton S]
    exact ho.feasible.disjoint hs hAH hAS.symm
  have hgs : Disjoint S (support B) := by
    rw [← support_singleton S]
    exact ho.feasible.disjoint hs hBH hBS.symm
  have hfout : f ∉ S := disjoint_right.mp hds (fixed_subset _ hf)
  have hgout : g ∉ S := disjoint_right.mp hgs (fixed_subset _ hg)
  have hfg : f ≠ g := by
    intro hfg
    apply ho.no_common_partner_edge hs he he' hne hfout hr hz hrs (hT ▸ ht)
    rw [hfg]
    exact hU ▸ hu
  have hdis : Disjoint T U := by
    have heH := IsFeasible.single_sub hs he
    have heH' := IsFeasible.single_sub hs he'
    have hfH := support_subset_occupied hAH (fixed_subset _ hf)
    have hgH := support_subset_occupied hBH (fixed_subset _ hg)
    refine disjoint_left.mpr ?_
    intro x hx hy
    rw [hT,mem_insert,mem_insert,mem_singleton] at hx
    rw [hU,mem_insert,mem_insert,mem_singleton] at hy
    grind only
  refine ⟨hdis,?_⟩
  have hvA := ho.feasible.valid _ hAH
  have hvB := ho.feasible.valid _ hBH
  have hAB : A ≠ B := by
    rintro rfl
    have hcard := hvA.fixed_card (triangles_triple G)
    rw [ite_eq_left hAc] at hcard
    exact hfg (card_le_one.mp (by omega : (fixedEdges A).card ≤ 1) _ hf _ hg)
  have het : e ∈ T := by simp [hT]
  have heu : e' ∈ U := by simp [hU]
  have htu : T ≠ U := fun heq => disjoint_left.mp hdis het (heq ▸ het)
  have hpack : IsPacking (triangles G) {T,U} := by
    refine ⟨insert_subset ht (singleton_subset_iff.mpr hu),?_⟩
    intro t ht u hu hn
    simp only [mem_coe,mem_insert,mem_singleton] at ht hu
    rcases ht with rfl|rfl <;> rcases hu with rfl|rfl
    · exact absurd rfl hn
    · exact hdis
    · exact hdis.symm
    · exact absurd rfl hn
  have hS := (ho.feasible.valid _ hs).subset (mem_singleton_self S)
  have hmiss {Z x} (hZ : Z ∈ triangles G) (hx : x ∈ S) (hxz : x ∈ Z) : d ∉ Z :=
    hvA.closing_misses hAc hf hd hS hds ht (by simp [hT]) he het hZ hx hxz
  have hmiss' {Z x} (hZ : Z ∈ triangles G) (hx : x ∈ S) (hxz : x ∈ Z) : a ∉ Z :=
    hvB.closing_misses hBc hg ha hS hgs hu (by simp [hU]) he' heu hZ hx hxz
  refine ho.blocking_pair hA hB hAB hd ha (hinj hAB) (singleton_subset_iff.mpr hs)
    (fun hm => hAS (mem_singleton.mp hm)) (fun hm => hBS (mem_singleton.mp hm))
    hpack ?_ ?_ ?_ ?_
  · rw [score_single,card_pair htu]
  · simp [hmiss ht he het,hmiss hu he' heu]
  · simp [hmiss' ht he het,hmiss' hu he' heu]
  · intro x hx hxo
    simp only [occupied_singleton,support_singleton]
    simp only [biUnion_insert,singleton_biUnion,id_eq,mem_union,hT,hU,mem_insert,
      mem_singleton] at hx
    grind only

namespace ColorPlan
variable (C)
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs) (hs : {S} ∈ F)
    (he : e ∈ S) (he' : e' ∈ S) (hne : e ≠ e')
    (ht : T ∈ triangles G) (hu : U ∈ triangles G) (hT : T = {e,f,r}) (hU : U = {e',g,s})
    (hf : C.Calls f d) (hg : C.Calls g a) (hr : C.Red r) (hz : C.Red s)
    (hkr : C.Tag r k) (hls : C.Tag s l) (hkl : k ≠ l)

include h hinj hs he he' hne ht hu hT hU hf hg hr hz hkr hls hkl

/-- Two contacts on different edges in distinct classes force paired
inputs and bases with no common endpoint. -/
theorem two_base_contacts_apart : C.Paired d a ∧ Apart f g := by
  have ht' : {e,f,r} ∈ triangles G := hT ▸ ht
  have hu' : {e',g,s} ∈ triangles G := hU ▸ hu
  have hsep (b) (hb : b ∈ C.B) (x) (hx : x ∈ ({d,a} : Finset (Sym2 V)))
      (hxz : x ∈ C.zone b) : r ∉ C.zone b ∧ s ∉ C.zone b := by
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact ⟨hf.block_misses h hs he hr ht' hb hxz ht' he (by simp) (by simp),
        hf.block_misses h hs he hr ht' hb hxz hu' he' (by simp) (by simp)⟩
    · exact ⟨hg.block_misses h hs he' hz hu' hb hxz ht' he (by simp) (by simp),
        hg.block_misses h hs he' hz hu' hb hxz hu' he' (by simp) (by simp)⟩
  have hfree (x) (hx : x ∈ ({d,a} : Finset (Sym2 V))) : x ∉ core (F \ C.B) := by
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact C.calls_free h.feasible hf
    · exact C.calls_free h.feasible hg
  obtain ⟨H,ho,hsub,hrH,hsH,hc,htrack⟩ := C.expose_two_classes h
    (C.red_out h.feasible hr) (C.red_out h.feasible hz) hkr hls hkl
    (X := {d,a}) (lt_of_le_of_lt card_le_two (by decide)) hfree hsep
  have hd : d ∉ core H := hc _ (by simp)
  have ha : a ∉ core H := hc _ (by simp)
  have hsing := hsub (C.single_ordinary hs)
  obtain ⟨A,hA,hfA,hdA⟩ := hf
  obtain ⟨B,hB,hgB,haB⟩ := hg
  have lift (x) (hx : x ∈ C.release) : x ∈ books H :=
    mem_filter.mpr ⟨hsub (mem_filter.mp (C.ordinary hx)).1,(mem_filter.mp (C.ordinary hx)).2⟩
  have hne' (hAB : A ≠ B) : d ≠ a :=
    fun heq => disjoint_left.mp (hinj hA hB hAB) hdA (heq.symm ▸ haB)
  obtain ⟨hdis,hav⟩ := ho.two_contact_obstruction hsing he he' hne ht hu hT hU hrH hsH
    (C.tag_separation h.feasible hkr hls hkl).1 (lift _ hA) (lift _ hB) hfA hgB hdA haB hne'
  obtain ⟨z,hz,hdz,haz,hall,_⟩ := ho.feasible.blocked_at hd ha hav
  have hzt := (mem_filter.mp hz).1
  have hgeo := ho.opposite_inputs hsing ht hu hdis he he' hT hU hrH hsH (lift _ hA) (lift _ hB)
    hfA hgB hdA haB hz (fun hx => hd (mem_biUnion.mpr ⟨z,hzt,hx⟩))
    (fun hx => ha (mem_biUnion.mpr ⟨z,hzt,hx⟩)) hall
  refine ⟨⟨hgeo.1,?_⟩,hgeo.2⟩
  rcases htrack z hzt with hzo|⟨b,hb,hsub⟩
  · obtain ⟨hzo,hn⟩ := mem_sdiff.mp hzo
    exact ⟨z,mem_filter.mpr ⟨hzo,(mem_filter.mp hz).2⟩,by simpa [zone,hn] using hdz,
      by simpa [zone,hn] using haz⟩
  · exact ⟨b,C.sub hb,hsub hdz,hsub haz⟩

/-- Lemma 4.1(2), the case of two base contacts. -/
theorem two_base_contacts : C.Paired d a :=
  (C.two_base_contacts_apart h hinj hs he he' hne ht hu hT hU hf hg hr hz hkr hls hkl).1

end ColorPlan
end Tuza
