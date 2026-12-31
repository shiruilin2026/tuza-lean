import Tuza.Replacement

/-! # Hard pages when no six-edge local cover exists -/

namespace Tuza
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {L K : GroupFamily (Sym2 V)} {P Q : PageGroup (Sym2 V)}
  {t u v : Finset (Sym2 V)} {e : Sym2 V}

theorem IsOptimal.other_pages (h : IsOptimal (triangles G) L) (hs : K ⊆ L)
    (hn : NoLocal (residual (triangles G) L K) K 6)
    (ht : t ∈ residual (triangles G) L K) (hp : P ∈ touched L t) (hv : v ∈ P)
    (hh : HardPage (residual (triangles G) L K) v) (hhit : ¬Disjoint t v)
    (hw : u ∈ P) (hu : Disjoint t u) (hnd : ¬DoublePage (residual (triangles G) L K) L u)
    (hq : Q ∈ touched L t) (hne : Q ≠ P) :
    HardOpposite (residual (triangles G) L K) t Q ∧
      ∀ z ∈ Q, ¬Disjoint t z → ¬DoublePage (residual (triangles G) L K) L z := by
  let T := residual (triangles G) L K
  have h3 := triangles_triple G
  have htp := (mem_filter.mp hp).1
  have htq := (mem_filter.mp hq).1
  have hsize := (h.avoidable_structure h3 (mem_residual.mp ht).1 (mem_residual.mp ht).2.1).1
  have hl : hardBooks T L t ⊆ (touched L t).erase P := by
    intro g hg
    obtain ⟨hm,ho⟩ := mem_hardBooks.mp hg
    refine mem_erase.mpr ⟨?_,hm⟩
    rintro rfl
    exact hnd ((ho _ hw hu).double h.feasible h3 htp hw)
  have hcap : ((touched L t).erase P).card = 2 := by rw [card_erase_of_mem hp,hsize]
  have hno {i z f} (hi : i ∈ L) (hz : z ∈ i) (hft : f ∈ t) (hfz : f ∈ z)
      (hd : DoublePage T L z) (hne : Necessary T L t f) : False :=
    hnd ((h.double_patch hs hn ht hft hne ⟨i,hi,z,hz,hfz,hd⟩).1 P hp u hw hu)
  obtain ⟨e,he,hev⟩ := not_disjoint_iff.mp hhit
  have hen := hno htp hv he hev (hh.double h.feasible h3 htp hv)
  have hcard : (t.erase e).card = 2 := by rw [card_erase_of_mem he,h3 _ (mem_residual.mp ht).1]
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < (t.erase e).card)
  have hh' := h.local_threshold h3 hs hn ht (t.erase e)
    (not_disjoint_iff.mpr ⟨a,(mem_erase.mp ha).2,ha⟩) (fun f hf hnf =>
      mem_erase.mpr ⟨fun heq => hen (heq ▸ hnf),hf⟩)
  have heq := eq_of_subset_of_card_le hl (by
    change ((touched L t).erase P).card ≤ (hardBooks (residual (triangles G) L K) L t).card
    omega)
  constructor
  · have hmem : Q ∈ hardBooks T L t := by rw [heq]; exact mem_erase.mpr ⟨hne,hq⟩
    exact (mem_hardBooks.mp hmem).2
  intro z hz htz hd
  obtain ⟨f,hf,hfz⟩ := not_disjoint_iff.mp htz
  have hfn := hno htq hz hf hfz hd
  have hfe : f ≠ e := fun he' => hne (h.feasible.owner htq htp (subset_support hz hfz)
    (he' ▸ subset_support hv hev))
  have hd' : ((t.erase e).erase f).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hfe,hf⟩),hcard]
  obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0 < ((t.erase e).erase f).card)
  have hle := h.local_threshold h3 hs hn ht ((t.erase e).erase f)
    (not_disjoint_iff.mpr ⟨b,(mem_erase.mp (mem_erase.mp hb).2).2,hb⟩)
    (fun a ha hna => mem_erase.mpr ⟨fun heq => hfn (heq ▸ hna),
      mem_erase.mpr ⟨fun heq => hen (heq ▸ hna),ha⟩⟩)
  change hardBooks (residual (triangles G) L K) L t = _ at heq
  rw [heq] at hle
  omega

/-- No hard page can be opposite a nondouble page. Two disjoint triangles
using the hard page would require opposite pages of a second book. -/
theorem IsOptimal.hard_faces_double (h : IsOptimal (triangles G) L) (hs : K ⊆ L)
    (hn : NoLocal (residual (triangles G) L K) K 6) (hp : P ∈ L) (hv : v ∈ P)
    (hh : HardPage (residual (triangles G) L K) v) (hw : u ∈ P) :
    DoublePage (residual (triangles G) L K) L u := by
  by_contra hnd
  have h3 := triangles_triple G
  obtain ⟨t,ht,z,hz,hd,htv,hzv⟩ := h.hard_pair hp hv hh
  have hpt : P ∈ touched L t := mem_filter.mpr
    ⟨hp,fun h' => htv (h'.mono_right (subset_support hv))⟩
  have hpz : P ∈ touched L z := mem_filter.mpr
    ⟨hp,fun h' => hzv (h'.mono_right (subset_support hv))⟩
  have hne : v ≠ u := fun he => hnd (he ▸ hh.double h.feasible h3 hp hv)
  have hgc := (mem_filter.mp ((h.avoidable_structure h3 (mem_residual.mp ht).1
    (mem_residual.mp ht).2.1).2.1 hpt)).2
  have hp' : ({v,u} : PageGroup (Sym2 V)) = P :=
    eq_of_subset_of_card_le (insert_subset hv (singleton_subset_iff.mpr hw))
      (by rw [card_pair hne,hgc])
  have hpair : {v,u} ∈ L := hp' ▸ hp
  obtain ⟨e,he,hev⟩ := not_disjoint_iff.mp htv
  obtain ⟨f,hf,hfv⟩ := not_disjoint_iff.mp hzv
  have htu := h.spoke_miss ht hpair he hev
  have hzu := h.spoke_miss hz hpair hf hfv
  have hshare : ¬Disjoint (touched K z) (touched K t) := by
    rw [← h.feasible.touched_eq hs (mem_residual.mp hz).2.2,
      ← h.feasible.touched_eq hs (mem_residual.mp ht).2.2]
    exact not_disjoint_iff.mpr ⟨P,hpz,hpt⟩
  obtain ⟨Q,hq,hop⟩ := h.opposite_hit h3 hs ht hz hd hshare
  have hqp : Q ≠ P := by rintro rfl; exact hop _ hw htu hzu
  obtain ⟨i,hi,hti⟩ := (mem_residual.mp ht).2.1 _ (mem_filter.mp hq).1
  have hzi := hop i hi hti
  have hqz : Q ∈ touched L z := mem_filter.mpr
    ⟨(mem_filter.mp hq).1,fun he => hzi (he.mono_right (subset_support hi))⟩
  have hhard := (h.other_pages hs hn ht hpt hv hh htv hw htu hnd hq hqp).1 i hi hti
  exact (h.other_pages hs hn hz hpz hv hh hzv hw hzu hnd hqz hqp).2 i hi hzi
    (hhard.double h.feasible h3 (mem_filter.mp hq).1 hi)

/-- A hard opposite gives a double page on the used side. -/
theorem IsOptimal.on_double_of_hard (h : IsOptimal (triangles G) L) (hs : K ⊆ L)
    (hn : NoLocal (residual (triangles G) L K) K 6)
    (ht : t ∈ residual (triangles G) L K) (hg : P ∈ touched L t)
    (ho : HardOpposite (residual (triangles G) L K) t P) (he : e ∈ support P) :
    OnDouble (residual (triangles G) L K) L e := by
  have hp := (mem_filter.mp hg).1
  obtain ⟨v,hv,hd⟩ := (mem_residual.mp ht).2.1 P hp
  obtain ⟨u,hu,heu⟩ := mem_biUnion.mp he
  exact ⟨P,hp,u,hu,heu,h.hard_faces_double hs hn hp hv (ho v hv hd) hu⟩

theorem IsOptimal.no_necessary_double (h : IsOptimal (triangles G) L) (hs : K ⊆ L)
    (hn : NoLocal (residual (triangles G) L K) K 6)
    (ht : t ∈ residual (triangles G) L K) (he : e ∈ t)
    (hd : OnDouble (residual (triangles G) L K) L e) :
    ¬Necessary (residual (triangles G) L K) L t e := by
  intro hnec
  obtain ⟨i,hi,ho,f,_,hfi,hnd⟩ := (h.double_patch hs hn ht he hnec hd).2
  exact hnd (h.on_double_of_hard hs hn ht hi ho hfi)

/-- Every opposite page is hard. Otherwise, buying one triangle edge for
each nonhard book and covering the three opposite pages costs at most six. -/
theorem IsOptimal.all_opposite (h : IsOptimal (triangles G) L) (hs : K ⊆ L)
    (hn : NoLocal (residual (triangles G) L K) K 6)
    (ht : t ∈ residual (triangles G) L K) (hg : P ∈ touched L t) :
    HardOpposite (residual (triangles G) L K) t P := by
  let A := hardBooks (residual (triangles G) L K) L t
  have ha : A ⊆ touched L t := hardBooks_subset _ _ _
  have hal : A ⊆ L := Subset.trans ha (filter_subset _ _)
  have h3 := triangles_triple G
  have hsize := (h.avoidable_structure h3 (mem_residual.mp ht).1 (mem_residual.mp ht).2.1).1
  have hcount : A.card ≤ (t ∩ occupied A).card := by
    have hsub : A ⊆ touched A t := fun _ hi =>
      mem_filter.mpr ⟨hi,(mem_filter.mp (ha hi)).2⟩
    exact (card_le_card hsub).trans ((h.feasible.mono hal).card_touched t)
  have hd : ∀ e ∈ t, Necessary (residual (triangles G) L K) L t e → e ∈ t \ occupied A := by
    intro e he hnec
    refine mem_sdiff.mpr ⟨he,fun hm => ?_⟩
    obtain ⟨i,hi,hei⟩ := mem_biUnion.mp hm
    have ho := (mem_hardBooks.mp hi).2
    exact h.no_necessary_double hs hn ht he (h.on_double_of_hard hs hn ht (ha hi) ho hei) hnec
  have hzero : t \ occupied A = ∅ := by
    by_contra hne
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hne
    have hlo := h.local_threshold h3 hs hn ht (t \ occupied A)
      (not_disjoint_iff.mpr ⟨x,(mem_sdiff.mp hx).1,hx⟩) hd
    change 6 < (t \ occupied A).card + 3 + A.card at hlo
    have he := card_sdiff_add_card_inter t (occupied A)
    have := h3 _ (mem_residual.mp ht).1
    omega
  obtain ⟨x,hx⟩ := h3.ne (mem_residual.mp ht).1
  have hlo := h.local_threshold h3 hs hn ht {x}
    (not_disjoint_iff.mpr ⟨x,hx,mem_singleton_self _⟩) (fun e he hnec =>
      False.elim ((notMem_empty e) (hzero ▸ hd e he hnec)))
  rw [card_singleton] at hlo
  change 6 < 1 + 3 + A.card at hlo
  have heq := eq_of_subset_of_card_le ha (by omega)
  exact (mem_hardBooks.mp (show P ∈ A from heq ▸ hg)).2

theorem IsOptimal.every_hard (h : IsOptimal (triangles G) L) (hs : K ⊆ L)
    (hn : NoLocal (residual (triangles G) L K) K 6)
    (ht : t ∈ residual (triangles G) L K) (hg : P ∈ touched L t) (hv : v ∈ P) :
    HardPage (residual (triangles G) L K) v := by
  have ho := h.all_opposite hs hn ht hg
  by_cases hd : Disjoint t v
  · exact ho v hv hd
  obtain ⟨u,hu,hug,huv,_⟩ := h.swap_hard (triangles_triple G) ht hg hv hd ho
  exact h.all_opposite hs hn hu hug _ hv huv

theorem IsOptimal.no_necessary (h : IsOptimal (triangles G) L) (hs : K ⊆ L)
    (hn : NoLocal (residual (triangles G) L K) K 6)
    (ht : t ∈ residual (triangles G) L K) (he : e ∈ t) :
    ¬Necessary (residual (triangles G) L K) L t e := by
  obtain ⟨i,hi,hei⟩ := mem_biUnion.mp ((mem_residual.mp ht).2.2 he)
  have hit : i ∈ touched L t := mem_filter.mpr ⟨hs hi,not_disjoint_iff.mpr ⟨_,he,hei⟩⟩
  exact h.no_necessary_double hs hn ht he
    (h.on_double_of_hard hs hn ht hit (h.all_opposite hs hn ht hit) hei)

end Tuza
