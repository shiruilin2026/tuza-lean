import Tuza.Exterior
import Tuza.Residual

/-! # Reduction to the ordinary books in §11 -/
namespace Tuza
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F B : GroupFamily (Sym2 V)} {g : PageGroup (Sym2 V)}
  {T : Finset (Sym2 V)} {e : Sym2 V}

/-- If an avoidable triangle touched an augmented block, reorienting just
that block would leave it avoidable with fewer than three touched groups. -/
theorem IsOptimal.avoid_block (h : IsOptimal (triangles G) F) (hg : g ∈ books F)
    (he : e ∈ closings G g) (hfree : e ∉ occupied F)
    (ht : T ∈ triangles G) (ha : Avoidable F T) : Disjoint T (support g) := by
  have h3 := triangles_triple G
  have hgf := (mem_filter.mp hg).1
  have hgc := (mem_filter.mp hg).2
  obtain ⟨hc,_,hocc⟩ := h.avoidable_structure h3 ht ha
  have hsub : T ⊆ occupied F := Subset.trans hocc (occupied_mono (filter_subset _ _))
  have hex : ∃ r ∈ T, r ∉ insert e (support g) := by
    by_contra! hin
    have hs : touched F T ⊆ {g} := by
      intro j hj
      obtain ⟨hj',hh⟩ := mem_filter.mp hj
      obtain ⟨r,hr,hm⟩ := not_disjoint_iff.mp hh
      have hr' : r ∈ support g :=
        (mem_insert.mp (hin r hr)).resolve_left (ne_of_mem_of_not_mem (hsub hr) hfree)
      rw [mem_singleton]
      exact by_contra fun hn => disjoint_left.mp (h.feasible.disjoint hj' hgf hn) hm hr'
    have := card_le_card hs
    rw [card_singleton] at this
    omega
  obtain ⟨r,hr,hout⟩ := hex
  obtain ⟨i,hv,hi,hinside,hd⟩ := (h.feasible.valid _ hgf).orient_away hgc he ht hr hout
  have hdis : Disjoint (occupied {i}) (occupied (F \ {g})) := by
    rw [occupied_singleton]
    apply Disjoint.mono_left hinside
    rw [disjoint_insert_left]
    exact ⟨fun hn => hfree (occupied_mono sdiff_subset hn),h.feasible.disjoint_rest hgf⟩
  have hnew := h.exchange_optimal h3 (singleton_subset_iff.mpr hgf) hv.feasible hdis
    (by simp [score,books,filter_eq_self.mpr,hi,hgc]) (by simp)
  have ha' : Avoidable ({i} ∪ (F \ {g})) T := by
    intro j hj
    rcases mem_union.mp hj with hj|hj
    · obtain rfl := mem_singleton.mp hj
      obtain ⟨u,hu⟩ := hv.nonempty
      exact ⟨_,hu,hd.symm.mono_right (subset_support hu)⟩
    · exact ha _ (mem_sdiff.mp hj).1
  have hc' := (hnew.avoidable_structure h3 ht ha').1
  have hle : touched ({i} ∪ (F \ {g})) T ⊆ (touched F T).erase g := by
    intro j hj
    obtain ⟨hj,hh⟩ := mem_filter.mp hj
    rcases mem_union.mp hj with hj|hj
    · obtain rfl := mem_singleton.mp hj
      exact False.elim (hh hd.symm)
    · obtain ⟨hm,hn⟩ := mem_sdiff.mp hj
      exact mem_erase.mpr ⟨by simpa using hn,mem_filter.mpr ⟨hm,hh⟩⟩
  by_contra hh
  have hcard := card_le_card hle
  rw [card_erase_of_mem (show g ∈ touched F T from mem_filter.mpr ⟨hgf,hh⟩)] at hcard
  omega

theorem IsOptimal.missed_ordinary (h : IsOptimal (triangles G) F) (hb : B ⊆ books F)
    {extra : PageGroup (Sym2 V) → Sym2 V}
    (hex : ∀ g ∈ B, extra g ∈ closings G g ∧ extra g ∉ occupied F)
    (ht : T ∈ triangles G) (hd : Disjoint T (core F ∪ supplement G F)) :
    T ⊆ occupied (books F \ B) := by
  have ha : Avoidable F T := fun _ hg => h.feasible.avoiding ht hd hg
  obtain ⟨_,hs,hocc⟩ := h.avoidable_structure (triangles_triple G) ht ha
  refine Subset.trans hocc (occupied_mono ?_)
  intro i hi
  exact mem_sdiff.mpr ⟨hs hi,fun hm => (mem_filter.mp hi).2
    (h.avoid_block (hb hm) (hex _ hm).1 (hex _ hm).2 ht ha)⟩

/-- The remaining geometric premise concerns only residual subfamilies.
The reduction of all missed graph triangles to these subfamilies is proved. -/
theorem IsOptimal.deterministic_six_of_dichotomy (h : IsOptimal (triangles G) F)
    (hb : B ⊆ books F) {extra : PageGroup (Sym2 V) → Sym2 V}
    (hex : ∀ g ∈ B, extra g ∈ closings G g ∧ extra g ∉ occupied F)
    (hd : ResidualDichotomy (triangles G) F (books F \ B)) :
    coveringNumber G + 2 * (books F).card ≤ 3 * F.card + (supplement G F).card +
      6 * (packingNumber G - F.card) :=
  h.feasible.deterministic_six sdiff_subset hd (fun _ => h.missed_ordinary hb hex)

end Tuza
