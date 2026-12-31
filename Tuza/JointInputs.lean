import Tuza.TwoRequests
import Tuza.Meets
import Tuza.OneBase

/-! # Two base contacts from a transversal share a target (§3.1) -/
namespace Tuza
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F H : GroupFamily (Sym2 V)} {S : Finset (Sym2 V)} {d e : Sym2 V}
  {a b : PageGroup (Sym2 V)}

theorem IsFeasible.blocked_at (h : IsFeasible (triangles G) H)
    (hd : d ∉ core H) (he : e ∉ core H) (hav : ¬ Avoidable H {d,e}) :
    ∃ z ∈ books H, d ∈ support z ∧ e ∈ support z ∧
      (∀ t ∈ z, d ∈ t ∨ e ∈ t) ∧ (∀ t ∈ z, d ∈ t → e ∉ t) := by
  unfold Avoidable at hav
  push Not at hav
  obtain ⟨z,hz,hall⟩ := hav
  have hh (t) (ht : t ∈ z) : d ∈ t ∨ e ∈ t := by
    obtain ⟨u,hu,hut⟩ := not_disjoint_iff.mp (hall t ht)
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact .inl hut
    · exact .inr hut
  obtain ⟨u,hu,hud⟩ := h.avoid_noncore hd z hz
  obtain ⟨v,hv,hve⟩ := h.avoid_noncore he z hz
  rw [disjoint_singleton_left] at hud hve
  have hdv := (hh v hv).resolve_right hve
  have heu := (hh u hu).resolve_left hud
  have hne : u ≠ v := by rintro rfl; exact hud hdv
  have heq : z = {u,v} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hu (singleton_subset_iff.mpr hv))
    rw [card_pair hne]
    rcases h.valid _ hz with ⟨_,_,rfl⟩|⟨_,_,_,_,_,_,rfl⟩
    · simp
    · exact card_le_two
  refine ⟨z,mem_filter.mpr ⟨hz,by rw [heq,card_pair hne]⟩,subset_support hv hdv,
    subset_support hu heu,hh,?_⟩
  intro t ht
  rw [heq,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl
  · exact fun h' => False.elim (hud h')
  · exact fun _ => hve

namespace ColorPlan
variable (C : ColorPlan G F)
    (h : IsOptimal (triangles G) F) (hs : {S} ∈ F)
    {p : S → Finset (Sym2 V)} {k f r : S → Sym2 V}
    (hp : C.Transversal S p k) (hf : ∀ i, f i ∈ C.blue)
    (hr : ∀ i, C.Red (r i)) (heq : ∀ i, p i = {i.val,f i,r i})
    (ho : IsOptimal (triangles G) H) (hsub : F \ C.B ⊆ H)
    (hout : ∀ i, r i ∉ occupied H) {i j : S}

include h hs hp hf hr heq ho hsub hout in
theorem sources_ne (hij : i ≠ j) (ha : a ∈ C.release)
    (hfa : f i ∈ fixedEdges a) (hfb : f j ∈ fixedEdges b) : a ≠ b := by
  rintro rfl
  obtain ⟨ha,hac⟩ := mem_filter.mp (C.ordinary ha)
  have hcard := (ho.feasible.valid _ (hsub ha)).fixed_card (triangles_triple G)
  rw [ite_eq_left hac] at hcard
  have he := card_le_one.mp (by omega : (fixedEdges a).card ≤ 1) _ hfa _ hfb
  have hd := (C.transversal_packing h hs hp hf hr heq ho hsub hout).1.2
    (mem_image_of_mem p (mem_univ i)) (mem_image_of_mem p (mem_univ j))
    ((C.transversal_injective h hs hp hr heq).ne hij)
  exact disjoint_left.mp hd (by simp [heq] : f i ∈ p i) (by simp [heq,he])

include h hs hp hf hr heq ho hsub hout in
theorem nonavoidable_pair (hinj : C.DistinctInputs) (hij : i ≠ j)
    (hca : C.Calls (f i) d) (hcb : C.Calls (f j) e) : ¬ Avoidable H {d,e} := by
  have hdp := C.calls_avoid h hs hp heq hca
  have hep := C.calls_avoid h hs hp heq hcb
  obtain ⟨a,ha,hfa,hda⟩ := hca
  obtain ⟨b,hb,hfb,heb⟩ := hcb
  have hab := C.sources_ne h hs hp hf hr heq ho hsub hout hij ha hfa hfb
  have hde : d ≠ e := by
    intro hx
    exact disjoint_left.mp (hinj ha hb hab) hda (hx.symm ▸ heb)
  have hpack := (C.transversal_packing h hs hp hf hr heq ho hsub hout).1
  have h₂ : ({p i,p j} : Finset _) ⊆ univ.image p :=
    insert_subset (mem_image_of_mem _ (mem_univ _))
      (singleton_subset_iff.mpr (mem_image_of_mem _ (mem_univ _)))
  have hone := hsub (C.single_ordinary hs)
  obtain ⟨ha,hac⟩ := mem_filter.mp (C.ordinary ha)
  obtain ⟨hb,hbc⟩ := mem_filter.mp (C.ordinary hb)
  have hnew : ({p i,p j} : Finset _).biUnion id ⊆ (univ.image p).biUnion id :=
    biUnion_subset_biUnion_of_subset_left id h₂
  refine ho.blocking_pair (mem_filter.mpr ⟨hsub ha,hac⟩)
    (mem_filter.mpr ⟨hsub hb,hbc⟩) hab hda heb hde (singleton_subset_iff.mpr hone)
    ?_ ?_ (hpack.restrictTo h₂) ?_ (fun hh => hdp (hnew hh)) (fun hh => hep (hnew hh)) ?_
  · intro hm
    rw [mem_singleton.mp hm,card_singleton] at hac
    contradiction
  · intro hm
    rw [mem_singleton.mp hm,card_singleton] at hbc
    contradiction
  · rw [score_single,card_pair ((C.transversal_injective h hs hp hr heq).ne hij)]
  · intro x hx hxo
    simp only [occupied_singleton,support_singleton]
    obtain ⟨t,ht,hxt⟩ := mem_biUnion.mp hx
    change x ∈ t at hxt
    rcases mem_insert.mp ht with rfl | ht
    · rw [heq,mem_insert,mem_insert,mem_singleton] at hxt
      rcases hxt with rfl|rfl|rfl
      · exact .inl i.property
      · exact .inr (.inl hfa)
      · exact False.elim (hout i hxo)
    · rw [mem_singleton.mp ht,heq,mem_insert,mem_insert,mem_singleton] at hxt
      rcases hxt with rfl|rfl|rfl
      · exact .inl j.property
      · exact .inr (.inr hfb)
      · exact False.elim (hout j hxo)

end ColorPlan
end Tuza
