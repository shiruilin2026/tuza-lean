import Tuza.Turn
import Tuza.Repeated
import Tuza.MeetsExchange

/-!
# Two source rotations in one exchange (§3)

A source which is itself a target can keep one rotated page. That
request is then internal and is removed from the external requests.
The argument also covers a cycle of two sources.
-/
namespace Tuza
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F D : GroupFamily (Sym2 V)} {P : Finset (Finset (Sym2 V))}
  {g b : PageGroup (Sym2 V)} {d e : Sym2 V}

theorem ValidGroup.turn_past (hv : ValidGroup (triangles G) g) (hc : g.card = 2)
    (hd : d ∈ closings G g) (hne : d ≠ e) :
    ∃ j, ValidGroup (triangles G) j ∧ support j ⊆ insert d (support g) ∧
      Disjoint (support j) (fixedEdges g) ∧ e ∉ support j ∧
      4 ≤ score {j} + (if e ∈ support g then 1 else 0) := by
  obtain ⟨j,hj,hsc,hfix,hsub,hdis⟩ := hv.turn hc hd
  by_cases he : e ∈ support j
  · have he' := (mem_insert.mp (hsub he)).resolve_left (Ne.symm hne)
    have ha : ∃ u ∈ j, e ∉ u := by
      by_contra! hall
      have hm := mem_fixed_iff.mpr ⟨he,hall⟩
      rw [hfix,mem_singleton] at hm
      exact hne hm.symm
    obtain ⟨u,hu,heu⟩ := ha
    refine ⟨{u},.inl ⟨_,hj.subset hu,rfl⟩,?_,?_,?_,?_⟩
    · rw [support_singleton]
      exact Subset.trans (subset_support hu) hsub
    · rw [support_singleton]
      exact hdis.mono_left (subset_support hu)
    · simpa using heu
    · rw [score_single,ite_eq_left he']
  · refine ⟨j,hj,hsub,hdis,he,?_⟩
    rw [hsc,score_unit,ite_eq_left hc]
    omega

omit [Fintype V] in
private theorem two_charge {A B L : Finset (Sym2 V)}
    (ha : Disjoint A L) (hb : Disjoint B L) :
    ({d,e} ∩ L).card + (if d ∈ A then 1 else 0) + (if e ∈ B then 1 else 0) ≤ 2 := by
  by_cases hd : d ∈ A
  · have hm : d ∉ L := disjoint_left.mp ha hd
    have hs : ({d,e} ∩ L) ⊆ {e} := by
      intro a h
      obtain ⟨h₁,h₂⟩ := mem_inter.mp h
      exact (mem_insert.mp h₁).resolve_left fun he => hm (he ▸ h₂)
    have hh := card_le_card hs
    rw [card_singleton] at hh
    by_cases he : e ∈ B
    · have hn : e ∉ L := disjoint_left.mp hb he
      have heq : ({d,e} ∩ L) = ∅ := eq_empty_iff_forall_notMem.mpr fun a h =>
        hn (mem_singleton.mp (hs h) ▸ (mem_inter.mp h).2)
      simp [heq,he,hd]
    · rw [ite_eq_left hd,ite_eq_right he]
      omega
  · rw [ite_eq_right hd]
    by_cases he : e ∈ B
    · have hn : e ∉ L := disjoint_left.mp hb he
      have hs : ({d,e} ∩ L) ⊆ {d} := by
        intro a h
        obtain ⟨h₁,h₂⟩ := mem_inter.mp h
        exact mem_singleton.mpr ((mem_insert.mp h₁).resolve_right fun h' =>
          hn (mem_singleton.mp h' ▸ h₂))
      have hh := card_le_card hs
      rw [card_singleton] at hh
      rw [ite_eq_left he]
      omega
    · rw [ite_eq_right he,Nat.add_zero]
      exact (card_le_card inter_subset_left).trans card_le_two


/-- Two rotated books and an inserted packing force the two external
requests onto one group where no page avoids both. -/
theorem IsOptimal.blocking_pair (h : IsOptimal (triangles G) F)
    (hg : g ∈ books F) (hb : b ∈ books F) (hgb : g ≠ b)
    (hd : d ∈ closings G g) (he : e ∈ closings G b) (hne : d ≠ e)
    (hs : D ⊆ F) (hgd : g ∉ D) (hbd : b ∉ D)
    (hp : IsPacking (triangles G) P) (hc : score D + 3 ≤ 3 * P.card)
    (hdp : d ∉ P.biUnion id) (hep : e ∉ P.biUnion id)
    (hin : ∀ a ∈ P.biUnion id, a ∈ occupied F →
      a ∈ occupied D ∨ a ∈ fixedEdges g ∨ a ∈ fixedEdges b) :
    ¬Avoidable F {d,e} := by
  intro hav
  have h3 := triangles_triple G
  obtain ⟨hg,hgc⟩ := mem_filter.mp hg
  obtain ⟨hb,hbc⟩ := mem_filter.mp hb
  obtain ⟨j,hj,hjsub,hjf,hje,hjp⟩ := (h.feasible.valid _ hg).turn_past hgc hd hne
  obtain ⟨k,hk,hksub,hkf,hkd,hkp⟩ := (h.feasible.valid _ hb).turn_past hbc he hne.symm
  have hdis := h.feasible.disjoint hg hb hgb
  have hjk : Disjoint (support j) (support k) := by
    refine disjoint_left.mpr ?_
    intro a ha ha'
    have h₁ := (mem_insert.mp (hjsub ha)).resolve_left (fun hh => hkd (hh ▸ ha'))
    have h₂ := (mem_insert.mp (hksub ha')).resolve_left (fun hh => hje (hh ▸ ha))
    exact disjoint_left.mp hdis h₁ h₂
  have hgd' : Disjoint (support g) (occupied D) :=
    (disjoint_biUnion_right _ _ _).mpr fun i hi =>
      h.feasible.disjoint hg (hs hi) (fun hh => hgd (hh.symm ▸ hi))
  have hbd' : Disjoint (support b) (occupied D) :=
    (disjoint_biUnion_right _ _ _).mpr fun i hi =>
      h.feasible.disjoint hb (hs hi) (fun hh => hbd (hh.symm ▸ hi))
  have hpj : Disjoint (P.biUnion id) (support j) := by
    refine disjoint_left.mpr ?_
    intro a ha he'
    have hh := (mem_insert.mp (hjsub he')).resolve_left (fun heq => hdp (heq ▸ ha))
    rcases hin _ ha (support_subset_occupied hg hh) with hm|hm|hm
    · exact disjoint_left.mp hgd' hh hm
    · exact disjoint_left.mp hjf he' hm
    · exact disjoint_left.mp hdis hh (fixed_subset _ hm)
  have hpk : Disjoint (P.biUnion id) (support k) := by
    refine disjoint_left.mpr ?_
    intro a ha he'
    have hh := (mem_insert.mp (hksub he')).resolve_left (fun heq => hep (heq ▸ ha))
    rcases hin _ ha (support_subset_occupied hb hh) with hm|hm|hm
    · exact disjoint_left.mp hbd' hh hm
    · exact disjoint_left.mp hdis (fixed_subset _ hm) hh
    · exact disjoint_left.mp hkf he' hm
  obtain ⟨h₁,hs₁⟩ := hj.feasible.paste_score h3 hk.feasible (by simpa using hjk)
  obtain ⟨h₂,hs₂⟩ := hp.feasible.paste_score h3 h₁ (by
    rw [occupied_allSingles,occupied_union,occupied_singleton,occupied_singleton]
    exact disjoint_union_right.mpr ⟨hpj,hpk⟩)

  let R : GroupFamily (Sym2 V) := {g} ∪ ({b} ∪ D)
  have hR : R ⊆ F := union_subset (singleton_subset_iff.mpr hg)
    (union_subset (singleton_subset_iff.mpr hb) hs)
  have hcost : score R = score D + 8 := by
    unfold R
    rw [score_union (disjoint_singleton_left.mpr (by simp [hgb,hgd])),
      score_union (disjoint_singleton_left.mpr hbd),score_unit,score_unit,
      ite_eq_left hgc,ite_eq_left hbc]
    omega
  have hrest := h.feasible.disjoint_parts hR
  have hgR : g ∈ R := by simp [R]
  have hbR : b ∈ R := by simp [R]
  have hDR : D ⊆ R := Subset.trans subset_union_right subset_union_right
  have hav' : Avoidable (F \ R) ({d,e} ∩ occupied (F \ R)) := by
    intro a ha
    obtain ⟨t,ht,hdt⟩ := hav a (mem_sdiff.mp ha).1
    exact ⟨t,ht,hdt.mono_left inter_subset_left⟩
  have hh := h.exchange_avoidable h3 hR h₂ hav' (by
    intro a ha ho
    refine mem_inter.mpr ⟨?_,ho⟩
    rw [occupied_union,occupied_allSingles,occupied_union,occupied_singleton,
      occupied_singleton,mem_union,mem_union] at ha
    have hn : a ∉ occupied R := fun hm => disjoint_left.mp hrest hm ho
    rcases ha with ha|ha|ha
    · rcases hin _ ha (occupied_mono sdiff_subset ho) with hm|hm|hm
      · exact False.elim (hn (occupied_mono hDR hm))
      · exact False.elim (hn (support_subset_occupied hgR (fixed_subset _ hm)))
      · exact False.elim (hn (support_subset_occupied hbR (fixed_subset _ hm)))
    · exact mem_insert.mpr (.inl ((mem_insert.mp (hjsub ha)).resolve_right
        fun hm => hn (support_subset_occupied hgR hm)))
    · exact mem_insert_of_mem (mem_singleton.mpr ((mem_insert.mp (hksub ha)).resolve_right
        fun hm => hn (support_subset_occupied hbR hm))))
  have hm := two_charge (d := d) (e := e)
    (hrest.mono_left (support_subset_occupied hbR))
    (hrest.mono_left (support_subset_occupied hgR))
  rw [hs₂,hs₁,score_allSingles,hcost] at hh
  omega

end Tuza
