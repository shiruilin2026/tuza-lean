import Tuza.TwoRequests

/-!
# A base contact and a spoke contact on distinct demands (§4.1)

Replace the single by the two disjoint contacts and rotate the source.
If the source also supplies the spoke, keep only the rotated page that
avoids the spoke. This costs one point and removes one external request.
In either case the exchange gains at least one point if all remaining
groups can avoid the requests.
-/

namespace Tuza
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {H : GroupFamily (Sym2 V)} {b : PageGroup (Sym2 V)}
  {S T U : Finset (Sym2 V)} {e e' f g r r' d : Sym2 V}
  (h : IsOptimal (triangles G) H) (hs : {S} ∈ H) (hb : b ∈ books H)
  (hd : d ∈ closings G b) (hf : f ∈ fixedEdges b)
  (ht : T ∈ triangles G) (hu : U ∈ triangles G) (hdis : Disjoint T U)
  (he : e ∈ S) (he' : e' ∈ S) (hT : T = {e,f,r}) (hU : U = {e',g,r'})
  (hr : r ∉ occupied H) (hr' : r' ∉ occupied H) (hdT : d ∉ T) (hdU : d ∉ U)

include h hs hb hd hf ht hu hdis he he' hT hU hr hr' hdT hdU

/-- A blocking group exists outside the two groups being replaced. -/
theorem IsOptimal.spoke_blocked_rest : ¬Avoidable (H \ {{S},b}) {d,g} := by
  intro hav
  have h3 := triangles_triple G
  obtain ⟨hbH,hbc⟩ := mem_filter.mp hb
  have hsb : {S} ≠ b := by rintro rfl; simp at hbc
  have hsb' : Disjoint S (support b) := by
    simpa using (show Disjoint (support {S}) (support b) from h.feasible.disjoint hs hbH hsb)
  have hdg : d ≠ g := fun heq => hdU (by rw [hU,heq]; simp)
  obtain ⟨j,hj,hsub,hfix,hg,hsc⟩ := (h.feasible.valid _ hbH).turn_past hbc hd hdg
  have hfree {A : Finset (Sym2 V)} (hda : d ∉ A) {a} (ha : a ∈ A)
      (haj : a ∈ support j) : a ∈ support b :=
    (mem_insert.mp (hsub haj)).resolve_left (fun hh => hda (hh ▸ ha))
  have htj : Disjoint T (support j) := by
    refine disjoint_left.mpr fun a ha haj => ?_
    have hab := hfree hdT ha haj
    rw [hT,mem_insert,mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact disjoint_left.mp hsb' he hab
    · exact disjoint_left.mp hfix haj hf
    · exact hr (support_subset_occupied hbH hab)
  have huj : Disjoint U (support j) := by
    refine disjoint_left.mpr fun a ha haj => ?_
    have hab := hfree hdU ha haj
    rw [hU,mem_insert,mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact disjoint_left.mp hsb' he' hab
    · exact hg haj
    · exact hr' (support_subset_occupied hbH hab)
  have hvT : ValidGroup (triangles G) {T} := .inl ⟨T,ht,rfl⟩
  have hvU : ValidGroup (triangles G) {U} := .inl ⟨U,hu,rfl⟩
  obtain ⟨h₁,hscore₁⟩ := hvT.feasible.paste_score h3 hvU.feasible (by simpa using hdis)
  obtain ⟨h₂,hscore₂⟩ := h₁.paste_score h3 hj.feasible (by
    rw [occupied_union]
    simpa using disjoint_union_left.mpr ⟨htj,huj⟩)
  let R : GroupFamily (Sym2 V) := {{S},b}
  have hR : R ⊆ H := insert_subset hs (singleton_subset_iff.mpr hbH)
  have hscore : score R = 7 := by
    have hR' : R = {{S}} ∪ {b} := by simp [R]
    rw [hR',score_union (disjoint_singleton_left.mpr (by simpa using hsb)),
      score_single,score_unit,ite_eq_left hbc]
  have hrest := h.feasible.disjoint_parts hR
  have hbs : support b ⊆ occupied R := support_subset_occupied (by simp [R])
  have hss : S ⊆ occupied R := IsFeasible.single_sub (by simp [R])
  let X := {d,g} ∩ occupied (H \ R)
  have hav' : Avoidable (H \ R) X := by
    intro i hi
    obtain ⟨v,hv,hv'⟩ := hav i hi
    exact ⟨v,hv,hv'.mono_left inter_subset_left⟩
  have hcost := h.exchange_avoidable h3 hR h₂ hav' (by
    intro a ha hao
    refine mem_inter.mpr ⟨?_,hao⟩
    have hn : a ∉ occupied R := disjoint_right.mp hrest hao
    have haH := in_old_support hao
    rw [occupied_union,occupied_union,occupied_singleton,occupied_singleton,
      occupied_singleton,support_singleton,support_singleton,mem_union,mem_union] at ha
    rcases ha with (ha|ha)|ha
    · rw [hT,mem_insert,mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact False.elim (hn (hss he))
      · exact False.elim (hn (hbs (fixed_subset _ hf)))
      · contradiction
    · rw [hU,mem_insert,mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact False.elim (hn (hss he'))
      · exact mem_insert_of_mem (mem_singleton_self _)
      · contradiction
    · exact mem_insert.mpr (.inl ((mem_insert.mp (hsub ha)).resolve_right fun hm => hn (hbs hm))))
  have hcharge : X.card + (if g ∈ support b then 1 else 0) ≤ 2 := by
    by_cases hgb : g ∈ support b
    · have hx : X ⊆ {d} := by
        intro a ha
        obtain ⟨ha,hao⟩ := mem_inter.mp ha
        refine mem_singleton.mpr ((mem_insert.mp ha).resolve_right fun hag => ?_)
        exact disjoint_left.mp hrest (hbs hgb) (mem_singleton.mp hag ▸ hao)
      have hc := card_le_card hx
      rw [card_singleton] at hc
      rw [ite_eq_left hgb]
      omega
    · rw [ite_eq_right hgb,Nat.add_zero]
      exact (card_le_card inter_subset_left).trans card_le_two
  rw [hscore₂,hscore₁,score_single,score_single,hscore] at hcost
  omega

theorem IsOptimal.spoke_blocked : ¬Avoidable H {d,g} := by
  intro hav
  exact h.spoke_blocked_rest hs hb hd hf ht hu hdis he he' hT hU hr hr' hdT hdU
    (fun i hi => hav i (mem_sdiff.mp hi).1)

end Tuza
