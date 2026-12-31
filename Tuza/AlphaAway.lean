import Tuza.AdjacentFrame

/-! # The red end on the single lies outside the target (§4.1)

A vertex of the target off the input sees an endpoint of that input
by a spoke. The corresponding spoke of the source would complete a
triangle with the exposed red edge.
-/

namespace Tuza
open Finset Sym2

section
variable {E : Type*} [DecidableEq E] {H : Finset (Finset E)}
  {F : GroupFamily E} {i j : PageGroup E} {e f r : E}

/-- Two spokes of different books cannot complete a triangle with an
unoccupied third edge. -/
theorem IsOptimal.spokes_close (h : IsOptimal H F) (h3 : TripleSystem H)
    (ht : {e,f,r} ∈ H) (hi : i ∈ F) (hj : j ∈ F) (hne : i ≠ j)
    (he : e ∈ support i) (hf : f ∈ support j)
    (hen : e ∉ fixedEdges i) (hfn : f ∉ fixedEdges j) : r ∈ occupied F := by
  by_contra hn
  have hsub : {e,f,r} ∩ occupied F ⊆ ({e,f} : Finset E) := by
    intro a ha
    obtain ⟨ha,ha'⟩ := mem_inter.mp ha
    simp only [mem_insert,mem_singleton] at ha ⊢
    exact ha.imp_right fun ha => ha.resolve_right (fun har => hn (har ▸ ha'))
  obtain ⟨k,hk,hall⟩ := h.meets_all_pages h3 ht ((card_le_card hsub).trans card_le_two)
  have hit (t) (htk : t ∈ k) : e ∈ t ∨ f ∈ t := by
    obtain ⟨a,ha,hat⟩ := not_disjoint_iff.mp (hall t htk)
    have hm := hsub (mem_inter.mpr ⟨ha,support_subset_occupied hk (subset_support htk hat)⟩)
    rw [mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl
    · exact .inl hat
    · exact .inr hat
  by_cases hki : k = i
  · subst k
    exact hen (mem_filter.mpr ⟨he,fun t hti => (hit t hti).resolve_right
      (fun hft => hne (h.feasible.owner hk hj (subset_support hti hft) hf))⟩)
  have hfj (t) (htk : t ∈ k) : f ∈ t := (hit t htk).resolve_left
    (fun het => hki (h.feasible.owner hk hi (subset_support htk het) he))
  obtain ⟨t,htk⟩ := (h.feasible.valid _ hk).nonempty
  obtain rfl := h.feasible.owner hk hj (subset_support htk (hfj t htk)) hf
  exact hfn (mem_filter.mpr ⟨hf,hfj⟩)

end

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {S : Finset (Sym2 V)}
    {b k : PageGroup (Sym2 V)} {d : Sym2 V} {β α u : V}

/-- In a book, a vertex off any supported edge is connected to one
of its endpoints by a nonfixed edge. -/
theorem ValidGroup.spoke_to_edge (hv : ValidGroup (triangles G) k) (hc : k.card = 2)
    (hd : d ∈ support k) (ha : OnGroup k α) (han : α ∉ d) :
    ∃ z ∈ d, s(α,z) ∈ support k ∧ s(α,z) ∉ fixedEdges k := by
  obtain ⟨a,b,x,y,rfl,_,hint⟩ := hv.shape hc
  obtain ⟨hab,hbx,hxa⟩ := tri_distinct (hv.subset (by simp : tri a b x ∈ _))
  obtain ⟨_,hby,hya⟩ := tri_distinct (hv.subset (by simp : tri a b y ∈ _))
  rw [fixed_pair,hint]
  rw [on_pair] at ha
  simp only [support_pair,mem_union,tri_edges,mem_insert,mem_singleton] at hd
  by_contra! hn
  have no (z : V) (hz : z ∈ d) : s(α,z) ∉ support {tri a b x,tri a b y} ∨
      s(α,z) = s(a,b) :=
    or_iff_not_imp_left.mpr (fun h => mem_singleton.mp (hn z hz (not_not.mp h)))
  have ha' := no a
  have hb' := no b
  have hx' := no x
  have hy' := no y
  rcases hd with (rfl|rfl|rfl)|(rfl|rfl|rfl) <;>
    simp only [support_pair,mem_union,tri_edges,mem_insert,mem_singleton,Sym2.eq_iff,
      Sym2.mem_iff] at han ha' hb' hx' hy' <;> grind only

namespace Adjacent.Side

/-- The endpoint of the red edge on the single is absent from the target. -/
theorem alpha_away (A : Side G F S b k β α u d)
    (h : IsOptimal (triangles G) F) (hs : {S} ∈ F) (hk : k ∈ books F) :
    ¬ OnGroup k α := by
  intro ha
  have hnot : α ∉ d := fun hm => A.input_away h.feasible hs hm
    ⟨s(β,α),by simpa using A.demand,by simp⟩
  obtain ⟨hk,hkc⟩ := mem_filter.mp hk
  obtain ⟨hb,hbc⟩ := mem_filter.mp A.source
  have hv := h.feasible.valid _ hb
  obtain ⟨z,hzd,haz,haz'⟩ := (h.feasible.valid _ hk).spoke_to_edge hkc A.target ha hnot
  have huz := (hv.base_to_tip hbc A.base A.closing (by simp : u ∈ s(β,u)) hzd).2
  have hbz := (hv.base_to_tip hbc A.base A.closing (by simp : β ∈ s(β,u)) hzd).1
  have huz' : s(u,z) ∉ fixedEdges b := by
    intro hm
    have hc := hv.fixed_card (triangles_triple G)
    rw [ite_eq_left hbc] at hc
    have heq := card_le_one.mp (show (fixedEdges b).card ≤ 1 by omega) _ A.base _ hm
    rw [Sym2.eq_iff] at heq
    grind only
  have hkb : k ≠ b := by
    rintro rfl
    exact (mem_closings.mp A.closing).2.1 A.target
  have ht : tri α z u ∈ triangles G := triangle_mem G
    (h.feasible.support_edge hk haz) (show G.Adj u z from h.feasible.support_edge hb huz).symm
    (show G.Adj α u from triangle_subset_edges G A.contact (by simp [tri] : s(α,u) ∈ _)).symm
  rw [tri_edges,Sym2.eq_swap (a := z) (b := u)] at ht
  exact A.red (h.spokes_close (triangles_triple G) ht hk hb hkb haz huz haz' huz')

end Adjacent.Side
end Tuza
