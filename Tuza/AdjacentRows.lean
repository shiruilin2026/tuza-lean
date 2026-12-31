import Tuza.AdjacentTrade

/-! # The two rows of the adjacent-input table and the common-base exchange -/

namespace Tuza.Adjacent
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)}
    {u v w r s a b x y : V}

abbrev pairBook (a b x y : V) : PageGroup (Sym2 V) := {tri a b x,tri a b y}

def Away (u a b x y : V) : Prop := u ≠ a ∧ u ≠ b ∧ u ≠ x ∧ u ≠ y

def Off (r u v w : V) : Prop := r ≠ u ∧ r ≠ v ∧ r ≠ w

theorem corners (h : IsFeasible (triangles G) F) (ht : pairBook a b x y ∈ books F) :
    a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ x ≠ y := by
  obtain ⟨ht,hc⟩ := mem_filter.mp ht
  have hv := h.valid _ ht
  obtain ⟨hab,hbx,hxa⟩ := tri_distinct (hv.subset (by simp [pairBook] : tri a b x ∈ _))
  obtain ⟨_,hby,hya⟩ := tri_distinct (hv.subset (by simp [pairBook] : tri a b y ∈ _))
  exact ⟨hab,hxa.symm,hya.symm,hbx,hby,by rintro rfl; simp [pairBook] at hc⟩

variable (h : IsOptimal (triangles G) F)
    (hs : {tri u v w} ∈ F) (hg : pairBook u r a x ∈ F) (hi : pairBook v s a y ∈ F)
    (ht : pairBook a b x y ∈ books F)
    (hu : Away u a b x y) (hv : Away v a b x y) (hw : Off w a x y)
    (hr : Away r a b x y) (hz : Away s a b x y)
    (hro : Off r u v w) (hso : Off s u v w) (hrs : r ≠ s)

include h hs hg hi ht hu hv hw hr hz hro hso hrs in
/-- Contacts on uw and vw. The edge uv is available for the first new single. -/
theorem row_one
    (h₁ : tri u w r ∈ triangles G) (h₂ : tri v w s ∈ triangles G)
    (hr₁ : s(w,r) ∉ occupied F) (hr₂ : s(w,s) ∉ occupied F) : False := by
  have hk := (mem_filter.mp ht).1
  let U := insert s(w,r) (insert s(w,s)
    (tri u v w ∪ support (pairBook u r a x) ∪ support (pairBook v s a y) ∪
      support (pairBook a b x y)))
  have hU : ∀ d ∈ U, d ∈ G.edgeSet := pool h.feasible hs hg hi hk
    (triangle_subset_edges G h₁ (by simp [tri])) (triangle_subset_edges G h₂ (by simp [tri]))
  have covers : tri u v a ∪ tri u w r ∪ tri v w s ∪ tri a y s ∪ tri a x b ∪ tri a x r ⊆ U := by
    simp [U,pairBook,tri_edges,insert_subset_iff]
  have hset := covers
  simp only [union_subset_iff] at hset
  obtain ⟨⟨⟨⟨⟨hA,hB⟩,hC⟩,hD⟩,hM⟩,hN⟩ := hset
  obtain ⟨huv,hvw,hwu⟩ := tri_distinct ((h.feasible.valid _ hs).subset (mem_singleton_self _))
  obtain ⟨hab,hax,hay,hbx,hby,hxy⟩ := corners h.feasible ht
  obtain ⟨hua,hub,hux,huy⟩ := hu
  obtain ⟨hva,hvb,hvx,hvy⟩ := hv
  obtain ⟨hwa,hwx,hwy⟩ := hw
  obtain ⟨hra,hrb,hrx,hry⟩ := hr
  obtain ⟨hsa,hsb,hsx,hsy⟩ := hz
  obtain ⟨hru,hrv,hrw⟩ := hro
  obtain ⟨hsu,hsv,hsw⟩ := hso
  have h3 := triangles_triple G
  refine limit h h3 hs hg hi hk hr₁ hr₂ covers (six h3 (in_pool hU hA) h₁ h₂
    (in_pool hU hD) (in_pool hU hM) (in_pool hU hN) ?_ ?_ ?_ ?_
      (.inl (page_meet hab.symm hbx hrb.symm)))
  all_goals
    simp only [tri_edges,disjoint_union_right,disjoint_insert_left,disjoint_singleton_left,
      mem_insert,mem_singleton,Sym2.eq_iff]
    grind only

include h hs hg hi ht hu hv hw hr hz hro hso hrs in
/-- Contacts on uv and vw. The new book is based on va. -/
theorem row_two
    (h₁ : tri u v r ∈ triangles G) (h₂ : tri v w s ∈ triangles G)
    (hr₁ : s(v,r) ∉ occupied F) (hr₂ : s(w,s) ∉ occupied F) : False := by
  have hk := (mem_filter.mp ht).1
  let U := insert s(v,r) (insert s(w,s)
    (tri u v w ∪ support (pairBook u r a x) ∪ support (pairBook v s a y) ∪
      support (pairBook a b x y)))
  have hU : ∀ d ∈ U, d ∈ G.edgeSet := pool h.feasible hs hg hi hk
    (triangle_subset_edges G h₁ (by simp [tri])) (triangle_subset_edges G h₂ (by simp [tri]))
  have covers : tri u r x ∪ tri v w s ∪ tri a b x ∪ tri a y s ∪ tri v a u ∪ tri v a r ⊆ U := by
    simp [U,pairBook,tri_edges,insert_subset_iff]
  have hset := covers
  simp only [union_subset_iff] at hset
  obtain ⟨⟨⟨⟨⟨hA,hB⟩,hC⟩,hD⟩,hM⟩,hN⟩ := hset
  obtain ⟨huv,hvw,hwu⟩ := tri_distinct ((h.feasible.valid _ hs).subset (mem_singleton_self _))
  obtain ⟨hab,hax,hay,hbx,hby,hxy⟩ := corners h.feasible ht
  obtain ⟨hua,hub,hux,huy⟩ := hu
  obtain ⟨hva,hvb,hvx,hvy⟩ := hv
  obtain ⟨hwa,hwx,hwy⟩ := hw
  obtain ⟨hra,hrb,hrx,hry⟩ := hr
  obtain ⟨hsa,hsb,hsx,hsy⟩ := hz
  obtain ⟨hru,hrv,hrw⟩ := hro
  obtain ⟨hsu,hsv,hsw⟩ := hso
  have h3 := triangles_triple G
  refine limit h h3 hs hg hi hk hr₁ hr₂ covers (six h3 (in_pool hU hA) h₂ (in_pool hU hC)
    (in_pool hU hD) (in_pool hU hM) (in_pool hU hN) ?_ ?_ ?_ ?_
      (.inl (page_meet huv hua hru.symm)))
  all_goals
    simp only [tri_edges,disjoint_union_right,disjoint_insert_left,disjoint_singleton_left,
      mem_insert,mem_singleton,Sym2.eq_iff]
    grind only

include h hs hg ht hu hv hr hz hro hso hrs in
/-- The six singles when both base contacts have endpoint u at the single. -/
theorem common (hi : pairBook u s b y ∈ F) (hw : Away w a b x y)
    (h₁ : tri u v r ∈ triangles G) (h₂ : tri u w s ∈ triangles G)
    (hr₁ : s(v,r) ∉ occupied F) (hr₂ : s(w,s) ∉ occupied F) : False := by
  have hk := (mem_filter.mp ht).1
  let U := insert s(v,r) (insert s(w,s)
    (tri u v w ∪ support (pairBook u r a x) ∪ support (pairBook u s b y) ∪
      support (pairBook a b x y)))
  have hU : ∀ d ∈ U, d ∈ G.edgeSet := pool h.feasible hs hg hi hk
    (triangle_subset_edges G h₁ (by simp [tri])) (triangle_subset_edges G h₂ (by simp [tri]))
  have covers : tri u v r ∪ tri u w s ∪ tri r a x ∪ tri s b y ∪ tri u a y ∪ tri u b x ⊆ U := by
    simp [U,pairBook,tri_edges,insert_subset_iff]
  have hset := covers
  simp only [union_subset_iff] at hset
  obtain ⟨⟨⟨⟨⟨hA,hB⟩,hC⟩,hD⟩,hM⟩,hN⟩ := hset
  obtain ⟨huv,hvw,hwu⟩ := tri_distinct ((h.feasible.valid _ hs).subset (mem_singleton_self _))
  obtain ⟨hab,hax,hay,hbx,hby,hxy⟩ := corners h.feasible ht
  obtain ⟨hua,hub,hux,huy⟩ := hu
  obtain ⟨hva,hvb,hvx,hvy⟩ := hv
  obtain ⟨hwa,hwb,hwx,hwy⟩ := hw
  obtain ⟨hra,hrb,hrx,hry⟩ := hr
  obtain ⟨hsa,hsb,hsx,hsy⟩ := hz
  obtain ⟨hru,hrv,hrw⟩ := hro
  obtain ⟨hsu,hsv,hsw⟩ := hso
  have h3 := triangles_triple G
  refine limit h h3 hs hg hi hk hr₁ hr₂ covers (six h3 h₁ h₂ (in_pool hU hC)
    (in_pool hU hD) (in_pool hU hM) (in_pool hU hN) ?_ ?_ ?_ ?_
      (.inr ?_))
  all_goals
    simp only [tri_edges,disjoint_union_right,disjoint_insert_left,disjoint_singleton_left,
      mem_insert,mem_singleton,Sym2.eq_iff]
    grind only

end Tuza.Adjacent
