import Tuza.Spokes

/-!
# Necessary edges on double pages

If a necessary spoke lies on a page whose other spoke is used, a second
book supplies another edge of the triangle. This other edge is not necessary.
The shared vertex determines the original spoke.
-/

namespace Tuza
open Finset Sym2

variable {E : Type*} [DecidableEq E] {H : Finset (Finset E)} {F R : GroupFamily E}
  {t u : Finset E} {e f : E} {g : PageGroup E}

theorem IsFeasible.not_core_of_page (h : IsFeasible H F)
    (hg : g ∈ F) (he : e ∈ support g) (hu : u ∈ g) (hn : e ∉ u) : e ∉ core F := by
  intro hc
  obtain ⟨i, hi, hei⟩ := mem_biUnion.mp hc
  obtain rfl := h.owner hg hi he (fixed_subset i hei)
  exact hn ((mem_filter.mp hei).2 u hu)

theorem IsFeasible.of_three_spokes (h : IsFeasible H F) (hR : R ⊆ F) {i j k : PageGroup E}
    {a b c : E} (ht : {a,b,c} ∈ H)
    (hi : i ∈ R) (hj : j ∈ R) (hk : k ∈ R) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ha : a ∈ support i) (hb : b ∈ support j) (hc : c ∈ support k)
    (han : a ∉ core F) (hbn : b ∉ core F) (hcn : c ∉ core F) :
    {a,b,c} ∈ residual H F R := by
  have hfree (g) (hg : g ∈ F) (d) (hd : d ∉ core F) : ∃ v ∈ g, d ∉ v := by
    by_contra! hall
    obtain ⟨w, hw⟩ := (h.valid g hg).nonempty
    exact hd (mem_biUnion.mpr ⟨g, hg, mem_filter.mpr ⟨subset_support hw (hall w hw), hall⟩⟩)
  refine mem_residual.mpr ⟨ht, ?_, insert_subset (support_subset_occupied hi ha)
    (insert_subset (support_subset_occupied hj hb)
      (singleton_subset_iff.mpr (support_subset_occupied hk hc)))⟩
  intro g hg
  have hx (v) (hv : v ∈ g) (ha' : a ∈ v → False)
      (hb' : b ∈ v → False) (hc' : c ∈ v → False) : ∃ v ∈ g, Disjoint {a,b,c} v := by
    refine ⟨v,hv,disjoint_left.mpr fun d hd hdm => ?_⟩
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact ha' hdm
    · exact hb' hdm
    · exact hc' hdm
  have hei (v) (hv : v ∈ g) (hm : a ∈ v) := h.owner hg (hR hi) (subset_support hv hm) ha
  have hej (v) (hv : v ∈ g) (hm : b ∈ v) := h.owner hg (hR hj) (subset_support hv hm) hb
  have hek (v) (hv : v ∈ g) (hm : c ∈ v) := h.owner hg (hR hk) (subset_support hv hm) hc
  by_cases hgi : g = i
  · obtain ⟨v, hv, hnv⟩ := hfree _ hg _ han
    exact hx v hv hnv (fun hm => hij (hgi.symm.trans (hej _ hv hm)))
      (fun hm => hik (hgi.symm.trans (hek _ hv hm)))
  by_cases hgj : g = j
  · obtain ⟨v, hv, hnv⟩ := hfree _ hg _ hbn
    exact hx v hv (fun hm => hgi (hei _ hv hm)) hnv (fun hm => hjk (hgj.symm.trans (hek _ hv hm)))
  obtain ⟨v, hv, hnv⟩ := hfree _ hg _ hcn
  exact hx v hv (fun hm => hgi (hei _ hv hm)) (fun hm => hgj (hej _ hv hm)) hnv

theorem IsOptimal.owner_mem (h : IsOptimal H F) (hs : R ⊆ F)
    (ht : t ∈ residual H F R) (hg : g ∈ F) (he : e ∈ t) (heg : e ∈ support g) : g ∈ R := by
  have hm : g ∈ touched F t := mem_filter.mpr ⟨hg, not_disjoint_iff.mpr ⟨e, he, heg⟩⟩
  rw [h.feasible.touched_eq hs (mem_residual.mp ht).2.2] at hm
  exact (mem_filter.mp hm).1

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {L K : GroupFamily (Sym2 V)} {P Q : PageGroup (Sym2 V)}
  {x y a b c d r s w : V}

omit [Fintype V] in
theorem tip_edge (a b x : V) : s(a,x) ∈ tri a b x := by simp [tri_edges]

theorem IsFeasible.spoke_not_core (h : IsFeasible (triangles G) L)
    (hp : {tri a b x,tri a b y} ∈ L) (hxy : x ≠ y) :
    s(a,x) ∉ core L ∧ s(b,x) ∉ core L := by
  obtain ⟨_,hbx,hxa⟩ := tri_distinct ((h.valid _ hp).subset (by simp : tri a b x ∈ _))
  have hne (e : Sym2 V) (he : x ∈ e) : e ∉ tri a b y := by
    intro hm
    have := endpoint_of_tri hm he
    grind only
  constructor
  · exact h.not_core_of_page hp (by simp [tri_edges]) (by simp : tri a b y ∈ _)
      (hne _ (by simp))
  · exact h.not_core_of_page hp (by simp [tri_edges]) (by simp : tri a b y ∈ _)
      (hne _ (by simp))

theorem IsOptimal.tip_ne (_h : IsOptimal (triangles G) L)
    (hp : {tri a b x,tri a b y} ∈ L)
    (ht : tri a x r ∈ residual (triangles G) L K) : x ≠ y := by
  rintro rfl
  obtain ⟨v, hv, hd⟩ := (mem_residual.mp ht).2.1 _ hp
  have hv' : v = tri a b x := by simpa using hv
  rw [hv'] at hd
  exact disjoint_left.mp hd (by simp [tri] : s(a,x) ∈ _) (tip_edge _ _ _)

/-- Switching from one base endpoint to the other preserves the third
book and uses the opposite page of the second book. -/
theorem IsOptimal.rectangle_switch (h : IsOptimal (triangles G) L) (hs : K ⊆ L)
    (hp : {tri a b x,tri a b y} ∈ L) (hq : {tri r s a,tri r s b} ∈ L)
    (ht : tri a x r ∈ residual (triangles G) L K) :
    tri b x r ∈ residual (triangles G) L K := by
  let P : PageGroup (Sym2 V) := {tri a b x,tri a b y}
  let Q : PageGroup (Sym2 V) := {tri r s a,tri r s b}
  have hp' : P ∈ L := hp
  have hq' : Q ∈ L := hq
  have h3 := triangles_triple G
  have hax : s(a,x) ∈ support P := by simp [P,tri_edges]
  have hbx : s(b,x) ∈ support P := by simp [P,tri_edges]
  have har : s(a,r) ∈ support Q := by
    rw [Sym2.eq_swap]
    simp [Q,tri_edges]
  have hbr : s(b,r) ∈ support Q := by
    rw [Sym2.eq_swap]
    simp [Q,tri_edges]
  obtain ⟨ha,hb,hr⟩ := tri_distinct (mem_residual.mp ht).1
  obtain ⟨hab,_,_⟩ := tri_distinct ((h.feasible.valid _ hp).subset (by simp : tri a b x ∈ _))
  have hax' : s(a,x) ∈ tri a x r := by simp [tri]
  have har' : s(a,r) ∈ tri a x r := tip_edge _ _ _
  have hxr : s(x,r) ∈ tri a x r := by simp [tri]
  obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp ((mem_residual.mp ht).2.2 hxr)
  have hpk := h.owner_mem hs ht hp' hax' hax
  have hqk := h.owner_mem hs ht hq' har' har
  have hpi : P ≠ i := by
    intro heq
    have hx := h.same_book_edge h3 ht hp' hax' hxr hax (heq ▸ hxi)
    rw [Sym2.eq_iff] at hx
    grind only
  have hpq : P ≠ Q := by
    intro heq
    have hx := h.same_book_edge h3 ht hp' hax' har' hax (heq ▸ har)
    rw [Sym2.eq_iff] at hx
    grind only
  have hiq : i ≠ Q := by
    intro heq
    have hx := h.same_book_edge h3 ht (hs hi) hxr har' hxi (heq ▸ har)
    rw [Sym2.eq_iff] at hx
    grind only
  have hadj {e : Sym2 V} {g} (hg : g ∈ L) (he : e ∈ support g) : e ∈ G.edgeSet := by
    obtain ⟨v, hv, hev⟩ := mem_biUnion.mp he
    exact triangle_subset_edges G ((h.feasible.valid _ hg).subset hv) hev
  have hnew := triangle_mem G (show G.Adj b x from hadj hp' hbx)
    (show G.Adj x r from hadj (hs hi) hxi) (show G.Adj b r from hadj hq' hbr).symm
  have hnc := h.feasible.spoke_not_core hp (h.tip_ne hp ht)
  have hnc' := h.feasible.spoke_not_core
    (by rw [pair_comm]; exact hq : {tri r s b,tri r s a} ∈ L) hab.symm
  rw [tri_edges] at hnew ⊢
  exact h.feasible.of_three_spokes hs hnew hpk hi hqk hpi hpq hiq hbx hxi hbr
    hnc.2 (disjoint_left.mp (mem_residual.mp ht).2.1.disjoint_core hxr)
    (by rw [Sym2.eq_swap]; exact hnc'.1)

theorem Necessary.page {t : Finset (Sym2 V)}
    (hn : Necessary (residual (triangles G) L K) L t s(a,x)) :
    ∃ s, tri a x s ∈ residual (triangles G) L K ∧ tri a x s ≠ t ∧
      Avoidable L (t ∪ tri a x s) := by
  obtain ⟨u, hu, hne, he, hav⟩ := hn
  obtain ⟨l,m,n,_,_,_,rfl⟩ := (mem_triangles G).mp (mem_residual.mp hu).1
  obtain ⟨s,hs⟩ := page_form he
  rw [hs] at hu hne hav
  exact ⟨s,hu,hne,hav⟩

/-- The other spoke of a double page may be represented with third vertex
equal to one of the two third vertices witnessing necessity. -/
theorem IsOptimal.align_double (h : IsOptimal (triangles G) L) (hs : K ⊆ L)
    (hp : {tri a b x,tri a b y} ∈ L)
    (ht : tri a x r ∈ residual (triangles G) L K)
    (hu : tri a x s ∈ residual (triangles G) L K) (hrs : r ≠ s)
    (hw : tri b x w ∈ residual (triangles G) L K) :
    tri b x r ∈ residual (triangles G) L K ∨
    tri b x s ∈ residual (triangles G) L K := by
  by_cases hrw : r = w
  · exact .inl (hrw ▸ hw)
  by_cases hsw : s = w
  · exact .inr (hsw ▸ hw)
  rcases h.double_alternatives hp ht hw hrw with hq | ho
  · exact .inl (h.rectangle_switch hs hp hq.1 ht)
  rcases h.double_alternatives hp hu hw hsw with hq | ho'
  · exact .inr (h.rectangle_switch hs hp hq.1 hu)
  exact False.elim (hrs (h.feasible.opposed_unique ho.symm ho'.symm
    (disjoint_left.mp (mem_residual.mp hw).2.1.disjoint_core (by simp [tri]))
    (disjoint_left.mp (mem_residual.mp ht).2.1.disjoint_core (by simp [tri]))
    (disjoint_left.mp (mem_residual.mp hu).2.1.disjoint_core (by simp [tri]))
    (tri_distinct (mem_residual.mp ht).1).2.1 (tri_distinct (mem_residual.mp hu).1).2.1))

theorem IsOptimal.double_rectangle (h : IsOptimal (triangles G) L) (hs : K ⊆ L)
    (hp : {tri a b x,tri a b y} ∈ L)
    (ht : tri a x r ∈ residual (triangles G) L K)
    (hu : tri a x s ∈ residual (triangles G) L K) (hrs : r ≠ s)
    (hav : Avoidable L (tri a x r ∪ tri a x s))
    (hw : tri b x w ∈ residual (triangles G) L K) :
    {tri r s a,tri r s b} ∈ L := by
  have hn : ¬Opposed L s(x,r) s(x,s) :=
    fun ho => ho.incompatible (by simp [tri]) (by simp [tri]) hav
  rcases h.align_double hs hp ht hu hrs hw with hb | hb
  · have hq := ((h.double_alternatives hp hu hb hrs.symm).resolve_right
      (fun ho => hn ho.symm)).1
    rw [tri_swap s r a, tri_swap s r b] at hq
    exact hq
  · exact ((h.double_alternatives hp ht hb hrs).resolve_right hn).1

/-- The other triangle edge at the base endpoint is nonnecessary.
In its book that shared endpoint is the tip. -/
theorem IsOptimal.necessary_double (h : IsOptimal (triangles G) L) (hs : K ⊆ L)
    (hp : {tri a b x,tri a b y} ∈ L)
    (ht : tri a x r ∈ residual (triangles G) L K)
    (hn : Necessary (residual (triangles G) L K) L (tri a x r) s(a,x))
    (hw : tri b x w ∈ residual (triangles G) L K) :
    ¬Necessary (residual (triangles G) L K) L (tri a x r) s(a,r) ∧
      ∃ s, {tri r s a,tri r s b} ∈ L := by
  obtain ⟨s,hu,hne,hav⟩ := hn.page
  have hrs : r ≠ s := fun he => hne (by rw [he])
  have hq := h.double_rectangle hs hp ht hu hrs hav hw
  refine ⟨?_,s,hq⟩
  intro hn'
  obtain ⟨z,hz,hne',hav'⟩ := hn'.page
  have hzx : z ≠ x := by
    rintro rfl
    exact hne' ((tri_rotate _ _ _).trans ((tri_swap _ _ _).trans (tri_rotate _ _ _).symm))
  have ht' : tri r a z ∈ residual (triangles G) L K := by rw [tri_swap]; exact hz
  have hu' : tri s a x ∈ residual (triangles G) L K := by rw [tri_rotate]; exact hu
  rcases h.double_alternatives hq ht' hu' hzx with ⟨hb, _⟩ | ho
  · have hop : Opposed L s(x,r) s(x,s) := by
      refine ⟨_, hb, by simp [tri_edges], by simp [tri_edges], ?_⟩
      intro p hpm
      simp only [mem_insert,mem_singleton] at hpm
      rcases hpm with rfl | rfl <;> simp [tri_edges]
    exact hop.incompatible (by simp [tri]) (by simp [tri]) hav
  · exact ho.symm.incompatible (by simp [tri]) (by simp [tri_edges]) hav'

end Tuza
