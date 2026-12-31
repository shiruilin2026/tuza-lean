import Tuza.Seven

/-!
# Replacing two opposite spokes by one edge

This is the local replacement on a necessary edge of a double page in §11.
-/

namespace Tuza
open Finset Sym2
variable {E : Type*} [DecidableEq E] {H T : Finset (Finset E)}
  {F R : GroupFamily E} {t u v : Finset E} {g : PageGroup E}

def DoublePage (T : Finset (Finset E)) (F : GroupFamily E) (v : Finset E) : Prop :=
  ∀ e ∈ v \ core F, ∃ t ∈ T, e ∈ t

def activeSpokes (T : Finset (Finset E)) (F : GroupFamily E) (v : Finset E) : Finset E :=
  (v \ core F) ∩ T.biUnion id

theorem activeSpokes_covers (H : Finset (Finset E)) (F R : GroupFamily E) (v : Finset E) :
    PageCover (residual H F R) v (activeSpokes (residual H F R) F v) := by
  intro u hu hh
  obtain ⟨e,he,hev⟩ := not_disjoint_iff.mp hh
  exact ⟨e,he,mem_inter.mpr ⟨mem_sdiff.mpr
    ⟨hev,disjoint_left.mp (mem_residual.mp hu).2.1.disjoint_core he⟩,
    mem_biUnion.mpr ⟨u,hu,he⟩⟩⟩

theorem IsFeasible.active_size (h : IsFeasible H F) (h3 : TripleSystem H)
    (hg : g ∈ F) (hv : v ∈ g) (T : Finset (Finset E)) :
    (activeSpokes T F v).card ≤ 2 ∧
    ((activeSpokes T F v).card = 2 → DoublePage T F v) := by
  have hc := h.two_outside_core h3 hg hv
  have hs : activeSpokes T F v ⊆ v \ core F := inter_subset_left
  refine ⟨(card_le_card hs).trans hc, fun he e hm => ?_⟩
  have heq := eq_of_subset_of_card_le hs (hc.trans he.ge)
  have ha : e ∈ activeSpokes T F v := heq ▸ hm
  exact mem_biUnion.mp (mem_inter.mp ha).2

theorem IsOptimal.local_sets (h : IsOptimal H F) (h3 : TripleSystem H) (hs : R ⊆ F)
    (ht : t ∈ residual H F R) (C : Finset E) (hne : ¬Disjoint t C)
    (hbuy : ∀ e ∈ t, Necessary (residual H F R) F t e → e ∈ C)
    (hcov : ∀ i ∈ touched F t, ∃ w ∈ i, Disjoint t w ∧ PageCover (residual H F R) w C) :
    LocalCoverAt (residual H F R) R t C.card := by
  refine ⟨C, le_rfl, fun u hu hshare => ?_⟩
  rw [← not_disjoint_iff]
  intro hd
  have hne' : u ≠ t := fun he => hne (he ▸ hd)
  have hfree : Avoidable F (t ∪ u) := by
    intro i hi
    by_cases hti : Disjoint t (support i)
    · obtain ⟨w,hw,hdw⟩ := (mem_residual.mp hu).2.1 _ hi
      exact ⟨w,hw,disjoint_union_left.mpr ⟨hti.mono_right (subset_support hw),hdw⟩⟩
    · obtain ⟨w,hw,htw,hcw⟩ := hcov _ (mem_filter.mpr ⟨hi,hti⟩)
      refine ⟨w,hw,disjoint_union_left.mpr ⟨htw,?_⟩⟩
      by_contra hhit
      obtain ⟨e,he,he'⟩ := hcw _ hu hhit
      exact disjoint_left.mp hd he he'
  by_cases htu : Disjoint t u
  · exact h.shared_book h3 (mem_residual.mp ht).1 (mem_residual.mp ht).2.1
      (mem_residual.mp hu).1 (mem_residual.mp hu).2.1 htu
      (fun h' => hshare (h'.symm.mono (touched_mono hs _) (touched_mono hs _))) hfree
  obtain ⟨e,he,he'⟩ := not_disjoint_iff.mp htu
  exact disjoint_left.mp hd he' (hbuy e he ⟨u,hu,hne',he',hfree⟩)

omit [DecidableEq E] in
theorem PageCover.mono {C D : Finset E} (h : PageCover T v C) (hs : C ⊆ D) :
    PageCover T v D := by
  intro u hu hh
  obtain ⟨e,he,he'⟩ := h _ hu hh
  exact ⟨e,he,hs he'⟩

theorem IsOptimal.two_or_one (h : IsOptimal H F) (h3 : TripleSystem H)
    (ht : t ∈ residual H F R) (hg : g ∈ touched F t) :
    ∃ C, C.card ≤ 2 ∧ (C.card = 2 → HardOpposite (residual H F R) t g) ∧
      ∃ v ∈ g, Disjoint t v ∧ PageCover (residual H F R) v C := by
  have hgF := (mem_filter.mp hg).1
  by_cases hh : HardOpposite (residual H F R) t g
  · obtain ⟨v,hv,hd⟩ := (mem_residual.mp ht).2.1 g hgF
    exact ⟨_,(h.feasible.active_size h3 hgF hv _).1,fun _ => hh,v,hv,hd,
      activeSpokes_covers H F R v⟩
  · unfold HardOpposite HardPage at hh
    push Not at hh
    obtain ⟨v,hv,hd,C,hc,hcov⟩ := hh
    exact ⟨C,by omega,by omega,v,hv,hd,hcov⟩

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {L K : GroupFamily (Sym2 V)} {P Q : PageGroup (Sym2 V)}
  {x y a b c d r s w : V}

/-- An edge lies in the support of exactly one group. In the triangle, this
group supplies no second edge. -/
theorem IsOptimal.opposite_unique_page (h : IsOptimal H F) (h3 : TripleSystem H)
    (ht : t ∈ residual H F R) (hg : g ∈ touched F t)
    {v w} (hv : v ∈ g) (hw : w ∈ g) (htv : Disjoint t v) (htw : Disjoint t w) : v = w := by
  obtain ⟨hgF, hh⟩ := mem_filter.mp hg
  by_contra hne
  have hgc := (mem_filter.mp ((h.avoidable_structure h3 (mem_residual.mp ht).1
    (mem_residual.mp ht).2.1).2.1 hg)).2
  have hpair : ({v,w} : PageGroup E) = g :=
    eq_of_subset_of_card_le (insert_subset hv (singleton_subset_iff.mpr hw))
      (by rw [card_pair hne, hgc])
  rw [← hpair,support_pair] at hh
  exact hh (disjoint_union_right.mpr ⟨htv,htw⟩)

omit [Fintype V] in
theorem book_sides (a b x : V) : tri a b x = {s(a,b),s(a,x),s(b,x)} := by
  rw [tri_edges]
  ext
  simp only [mem_insert,mem_singleton]
  tauto

omit [Fintype V] in
theorem edge_base (hp : {tri a b x,tri a b y} ∈ L) : s(a,b) ∈ core L :=
  mem_biUnion.mpr ⟨_,hp,by rw [fixed_pair]; simp [tri]⟩

theorem third_vertex {t : Finset (Sym2 V)} (ht : t ∈ residual (triangles G) L K)
    (he : s(a,b) ∈ t) : ∃ w, t = tri a b w := by
  obtain ⟨l,m,n,_,_,_,rfl⟩ := (mem_triangles G).mp (mem_residual.mp ht).1
  exact page_form he

omit [Fintype V] in
theorem opposed_of_book (hp : {tri a b x,tri a b y} ∈ L) : Opposed L s(a,x) s(a,y) := by
  refine ⟨_,hp,by simp [tri_edges],by simp [tri_edges],?_⟩
  intro v hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl | rfl <;> simp [tri_edges]

omit [Fintype V] in
theorem book_swap (hp : {tri a b x,tri a b y} ∈ L) :
    {tri b a x,tri b a y} ∈ L := by
  rw [tri_swap b a x, tri_swap b a y]
  exact hp

theorem IsOptimal.replacement_point (h : IsOptimal (triangles G) L)
    (hp : {tri a b x,tri a b y} ∈ L) (hq : {tri r s a,tri r s b} ∈ L)
    (hno : ¬Opposed L s(x,r) s(x,s)) (hxy : x ≠ y)
    (hsx : tri b x s ∈ residual (triangles G) L K)
    (hrw : tri b r w ∈ residual (triangles G) L K) : w = x ∨ w = y := by
  by_cases hne : w = x
  · exact .inl hne
  have ht : tri r b w ∈ residual (triangles G) L K := by rw [tri_swap]; exact hrw
  have hu : tri s b x ∈ residual (triangles G) L K := by rw [tri_rotate]; exact hsx
  have hq' : {tri r s b,tri r s a} ∈ L := by rw [pair_comm]; exact hq
  rcases h.double_alternatives hq' ht hu hne with ⟨hg,_⟩ | ho
  · exact False.elim (hno (opposed_of_book (book_swap hg)))
  have hby := (h.feasible.spoke_not_core
    (by rw [pair_comm]; exact hp : {tri a b y,tri a b x} ∈ L) hxy.symm).2
  have hbw := disjoint_left.mp (mem_residual.mp hrw).2.1.disjoint_core (tip_edge b r w)
  have hbx := (h.feasible.spoke_not_core hp hxy).2
  have hby' := (tri_distinct ((h.feasible.valid _ hp).subset (by simp : tri a b y ∈ _))).2.1
  exact .inr (h.feasible.opposed_unique ho.symm (opposed_of_book (book_swap hp))
    hbx hbw hby (tri_distinct (mem_residual.mp hrw).1).2.2.symm hby')

omit [Fintype V] in
theorem tri_swap_last (a b c : V) : tri a b c = tri a c b :=
  (tri_rotate _ _ _).trans ((tri_swap _ _ _).trans (tri_rotate _ _ _).symm)

theorem IsOptimal.replacement_cover (h : IsOptimal (triangles G) L)
    (hp : {tri a b x,tri a b y} ∈ L) (hq : {tri r s a,tri r s b} ∈ L)
    (hno : ¬Opposed L s(x,r) s(x,s)) (hxy : x ≠ y)
    (hrx : tri b x r ∈ residual (triangles G) L K)
    (hsx : tri b x s ∈ residual (triangles G) L K) :
    PageCover (residual (triangles G) L K) (tri r s b)
      (insert s(b,x) (activeSpokes (residual (triangles G) L K) L (tri a b y))) := by
  intro u hu hh
  obtain ⟨e, he, hev⟩ := not_disjoint_iff.mp hh
  have hcore := disjoint_left.mp (mem_residual.mp hu).2.1.disjoint_core
  have hpick : s(b,x) ∈ u ∨ s(b,y) ∈ u := by
    rw [book_sides,mem_insert,mem_insert,mem_singleton] at hev
    rcases hev with rfl | rfl | rfl
    · exact False.elim (hcore he (edge_base hq))
    · rw [Sym2.eq_swap] at he
      obtain ⟨w, rfl⟩ := third_vertex hu he
      rcases h.replacement_point hp hq hno hxy hsx hu with rfl | rfl
      · exact .inl (tip_edge _ _ _)
      · exact .inr (tip_edge _ _ _)
    · rw [Sym2.eq_swap] at he
      obtain ⟨w, rfl⟩ := third_vertex hu he
      rcases h.replacement_point hp (book_swap hq) (fun hop => hno hop.symm)
        hxy hrx hu with rfl | rfl
      · exact .inl (tip_edge _ _ _)
      · exact .inr (tip_edge _ _ _)
  rcases hpick with hm | hm
  · exact ⟨_,hm,mem_insert_self _ _⟩
  · exact ⟨_,hm,mem_insert_of_mem (mem_inter.mpr
      ⟨mem_sdiff.mpr ⟨by simp [tri],hcore hm⟩,mem_biUnion.mpr ⟨u,hu,hm⟩⟩)⟩

theorem double_of_pair
    (hq : {tri r s a,tri r s b} ∈ L)
    (ht : tri a x r ∈ residual (triangles G) L K)
    (hu : tri a x s ∈ residual (triangles G) L K) :
    DoublePage (residual (triangles G) L K) L (tri r s a) := by
  intro e he
  obtain ⟨hm, hn⟩ := mem_sdiff.mp he
  rw [book_sides,mem_insert,mem_insert,mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · exact False.elim (hn (edge_base hq))
  · exact ⟨_,ht, by simp [tri]⟩
  · exact ⟨_,hu, by simp [tri]⟩

def OnDouble (T : Finset (Finset E)) (F : GroupFamily E) (e : E) : Prop :=
  ∃ g ∈ F, ∃ v ∈ g, e ∈ v ∧ DoublePage T F v

theorem IsOptimal.double_spoke (h : IsOptimal (triangles G) L)
    (hp : {tri a b x,tri a b y} ∈ L) (ht : tri a x r ∈ residual (triangles G) L K)
    (hh : DoublePage (residual (triangles G) L K) L (tri a b x)) :
    ∃ w, tri b x w ∈ residual (triangles G) L K := by
  have hnc := (h.feasible.spoke_not_core hp (h.tip_ne hp ht)).2
  obtain ⟨u,hu,he⟩ := hh s(b,x) (mem_sdiff.mpr ⟨by simp [tri],hnc⟩)
  obtain ⟨w,rfl⟩ := third_vertex hu he
  exact ⟨w,hu⟩

theorem IsOptimal.double_target (h : IsOptimal (triangles G) L) (hs : K ⊆ L)
    {t : Finset (Sym2 V)} {e : Sym2 V}
    (ht : t ∈ residual (triangles G) L K) (he : e ∈ t)
    (hne : Necessary (residual (triangles G) L K) L t e)
    (hh : OnDouble (residual (triangles G) L K) L e) :
    ∃ d ∈ t, ¬Necessary (residual (triangles G) L K) L t d ∧ ∃ z ∈ e, TipAt L d z := by
  obtain ⟨i,hgi,w,hw,hew,hv⟩ := hh
  obtain ⟨a,b,x,y,r,rfl,rfl,rfl,rfl⟩ := h.orient_spoke ht he hgi hw hew
  obtain ⟨w, hw⟩ := h.double_spoke hgi ht hv
  obtain ⟨hnr,s,hq⟩ := h.necessary_double hs hgi ht hne hw
  have hab := (tri_distinct ((h.feasible.valid _ hgi).subset (by simp : tri a b x ∈ _))).1
  exact ⟨_,tip_edge a x r,hnr,a,by simp,h.feasible.tipAt hq hab⟩

/-- Two distinct necessary edges on double pages would force all three
edges of the triangle to share one vertex. -/
theorem IsOptimal.necessary_injective (h : IsOptimal (triangles G) L) (hs : K ⊆ L)
    {t : Finset (Sym2 V)} {e f : Sym2 V}
    (ht : t ∈ residual (triangles G) L K) (he : e ∈ t) (hf : f ∈ t)
    (hen : Necessary (residual (triangles G) L K) L t e)
    (hfn : Necessary (residual (triangles G) L K) L t f)
    (hde : OnDouble (residual (triangles G) L K) L e)
    (hdf : OnDouble (residual (triangles G) L K) L f) : e = f := by
  by_contra hef
  obtain ⟨d,hd,hdn,x,hxe,hxd⟩ := h.double_target hs ht he hen hde
  obtain ⟨c,hc,hcn,y,hyf,hyc⟩ := h.double_target hs ht hf hfn hdf
  have hed : e ≠ d := fun h => hdn (h ▸ hen)
  have hfd : f ≠ d := fun h => hdn (h ▸ hfn)
  have hte : t = {e,f,d} := by
    have hsub : ({e,f,d} : Finset _) ⊆ t :=
      insert_subset he (insert_subset hf (singleton_subset_iff.mpr hd))
    exact (eq_of_subset_of_card_le hsub (by
      rw [triangles_triple G _ (mem_residual.mp ht).1]
      simp [card_insert_of_notMem,hef,hed,hfd])).symm
  have hcd : c = d := by
    rw [hte,mem_insert,mem_insert,mem_singleton] at hc
    exact (hc.resolve_left fun h => hcn (h ▸ hen)).resolve_left fun h => hcn (h ▸ hfn)
  subst c
  obtain rfl := hxd.unique h.feasible hyc
  apply no_triangle_star (mem_residual.mp ht).1 x
  intro i hi
  rw [hte,mem_insert,mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · exact hxe
  · exact hyf
  · exact hxd.1

theorem IsOptimal.spoke_miss (_h : IsOptimal H F) (ht : t ∈ residual H F R)
    {u v : Finset E} (hg : {u,v} ∈ F) (he : e ∈ t) (heu : e ∈ u) : Disjoint t v := by
  obtain ⟨w,hw,hd⟩ := (mem_residual.mp ht).2.1 _ hg
  rcases mem_insert.mp hw with rfl | hm
  · exact False.elim (disjoint_left.mp hd he heu)
  · exact mem_singleton.mp hm ▸ hd

theorem IsOptimal.patch_books (h : IsOptimal (triangles G) L)
    (hp : {tri a b x,tri a b y} ∈ L) (hq : {tri r s a,tri r s b} ∈ L)
    (_ht : tri a x r ∈ residual (triangles G) L K) (hi : P ∈ L) (he : s(x,r) ∈ support P) :
    touched L (tri a x r) =
      {{tri a b x,tri a b y}, {tri r s a,tri r s b},P} := by
  let I : PageGroup (Sym2 V) := {tri a b x,tri a b y}
  let J : PageGroup (Sym2 V) := {tri r s a,tri r s b}
  have hax : s(a,x) ∈ support I := by simp [I,tri_edges]
  have har : s(a,r) ∈ support J := by rw [Sym2.eq_swap]; simp [J,tri_edges]
  refine Subset.antisymm ?_ ?_
  · intro g hg
    obtain ⟨hgf,hh⟩ := mem_filter.mp hg
    obtain ⟨f,hf,hfg⟩ := not_disjoint_iff.mp hh
    rw [tri_edges,mem_insert,mem_insert,mem_singleton] at hf
    rw [mem_insert,mem_insert,mem_singleton]
    rcases hf with rfl | rfl | rfl
    · exact .inl (h.feasible.owner hgf hp hfg hax)
    · exact .inr (.inr (h.feasible.owner hgf hi hfg he))
    · exact .inr (.inl (h.feasible.owner hgf hq hfg har))
  · exact insert_subset (mem_filter.mpr ⟨hp,not_disjoint_iff.mpr
        ⟨s(a,x),by simp [tri],hax⟩⟩)
      (insert_subset (mem_filter.mpr ⟨hq,not_disjoint_iff.mpr
        ⟨s(a,r),tip_edge _ _ _,har⟩⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hi,not_disjoint_iff.mpr
        ⟨s(x,r),by simp [tri],he⟩⟩)))

end Tuza
