import Tuza.DoublePages

/-!
# Necessary edges when there is no six-edge local cover
-/
namespace Tuza
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {L K : GroupFamily (Sym2 V)} {P Q : PageGroup (Sym2 V)}
  {x y a b c d r s w : V} {t u v : Finset (Sym2 V)} {e : Sym2 V}

/-- All the opposite pages must be double, and the third edge must be
necessary with a hard opposite. Each failure would give a six-edge local cover. -/
theorem IsOptimal.patch_cost (h : IsOptimal (triangles G) L) (hs : K ⊆ L)
    (hn : NoLocal (residual (triangles G) L K) K 6)
    (hp : {tri a b x,tri a b y} ∈ L) (hq : {tri r s a,tri r s b} ∈ L)
    (ht : tri a x r ∈ residual (triangles G) L K)
    (hu : tri a x s ∈ residual (triangles G) L K)
    (hav : Avoidable L (tri a x r ∪ tri a x s))
    (hnr : ¬Necessary (residual (triangles G) L K) L (tri a x r) s(a,r))
    (hi : P ∈ L) (he : s(x,r) ∈ support P) :
    let T := residual (triangles G) L K
    Necessary T L (tri a x r) s(x,r) ∧ HardOpposite T (tri a x r) P ∧
    DoublePage T L (tri a b y) ∧ DoublePage T L (tri r s b) := by
  classical
  intro T
  let t := tri a x r
  have h3 := triangles_triple G
  have hax : s(a,x) ∈ t := by simp [t,tri]
  have hxr : s(x,r) ∈ t := by simp [t,tri]
  have hpr : Disjoint t (tri a b y) := h.spoke_miss ht hp hax (tip_edge _ _ _)
  have hqr : Disjoint t (tri r s b) :=
    h.spoke_miss ht hq (tip_edge a x r) (by rw [Sym2.eq_swap]; exact tip_edge _ _ _)
  have hti : P ∈ touched L t := mem_filter.mpr ⟨hi,not_disjoint_iff.mpr ⟨_,hxr,he⟩⟩
  obtain ⟨D,hd,hdh,z,hz,htz,hcov⟩ := h.two_or_one h3 ht hti
  let C := activeSpokes T L (tri a b y)
  have hc := h.feasible.active_size h3 hp (by simp : tri a b y ∈ _) T
  have hno : ¬Opposed L s(x,r) s(x,s) :=
    fun ho => ho.incompatible hxr (by simp [tri]) hav
  have hbr := h.rectangle_switch hs hp hq ht
  have hbs := h.rectangle_switch hs hp (book_swap hq) hu
  have hrep := h.replacement_cover hp hq hno (h.tip_ne hp ht) hbr hbs
  have hdouble := double_of_pair (by rw [pair_comm];exact hq :
    {tri r s b,tri r s a} ∈ L) hbr hbs
  let S : Finset (Sym2 V) := if Necessary T L t s(x,r) then {s(a,x),s(x,r)} else {s(a,x)}
  let Z := S ∪ (insert s(b,x) C ∪ D)
  have hS : s(a,x) ∈ S := by unfold S; split <;> simp
  have hSZ : S ⊆ Z := subset_union_left
  have hCZ : insert s(b,x) C ⊆ Z := Subset.trans subset_union_left subset_union_right
  have hDZ : D ⊆ Z := Subset.trans subset_union_right subset_union_right
  have hzlocal : LocalCoverAt T K t Z.card := by
    refine h.local_sets h3 hs ht Z (not_disjoint_iff.mpr ⟨_,hax,hSZ hS⟩) ?_ ?_
    · intro f hf hnec
      rw [tri_edges,mem_insert,mem_insert,mem_singleton] at hf
      rcases hf with rfl | rfl | rfl
      · exact hSZ hS
      · exact hSZ (by simp [S,show Necessary T L t s(x,r) from hnec])
      · exact False.elim (hnr hnec)
    · intro i him
      rw [h.patch_books hp hq ht hi he,mem_insert,mem_insert,mem_singleton] at him
      rcases him with rfl | rfl | rfl
      · exact ⟨_,by simp,hpr,(activeSpokes_covers _ _ _ _).mono
          (Subset.trans (subset_insert _ _) hCZ)⟩
      · exact ⟨_,by simp,hqr,hrep.mono hCZ⟩
      · exact ⟨z,hz,htz,hcov.mono hDZ⟩
  have hzsize : 6 < Z.card := lt_of_not_ge fun hle => hn t ht (hzlocal.mono hle)
  have hZ : Z.card ≤ S.card + (C.card + 1 + D.card) :=
    (card_union_le _ _).trans (Nat.add_le_add_left
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) _)) _)
  have hcc : C.card ≤ 2 := hc.1
  have hn' : Necessary T L t s(x,r) := by
    by_contra hnx
    have hh : S.card = 1 := by simp [S, hnx]
    omega
  have hsc : S.card ≤ 2 := by rw [show S = _ from ite_eq_left hn']; exact card_le_two
  exact ⟨hn',hdh (by omega),hc.2 (by change C.card = 2; omega),hdouble⟩

theorem IsOptimal.double_patch (h : IsOptimal (triangles G) L) (hs : K ⊆ L)
    (hn : NoLocal (residual (triangles G) L K) K 6)
    (ht : t ∈ residual (triangles G) L K) (he : e ∈ t)
    (hne : Necessary (residual (triangles G) L K) L t e)
    (hh : OnDouble (residual (triangles G) L K) L e) :
    let T := residual (triangles G) L K
    (∀ i ∈ touched L t, ∀ w ∈ i, Disjoint t w → DoublePage T L w) ∧
      ∃ i ∈ touched L t, HardOpposite T t i ∧ ∃ f ∈ t, f ∈ support i ∧ ¬OnDouble T L f := by
  intro T
  obtain ⟨j,hgj,v,hv,hev,hd⟩ := hh
  obtain ⟨a,b,x,y,r,rfl,rfl,rfl,rfl⟩ := h.orient_spoke ht he hgj hv hev
  obtain ⟨w,hw⟩ := h.double_spoke hgj ht hd
  obtain ⟨s,hu,hne',hav⟩ := hne.page
  have hrs : r ≠ s := fun he => hne' (by rw [he])
  have hq := h.double_rectangle hs hgj ht hu hrs hav hw
  have hnr := (h.necessary_double hs hgj ht hne hw).1
  have hxr : s(x,r) ∈ tri a x r := by simp [tri]
  obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp ((mem_residual.mp ht).2.2 hxr)
  have hiL := hs hi
  obtain ⟨hnx,hopp,hp',hq'⟩ := h.patch_cost hs hn hgj hq ht hu hav hnr hiL hxi
  refine ⟨?_,i,mem_filter.mpr ⟨hiL,not_disjoint_iff.mpr ⟨_,hxr,hxi⟩⟩,hopp,_,hxr,hxi,?_⟩
  · intro g hg z hz hdz
    have huq {w} (hw : w ∈ g) := h.opposite_unique_page (triangles_triple G) ht hg hz hw
    rw [h.patch_books hgj hq ht hiL hxi,mem_insert,mem_insert,mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · have hpr := h.spoke_miss ht hgj he (tip_edge a b x)
      rw [huq (by simp) hdz hpr]
      exact hp'
    · have hqr := h.spoke_miss ht hq (tip_edge a x r) (by rw [Sym2.eq_swap];exact tip_edge _ _ _)
      rw [huq (by simp) hdz hqr]
      exact hq'
    · exact (hopp z hz hdz).double h.feasible (triangles_triple G) hiL hz
  · intro hx
    have heq := h.necessary_injective hs ht he hxr hne hnx
      ⟨_,hgj,_,hv,hev,hd⟩ hx
    have := tri_distinct (mem_residual.mp ht).1
    rw [Sym2.eq_iff] at heq
    grind only

private theorem third_ne (h : IsOptimal (triangles G) L)
    (hp : {tri a b x,tri a b y} ∈ L)
    (ht : tri a x r ∈ residual (triangles G) L K) : r ≠ b := by
  rintro rfl
  have hd := tri_distinct (mem_residual.mp ht).1
  have he : s(a,x) = s(x,r) := h.same_book_edge (triangles_triple G) ht hp
    (by simp [tri]) (by simp [tri])
    (by simp [tri_edges]) (by simp [tri_edges, Sym2.eq_swap (a := x) (b := r)])
  rw [Sym2.eq_iff] at he
  grind only

theorem IsOptimal.page_disjoint (h : IsOptimal (triangles G) L)
    (hp : {tri a b x,tri a b y} ∈ L)
    (ht : tri a x r ∈ residual (triangles G) L K)
    (hu : tri b x s ∈ residual (triangles G) L K) (hrs : r ≠ s) :
    Disjoint (tri a x r) (tri b x s) := by
  obtain ⟨hab,hbx,hxa⟩ := tri_distinct ((h.feasible.valid _ hp).subset
    (by simp : tri a b x ∈ _))
  obtain ⟨_,hxr,hra⟩ := tri_distinct (mem_residual.mp ht).1
  obtain ⟨_,hxs,hsb⟩ := tri_distinct (mem_residual.mp hu).1
  have hrb := third_ne h hp ht
  have hsa := third_ne h (book_swap hp) hu
  rw [disjoint_left]
  simp only [tri_edges, mem_insert, mem_singleton]
  intro e he he'
  rcases he with rfl | rfl | rfl <;> simp only [Sym2.eq_iff] at he' <;> grind only

theorem IsOptimal.hard_disjoint (h : IsOptimal (triangles G) L)
    (hp : {tri a b x,tri a b y} ∈ L)
    (ht : tri a x r ∈ residual (triangles G) L K)
    (hh : HardPage (residual (triangles G) L K) (tri a b x)) :
    ∃ r s, tri a x r ∈ residual (triangles G) L K ∧
      tri b x s ∈ residual (triangles G) L K ∧ r ≠ s := by
  let T := residual (triangles G) L K
  obtain ⟨s,hs⟩ := h.double_spoke hp ht (hh.double h.feasible (triangles_triple G)
    hp (mem_insert_self _ _))
  by_cases hrs : r = s
  · subst s
    obtain ⟨u,hu,hhit,hno⟩ : ∃ u ∈ T, ¬Disjoint u (tri a b x) ∧ s(x,r) ∉ u := by
      by_contra! hall
      exact hh ⟨{s(x,r)}, by simp, fun t ht hd => ⟨_,hall t ht hd, mem_singleton_self _⟩⟩
    obtain ⟨e, he, hei⟩ := not_disjoint_iff.mp hhit
    rw [book_sides,mem_insert,mem_insert,mem_singleton] at hei
    rcases hei with rfl | rfl | rfl
    · exact False.elim (disjoint_left.mp (mem_residual.mp hu).2.1.disjoint_core he
        (edge_base hp))
    · obtain ⟨w,rfl⟩ := third_vertex hu he
      exact ⟨w,r,hu,hs,fun he => hno (by rw [he]; simp [tri])⟩
    · obtain ⟨w,rfl⟩ := third_vertex hu he
      exact ⟨r,w,ht,hu,fun he => hno (by rw [he]; simp [tri])⟩
  · exact ⟨r,s,ht,hs,hrs⟩

/-- A hard page furnishes two disjoint residual triangles. -/
theorem IsOptimal.hard_pair (h : IsOptimal (triangles G) L)
    (hp : P ∈ L) (hv : v ∈ P) (hh : HardPage (residual (triangles G) L K) v) :
    let T := residual (triangles G) L K
    ∃ t ∈ T, ∃ u ∈ T, Disjoint t u ∧ ¬Disjoint t v ∧ ¬Disjoint u v := by
  obtain ⟨t,ht,hhit⟩ := hh.used
  obtain ⟨e,he,hev⟩ := not_disjoint_iff.mp hhit
  obtain ⟨a,b,x,y,r,rfl,rfl,rfl,rfl⟩ := h.orient_spoke ht he hp hv hev
  obtain ⟨l,m,hl,hm,hne⟩ := h.hard_disjoint hp ht hh
  exact ⟨_,hl,_,hm,h.page_disjoint hp hl hm hne,
    not_disjoint_iff.mpr ⟨_,by simp [tri],tip_edge a b x⟩,
    not_disjoint_iff.mpr ⟨s(b,x),by simp [tri],by simp [tri]⟩⟩

end Tuza
