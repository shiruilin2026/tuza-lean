import Tuza.RegularOpposite

/-! # Type two. A single capacity or at most two neighbors per demand -/
namespace Tuza.ColorPlan
open Finset Sym2 Adjacent
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {x y z u v d t b : V} {i j p : PageGroup (Sym2 V)}
    {S T R U : Finset (Sym2 V)} {m r w : Sym2 V}

theorem CommonContact.with_exception (A : C.CommonContact (tri x y z) T s(y,z) w r)
    (h : IsOptimal (triangles G) F) (B : C.SpokeAt y z u) (he : s(z,u) ∉ extended G F)
    (P : C.Pages u b x t) (L : C.Regular S s(y,t) U) (M : C.Regular T m R)
    (hne : T ≠ S) (hf : s(b,t) ∈ R.erase m) : s(y,b) ∈ T := by
  have hv := (h.feasible.valid _ M.single).subset (mem_singleton_self _)
  have hyt : G.Adj y t := triangle_subset_edges G
    ((h.feasible.valid _ L.single).subset (mem_singleton_self _)) L.unused
  have hut := P.reverse.spoke h.feasible
  have hzu : G.Adj z u := triangle_subset_edges G B.triangle (by simp [tri] : s(z,u) ∈ _)
  have hzt : z ≠ t := by
    intro hzt
    exact (hzt.symm ▸ hut.rev : C.OrdinarySpoke s(z,u)).not_red h.feasible (.inl he)
  have hyb : y ≠ b := by
    intro heq
    obtain ⟨_,_,_,hn⟩ := B.spoke.rev
    exact hn (heq.symm ▸ P.base)
  have htn : s(y,t) ∉ T := fun hytT =>
    hne (dominate_exception_unique h.feasible M.single L.single hytT L.unused)
  obtain ⟨v,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := A.split
  · have hy : y ∈ s(y,v) := by simp
    rcases M.spoke_ends hf with ⟨hb,_⟩|⟨ht,_⟩
    · exact triangle_ends hv A.right M.unused hy hb hyb
    exact (htn (triangle_ends hv A.right M.unused hy ht hyt.ne)).elim
  have hyv : G.Adj y v := triangle_subset_edges G A.triad (by simp : s(y,v) ∈ _)
  have hvt : v ≠ t := by
    intro hm
    exact C.red_out h.feasible A.red (IsFeasible.single_sub (C.single_ordinary L.single)
      (hm.symm ▸ L.unused))
  exfalso
  rcases M.spoke_ends hf with ⟨_,hall⟩|⟨ht,_⟩
  · have hzn : z ∉ m := by
      intro hm
      exact (hall z hm).rev.no_red_pair h hut hzu (.inl he)
    have ht' := hall v ((M.endpoint h.feasible A.right).resolve_left hzn)
    exact L.no_contact h.feasible eq_swap ht'.nonbase (ht'.adj h.feasible) hyv A.red
  rcases M.endpoint h.feasible A.right with hz|hvm
  · exact M.no_contact h.feasible (Sym2.eq_of_ne_mem hzt.symm ht hz (by simp) (by simp))
      hut.rev.nonbase (hut.rev.adj h.feasible) hzu (.inl he)
  exact M.no_contact h.feasible (Sym2.eq_of_ne_mem hvt.symm ht hvm (by simp) (by simp))
    (C.single_nonbase h.feasible L.single (by rw [eq_swap]; exact L.unused : s(t,y) ∈ S))
    hyt.symm hyv.symm (by rw [eq_swap]; exact A.red)

namespace RegularIndex
open Tuza.Credits.RegularPlan
noncomputable section
variable {X : C.RegularIndex} {s : X.sites}

/-- Degree estimate by a single common capacity edge. -/
theorem one_capacity (X : C.RegularIndex) (P : X.Plans)
    (N : Finset X.sites) {e : Sym2 V}
    (hh : ∀ q, X.owner q ∈ N → e ∈ (X.choice q).erase (X.edge (X.owner q))) :
    (∑ t ∈ N, P.p t) ≤ 2 := by
  have hb := P.neighbor_bound N {e} (by
    intro q hq
    have hm := hh q hq
    rw [X.pair,mem_insert,mem_singleton] at hm
    simp only [mem_singleton]
    exact hm.imp Eq.symm Eq.symm)
  simpa using hb

theorem site_owner (X : C.RegularIndex) (h : IsFeasible (triangles G) F)
    {s t : X.sites} {e : Sym2 V} (he : e ∈ X.single s) (hf : e ∈ X.single t) : s = t :=
  X.single_inj (singleton_injective (h.owner (X.site s).single (X.site t).single
    (by simpa using he : e ∈ support {X.single s}) (by simpa using hf)))

namespace Frame
variable {r : X.rows} (A : X.Frame r x y z d i j)
    (h : IsOptimal (triangles G) F) (B : C.SpokeAt x z u)
    (D : C.SpokeAt y z u) (he : s(z,u) ∉ extended G F)
include A h B D he

/-- If every surviving neighbor choice has to hit one fixed spoke, its
capacity suffices. In the other orientation the exceptional neighbor,
if present, forces every other neighbor to contain the same edge yb. -/
theorem through_two (hinj : C.DistinctInputs) (P : X.Plans) :
    (∑ t ∈ X.through (X.owner r) s(y,z), P.p t) ≤ 2 := by
  let N := X.through (X.owner r) s(y,z)
  have step (q : X.sites) (hq : q ∈ N) :
      ∃ w r, C.CommonContact (tri x y z) (X.single q) s(y,z) w r := by
    rw [show tri x y z = X.single (X.owner r) from A.site.symm]
    exact X.mem_through.mp hq
  have hn (q) : s(y,u) ∉ X.single q := D.spoke.off_single (X.site q).single
  obtain ⟨p,hp,hsp,hno⟩ := B.spoke
  obtain ⟨b,t,hb|hb⟩ := spoke_pages h.feasible hp hsp hno
  · subst p
    refine X.one_capacity P N (e := s(b,t)) ?_
    intro q hq
    obtain ⟨_,_,M⟩ := step _ hq
    exact M.force_first h A.books B he (X.regular q) (hn _) ⟨hp⟩
  subst p
  have hop := (X.site (X.owner r)).openEdge
  rw [A.edge] at hop
  by_cases ht : ∃ q ∈ N, X.edge q = s(y,t)
  · obtain ⟨q,hq,hqt⟩ := ht
    obtain ⟨U,L⟩ := (X.site q).exists_regular h (by
      exact hinj)
    rw [hqt] at L
    have hcol (v) (hv : v ∈ N) (hvq : v ≠ q) : s(y,b) ∈ X.single v := by
      obtain ⟨_,_,M⟩ := step _ hv
      obtain ⟨R,H⟩ := (X.site v).exists_regular h hinj
      have hf := (M.force_second h B he H (hn _) ⟨hp⟩ D hop).resolve_right
        (fun hh => hvq (X.edge_inj h.feasible (hh.trans hqt.symm)))
      exact M.with_exception h D he ⟨hp⟩ L H (X.single_inj.ne hvq) hf
    have hc : (N.erase q).card ≤ 1 := by
      refine card_le_one.mpr fun v hv w hw => ?_
      obtain ⟨hnv,hv⟩ := mem_erase.mp hv
      obtain ⟨hnw,hw⟩ := mem_erase.mp hw
      exact X.site_owner h.feasible (hcol v hv hnv) (hcol w hw hnw)
    have hc' : N.card ≤ 2 := by rw [card_erase_of_mem hq] at hc; omega
    have hsum := sum_le_sum (s := N) fun v _ => (P.p_bounds v).2
    rw [sum_const,nsmul_eq_mul,mul_one] at hsum
    exact hsum.trans (by exact_mod_cast hc')
  refine X.one_capacity P N (e := s(b,t)) ?_
  intro q hq
  obtain ⟨_,_,M⟩ := step _ hq
  exact (M.force_second h B he (X.regular q) (hn _) ⟨hp⟩ D hop).resolve_right
    (fun hh => ht ⟨_,hq,hh⟩)

theorem type_two_bound (P : X.Plans) (hinj : C.DistinctInputs) :
    (∑ t ∈ X.neighbors (X.owner r), P.p t) ≤ 4 := by
  have h₁ := A.through_two h B D he hinj P
  have h₂ := A.swap.through_two h D B he hinj P
  have hne : s(x,z) ≠ s(y,z) := by
    have := tri_distinct A.books.choice.triangle
    rw [Ne,Sym2.eq_iff]
    grind only
  have hu : X.neighbors (X.owner r) = X.through (X.owner r) s(x,z) ∪ X.through (X.owner r) s(y,z) := by
    refine Subset.antisymm ?_ (union_subset (X.through_sub _ _) (X.through_sub _ _))
    intro t ht
    obtain ⟨e,w,f,M⟩ := X.mem_neighbors.mp ht
    have hm := M.left
    have hneq := M.demand h.feasible (X.regular r)
    rw [A.edge] at hneq
    rw [A.site,book_sides,mem_insert,mem_insert,mem_singleton] at hm
    rcases hm.resolve_left hneq with rfl|rfl
    · exact mem_union_left _ (X.mem_through.mpr ⟨_,_,M⟩)
    exact mem_union_right _ (X.mem_through.mpr ⟨_,_,M⟩)
  rw [hu,sum_union (X.disjoint_through _ h (X.regular r) hne)]
  linarith only [h₁,h₂]

end Frame
end
end RegularIndex
end Tuza.ColorPlan
