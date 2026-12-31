import Tuza.SpecialShared

/-! # Two special bases at vertex-disjoint singles -/
namespace Tuza.ColorPlan
open Finset Sym2 Adjacent
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {P Q : PageGroup (Sym2 V)}
    {x y z u v w a b j l m t q : V} {r k : Sym2 V}

theorem JoinedTip.choose (h : C.JoinedTip x y z t) :
    ∃ l r, (l = x ∨ l = y) ∧ C.OpenTip l z t r := by
  rcases h with ⟨r,ht⟩|⟨r,ht⟩
  · exact ⟨x,r,.inl rfl,ht⟩
  exact ⟨y,r,.inr rfl,ht⟩

/-- When the combined list is narrow, both basic lists are the
same pair. In particular both loose edges are through z. -/
theorem SpecialLists.narrow (L : C.SpecialLists x y z)
    (hn : ¬ Three (C.JoinedTip x y z)) (h : IsOptimal (triangles G) F)
    (hs : {tri x y z} ∈ F) :
    (∃ k, C.BaseKey s(x,z) k) ∧ (∃ k, C.BaseKey s(y,z) k) ∧
      Two (fun t => C.BasicTipKey x z t s(z,t) ∧ C.BasicTipKey y z t s(z,t)) := by
  obtain ⟨hb,hb',hy⟩ := L.width.resolve_left hn
  have pair (t) (ht : C.HasBasicTip x z t) :
      C.BasicTipKey x z t s(z,t) ∧ C.BasicTipKey y z t s(z,t) := by
    obtain ⟨a,b,ha,hb,hab⟩ := hy
    have ht' : C.HasBasicTip y z t := by
      by_cases hta : t = a
      · exact hta.symm ▸ ha
      by_cases htb : t = b
      · exact htb.symm ▸ hb
      exact False.elim (hn ⟨t,a,b,.inl ht.option,.inr ha.option,.inr hb.option,hta,htb,hab⟩)
    obtain ⟨r,hr⟩ := ht
    obtain ⟨s,hs'⟩ := ht'
    have swap {a r} (w : C.BasicTipKey a z t r) : C.BasicTipKey z a t r :=
      ⟨w.openTip.swap.triangle,w.2.1,w.openTip.swap.edge⟩
    have hs₁ : {tri z x y} ∈ F := by rw [tri_rotate]; exact hs
    obtain ⟨rfl,rfl⟩ := (swap hr).fan (swap hs') h hs₁
    exact ⟨hr,hs'⟩
  obtain ⟨t,q,ht,hq,hne⟩ := L.first
  exact ⟨hb,hb',t,q,pair t ht,pair q hq,hne⟩

namespace Twin
variable (D : C.Twin P Q u v w x y z a b j)
include D

/-- A tip equal to a closing endpoint of the other single must use
its tagged edge at the extra vertex. -/
theorem through_extra (h : IsOptimal (triangles G) F)
    (hl : l = x ∨ l = y) (hm : m = a ∨ m = b)
    (X : C.OpenTip l z m r) : r = s(z,m) := by
  obtain ⟨k,hk⟩ := X.classed
  exact X.side.resolve_left fun he =>
    D.cross h hl hm (triangle_subset_edges G X.triangle (tip_edge _ _ _)) (he ▸ hk)

/-- Among a and b only one can be a tip on the left, and neither
can be a tip when z is the opposite base endpoint w. -/
theorem few_ends (h : IsOptimal (triangles G) F) :
    (¬ C.JoinedTip x y z a ∨ ¬ C.JoinedTip x y z b) ∧
      (z = w → ¬ C.JoinedTip x y z a ∧ ¬ C.JoinedTip x y z b) := by
  have edge (m) (hm : m = a ∨ m = b) (ht : C.JoinedTip x y z m) :
      s(z,m) ∈ G.edgeSet ∧ ∃ k, C.Tag s(z,m) k := by
    obtain ⟨l,r,hl,X⟩ := ht.choose
    exact ⟨triangle_subset_edges G X.triangle (by simp [tri]),
      D.through_extra h hl hm X ▸ X.classed⟩
  constructor
  · refine or_iff_not_imp_left.mpr fun ha hb => ?_
    obtain ⟨hza,_,hta⟩ := edge a (.inl rfl) (not_not.mp ha)
    obtain ⟨hzb,_,htb⟩ := edge b (.inr rfl) hb
    have h₁ : s(a,b) ∈ tri a b j := by simp [tri]
    have hab := triangle_subset_edges G
      ((h.feasible.valid _ D.right.single).subset (mem_singleton_self _)) h₁
    have ht := triangle_mem G (show G.Adj a b from hab) (show G.Adj z b from hzb).symm
      (show G.Adj z a from hza)
    rw [book_sides,Sym2.eq_swap (a := a) (b := z),Sym2.eq_swap (a := b) (b := z)] at ht
    exact C.no_two_loose h (C.single_nonbase h.feasible D.right.single h₁) ht hta htb
  · intro heq
    subst z
    constructor
    · intro ha
      obtain ⟨_,_,hk⟩ := edge _ (.inl rfl) ha
      exact C.tag_out h.feasible hk (support_subset_occupied (mem_filter.mp D.right.book).1
        (D.right.toClosingSite.spoke h.feasible))
    · intro hb
      obtain ⟨_,_,hk⟩ := edge _ (.inr rfl) hb
      exact C.tag_out h.feasible hk (support_subset_occupied (mem_filter.mp D.right.book).1
        (D.right.toClosingSite.swap.spoke h.feasible))

theorem isolated_basic (h : IsOptimal (triangles G) F) (L : C.SpecialLists x y z)
    (hj : Off j x y z) (hz : z ≠ a ∧ z ≠ b)
    (ht : C.HasBasicTip a j t) (ht' : Off t x y z) (hn : j = u → t ≠ w) : False := by
  obtain ⟨r,hr⟩ := ht
  have hm : Off a x y z :=
    ⟨(D.corners h.feasible (.inl rfl) (.inl rfl)).symm,
      (D.corners h.feasible (.inr rfl) (.inl rfl)).symm,hz.1.symm⟩
  exact D.isolated h L ⟨.inl rfl,hr.openTip,hn⟩ (.inr hr.2.1) hm hj ht'

/-- A narrow right-hand pair cannot lie entirely on the left
single, whose edges are ordinary nonbases. -/
theorem narrow_right (h : IsOptimal (triangles G) F) (L : C.SpecialLists x y z)
    (R : C.SpecialLists a b j) (hn : ¬ Three (C.JoinedTip a b j))
    (hj : Off j x y z) (hz : z ≠ a ∧ z ≠ b) : False := by
  obtain ⟨_,hb,t,q,⟨ht,_⟩,⟨hq,_⟩,hne⟩ := R.narrow hn h D.right.single
  have hu : j ≠ u := fun he => D.right.extra_no_base h he hb
  have inside (n) (hn : C.HasBasicTip a j n) : n = x ∨ n = y ∨ n = z := by
    by_contra! hout
    exact D.isolated_basic h L hj hz hn hout (fun he => False.elim (hu he))
  have ht' := inside t ⟨_,ht⟩
  have hq' := inside q ⟨_,hq⟩
  have hm : s(t,q) ∈ tri x y z := edge_of_endpoints ht' hq' hne
  have he := triangle_subset_edges G ((h.feasible.valid _ D.left.single).subset (mem_singleton_self _)) hm
  have htj := triangle_subset_edges G ht.1 (by simp [tri] : s(j,t) ∈ tri a j t)
  have hqj := triangle_subset_edges G hq.1 (by simp [tri] : s(j,q) ∈ tri a j q)
  have hT := triangle_mem G (show G.Adj t q from he) (show G.Adj j q from hqj).symm
    (show G.Adj j t from htj)
  rw [book_sides,Sym2.eq_swap (a := t) (b := j),Sym2.eq_swap (a := q) (b := j)] at hT
  exact C.no_two_loose h (C.single_nonbase h.feasible D.left.single hm) hT
    (k := s(j,t)) (.inl ⟨ht.2.1,rfl⟩) (l := s(j,q)) (.inl ⟨hq.2.1,rfl⟩)

theorem many_right (h : IsOptimal (triangles G) F) (L : C.SpecialLists x y z)
    (R : C.SpecialLists a b j) (hj : Off j x y z) (hz : z ≠ a ∧ z ≠ b)
    (hw : z ≠ w) : False := by
  by_cases hn : Three (C.JoinedTip a b j)
  case neg => exact D.narrow_right h L R hn hj hz
  have hends := D.flip.few_ends h
  have choose : ∃ t, C.JoinedTip a b j t ∧ Off t x y z ∧ (j = u → t ≠ w) := by
    by_cases hu : j = u
    · obtain ⟨t,ht,htz,htw⟩ := hn.avoid z w
      obtain ⟨hx,hy⟩ := hends.2 hu
      exact ⟨t,ht,⟨fun he => hx (he ▸ ht),fun he => hy (he ▸ ht),htz⟩,fun _ => htw⟩
    rcases hends.1 with hx|hy
    · obtain ⟨t,ht,htz,hty⟩ := hn.avoid z y
      exact ⟨t,ht,⟨fun he => hx (he ▸ ht),hty,htz⟩,fun he => False.elim (hu he)⟩
    obtain ⟨t,ht,htz,htx⟩ := hn.avoid z x
    exact ⟨t,ht,⟨htx,fun he => hy (he ▸ ht),htz⟩,fun he => False.elim (hu he)⟩
  obtain ⟨t,ht,ho,ha⟩ := choose
  obtain ⟨m,k,hm,Z⟩ := ht.choose
  have hm' : Off m x y z := ⟨(D.corners h.feasible (.inl rfl) hm).symm,
    (D.corners h.feasible (.inr rfl) hm).symm,by grind only⟩
  exact D.isolated h L ⟨hm,Z,ha⟩ (.inl hw) hm' hj ho

theorem apart (h : IsOptimal (triangles G) F) (L : C.SpecialLists x y z)
    (R : C.SpecialLists a b j) (hj : Off j x y z) (hz : z ≠ a ∧ z ≠ b) : False := by
  by_cases hw : z = w
  case neg => exact D.many_right h L R hj hz hw
  by_cases hu : j = u
  case neg => exact D.flip.many_right h R L ⟨hz.1,hz.2,hj.2.2.symm⟩ ⟨hj.1,hj.2.1⟩ hu
  obtain ⟨t,ht,htw⟩ := R.first.avoid w
  obtain ⟨hx,hy⟩ := (D.flip.few_ends h).2 hu
  have ho : Off t x y z := ⟨fun he => hx (.inl (he ▸ ht.option)),
    fun he => hy (.inl (he ▸ ht.option)),hw.symm ▸ htw⟩
  exact D.isolated_basic h L hj hz ht ho (fun _ => htw)

end Twin
end Tuza.ColorPlan
