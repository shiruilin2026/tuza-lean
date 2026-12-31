import Tuza.GuardCertificate
import Tuza.RegularNeighbors
import Tuza.BasicPage

/-! # A basic spoke opposite a dispensable incidence (Lemma 13.5) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R : Finset (Sym2 V)} {f g w r a b k m t e p d q : Sym2 V} {P Q : PageGroup (Sym2 V)}
    {x y z u v l : V}

theorem CommonContact.join (W : C.CommonContact S T f g t) (ht : t ∉ extended G F) :
    C.PriorityJoin S T f g t :=
  ⟨W.first,W.second,W.left,W.right,ht,W.triad⟩

theorem PriorityJoin.not_distant (J : C.PriorityJoin S T f g t)
    (h : IsOptimal (triangles G) F)
    (A : C.SideContact S f e p k) (B : C.SideBase T g q a d r)
    (hp : C.OrdinarySpoke p) (hk : k ∉ extended G F)
    (hkt : k ≠ t) (hrt : r ≠ t) (hrk : r ≠ k) : ¬C.Distant S T d := by
  intro D
  have hnp : Near S T p := near_left A.triangle A.edge (by simp) (by simp)
  have hne := B.no_spoke hp
  have M := J.flip.requests h B.contact A hk hrt hkt hrk hne
  have hdp : d ≠ p := fun he => D.far (he.symm ▸ hnp)
  obtain ⟨i,hi,hd,hpi,_⟩ := M.base_spoke h B.call hp (B.separate h J.right) hdp
  obtain ⟨j,hj,hdj,hmiss⟩ := D
  obtain ⟨hi,hin⟩ := mem_sdiff.mp (mem_filter.mp hi).1
  obtain rfl := zone_owner h.feasible hi (mem_filter.mp hj).1 (zone_mem_of_support hd) hdj
  exact hmiss p (zone_mem_of_support hpi) hnp

theorem PriorityJoin.guard_spoke (J : C.PriorityJoin S T f g t)
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
    (hd : C.Dispensable T {f,g,t})
    (A : C.SideContact S f e p k) (hp : C.OrdinarySpoke p) (hk : k ∉ extended G F) :
    ∃ e' ∈ S, e' ≠ f ∧ ∃ p', C.OrdinarySpoke p' ∧ {e',p',t} ∈ triangles G := by
  by_cases hkt : k = t
  · exact ⟨_,A.edge,A.other,p,hp,hkt ▸ A.triangle⟩
  obtain ⟨u,v,w,x,y,rfl,rfl,rfl,rfl,rfl,hn⟩ := J.shape h.feasible
  rw [← book_sides] at hd
  obtain ⟨a,d,r,b,e',s,B⟩ := GuardLink.certificate J h hinj hd
  have hsp : C.OrdinarySpoke s(x,w) := by
    by_contra hw
    obtain ⟨h₁,h₂⟩ := B.distant hw
    by_cases hrk : r = k
    · exact J.not_distant h A B.second hp hk hkt B.right (hrk ▸ B.diff.symm) h₂
    exact J.not_distant h A B.first hp hk hkt B.left hrk h₁
  have hS := (h.feasible.valid _ J.left).subset (mem_singleton_self _)
  have hvx : G.Adj x v := (show G.Adj v x from
    triangle_subset_edges G hS (by simp [tri] : s(v,x) ∈ _)).symm
  have hvw : G.Adj v w := triangle_subset_edges G J.contact (by simp : s(v,w) ∈ _)
  obtain ⟨_,hi,hsp',_⟩ := id hsp
  have hxw : G.Adj x w := h.feasible.support_edge (mem_sdiff.mp (mem_filter.mp hi).1).1 hsp'
  refine ⟨s(x,v),by rw [eq_swap]; simp [tri],?_,_,hsp,?_⟩
  · simp at hn
    rw [ne_eq,Sym2.eq_iff]; grind only
  rw [← book_sides]
  exact triangle_mem G hvx hvw hxw.symm

/-- Lemma 13.5 for arbitrary singles. The witnessing demand may
change, but the red edge is exactly the red of the common contact. -/
theorem CommonContact.overlap_guard (W : C.CommonContact S T f g t)
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs) (ht : t ∉ extended G F)
    (hd : C.Dispensable T {f,g,t}) (he : e ∈ S) (hef : e ≠ f) (ha : C.BasicSpoke e R) :
    ∃ e' ∈ S, e' ≠ f ∧ ∃ p', C.OrdinarySpoke p' ∧ {e',p',t} ∈ triangles G := by
  obtain ⟨hR,p,k,hp,hk,rfl⟩ := ha
  obtain ⟨i,hi,hpi,_⟩ := id hp
  exact (W.join ht).guard_spoke h hinj hd
    ⟨he,hef,hR,⟨i,hi,hpi⟩,.inl hk⟩ hp hk

theorem SpokeFan.indispensable (A : C.SpokeFan u x y v P Q)
    (W : C.CommonContact (tri u x y) T s(x,y) g t)
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs) (ht : t ∉ extended G F)
    (hl : Two (C.HasBasicTip x y)) : ¬ C.Dispensable T {s(x,y),g,t} := by
  intro hd
  have hn := A.distinct h.feasible
  simp at hn
  have hx : s(u,x) ∈ tri u x y := by simp [tri]
  have hy := tip_edge u x y
  have hfx : s(u,x) ≠ s(x,y) := by rw [ne_eq,Sym2.eq_iff]; grind only
  have hfy : s(u,y) ≠ s(x,y) := by rw [ne_eq,Sym2.eq_iff]; grind only
  have hxy : s(u,x) ≠ s(u,y) := by rw [ne_eq,Sym2.eq_iff]; grind only
  have hA : C.BasicKey s(u,x) s(u,v) := ⟨A.outer,_,A.spoke.nonbase,A.contact⟩
  have hB : C.BasicKey s(u,y) s(u,v) := ⟨A.outer,_,A.flip.spoke.nonbase,A.flip.contact⟩
  obtain ⟨e,he,hef,p,hp,hJ⟩ := W.overlap_guard h hinj ht hd hx hfx
    ⟨A.contact,_,_,A.spoke,A.outer,rfl⟩
  have heq : C.BasicKey e t := ⟨ht,p,hp.nonbase,hJ⟩
  obtain ⟨k,hk,hkt⟩ := hl.basic_keys.avoid t
  have hkt' : k ≠ s(u,v) := by
    intro hh
    obtain ⟨_,w,_,hw⟩ := hk
    exact A.red_ne hw hh.symm
  rw [tri_edges,mem_insert,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · exact C.no_list_triple h A.single W.left hy hx hfy.symm hfx.symm hxy.symm
      hk.plain hB.plain heq.any hkt' hkt (A.red_ne W.triad)
  · exact hef rfl
  exact C.no_list_triple h A.single W.left hx hy hfx.symm hfy.symm hxy
    hk.plain hA.plain heq.any hkt' hkt (A.red_ne W.triad)

theorem ShortSpoke.guard_red (A : C.ShortSpoke S f e p r P)
    (W : C.CommonContact S T f g t) (h : IsOptimal (triangles G) F)
    (hinj : C.DistinctInputs) (ht : t ∉ extended G F) (hd : C.Dispensable T {f,g,t})
    (hempty : ∀ a ∈ S, a ≠ f → a ≠ e → C.basicTriangles a = ∅) : t = r := by
  obtain ⟨a,ha,haf,b,hb,hJ⟩ := W.overlap_guard h hinj ht hd A.second A.diff.symm
    ⟨A.triangle,_,_,A.ordinary,A.outer,rfl⟩
  have hae : a = e := by
    by_contra hn
    have hm := C.mem_basicTriangles.mpr ⟨hJ,b,hb.nonbase,t,ht,rfl⟩
    rw [hempty a ha haf hn] at hm
    exact notMem_empty _ hm
  exact A.unique _ (hae ▸ (show C.BasicKey a t from ⟨ht,b,hb.nonbase,hJ⟩))

end Tuza.ColorPlan
