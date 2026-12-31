import Tuza.ThirdPrice
import Tuza.TicketReciprocal
import Tuza.TicketPair

/-! # The conditional tickets with the shared-red third addition (§17)

Use the same labels as SharedR. Here the long contact R need not exist.
The two possible orientations of the second addition are separated by
the test on the short spoke vz.
-/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)


structure ThirdSpoke (C : ColorPlan G F) (u v x z : V) (d : Sym2 V) : Prop where
  lengths : C.ThirdGrowth (tri u v x) s(u,v) s(v,x) s(u,x) s(x,z)
  third : C.SideBase (tri u v x) s(u,v) s(u,x) s(u,z) d s(x,z)
  spoke : C.OrdinarySpoke s(v,z)

include h in
theorem ThirdGrowth.spoke_form
    (A : C.ThirdGrowth (tri u v x) s(u,v) s(v,x) s(u,x) r)
    (H : C.SideBase (tri u v x) s(u,v) s(u,x) a d r)
    (ht : {s(v,x),p,r} ∈ triangles G) (hp : C.OrdinarySpoke p) :
    ∃ z, r = s(x,z) ∧ a = s(u,z) ∧ p = s(v,z) ∧ C.ThirdSpoke u v x z d := by
  obtain ⟨c,hc,he,hall⟩ := C.exterior_vertex h.feasible A.single A.last
    (.inr (H.exterior A.basic.1).2) A.basic.1
  have he' := hall _ A.second A.basic.any
  have hn := tri_distinct ((h.feasible.valid _ A.single).subset (mem_singleton_self _))
  have hcx : c = x := by
    rw [Sym2.mem_iff] at he he'
    grind only
  subst c
  obtain ⟨z,rfl⟩ := mk_from_mem hc
  have huz : u ≠ z := by
    rintro rfl
    exact A.basic.1 (mem_union_left _ (IsFeasible.single_sub A.single (by rw [eq_swap]; exact A.last)))
  have hvz : v ≠ z := by
    rintro rfl
    exact A.basic.1 (mem_union_left _ (IsFeasible.single_sub A.single (by rw [eq_swap]; exact A.second)))
  obtain rfl := H.tip_form huz
  have hp' : p = s(v,z) := by
    obtain ⟨i,j,k,he,rfl,hr,_⟩ := named_contact ht rfl
    rw [Sym2.eq_iff] at he hr ⊢
    grind only
  subst p
  exact ⟨_,rfl,rfl,rfl,A,H,hp⟩

namespace ThirdSpoke
variable (A : C.ThirdSpoke u v x z d)
include A h

omit h in
theorem red : TicketOuter G F x z :=
  ⟨triangle_subset_edges G A.third.triangle (by simp : s(x,z) ∈ _),A.lengths.basic.1⟩

theorem short_sole : C.SoleProbe v x z := by
  intro T ht
  obtain ⟨ht,p,hp,k,hk,rfl⟩ := C.mem_basicTriangles.mp ht.basic
  obtain rfl := A.lengths.unique _ ⟨hk,p,hp,ht⟩
  have hvx : G.Adj v x := triangle_subset_edges G ht (by simp : s(v,x) ∈ _)
  have hh := triangle_mem G hvx A.red.adj (A.spoke.adj h.feasible).symm
  rw [book_sides] at hh ⊢
  exact contact_of_same_red ht hh rfl rfl

omit h in
theorem third_probe : C.TicketProbe u z x v false := by
  refine ⟨⟨⟨_,A.third.call⟩,⟨_,A.lengths.single,A.third.edge⟩,A.red.rev⟩,
    .shared A.spoke.rev ?_ ?_⟩
  · rw [tri_rotate,tri_swap,← tri_rotate]
    exact A.lengths.single
  rintro ⟨T,hT⟩
  obtain ⟨ht,p,hp,k,hk,rfl⟩ := C.mem_basicTriangles.mp hT.basic
  exact A.lengths.empty _ ⟨hk,p,hp,ht⟩

omit h in
theorem no_third_reciprocal (U : C.TicketUse z u v) : False :=
  TicketSingle.no_outer ⟨_,A.lengths.single,A.lengths.first⟩ U.red

theorem short_probes (J : C.SideBase (tri u v x) s(u,v) s(v,x) b l t)
    (ho : t ∉ extended G F) :
    ∃ w, (b = s(v,w) ∧ t = s(x,w) ∧ C.TicketProbe v w x z true ∧ ¬ C.TicketUse w v z) ∨
      (b = s(x,w) ∧ t = s(v,w) ∧ C.TicketProbe x w v z false) := by
  obtain ⟨α,β,w,he,rfl,rfl,_⟩ := named_contact J.triangle rfl
  have hr : TicketOuter G F β w := ⟨triangle_subset_edges G J.triangle (by simp : s(β,w) ∈ _),ho⟩
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨w,.inl ⟨rfl,rfl,⟨⟨⟨_,J.call⟩,⟨_,A.lengths.single,J.edge⟩,hr.rev⟩,
      .first A.spoke A.red (A.short_sole h)⟩,fun U => U.red.no_spoke A.spoke⟩⟩
  refine ⟨w,.inr ⟨rfl,rfl,⟨⟨_,J.call⟩,⟨_,A.lengths.single,by rw [eq_swap]; exact J.edge⟩,hr.rev⟩,
    .second A.spoke A.red ?_⟩⟩
  intro T ht
  rw [eq_swap] at ht
  rw [tri_swap]
  exact A.short_sole h T ht

variable (J : C.SideBase (tri u v x) s(u,v) s(v,x) s(x,w) l s(v,w))
    (ho : s(v,w) ∉ extended G F)
include J ho

theorem reciprocal_contact (U : C.TicketUse w x z) :
    C.BasicSpoke s(w,z) (tri w z v) ∧ {s(w,z),s(x,w),s(x,z)} ∈ triangles G := by
  have hr : TicketOuter G F v w := ⟨triangle_subset_edges G J.triangle (by simp : s(v,w) ∈ _),ho⟩
  have ht := triangle_mem G (U.single.adj h.feasible) (A.spoke.adj h.feasible).symm hr.adj
  refine ⟨⟨ht,_,_,A.spoke.rev,hr.rev.out,by rw [book_sides,pair_comm]⟩,?_⟩
  rw [eq_swap (a := x) (b := w),eq_swap (a := x) (b := z),← book_sides]
  exact triangle_mem G (U.single.adj h.feasible) A.red.adj.symm (U.base.adj h.feasible).symm

omit ho in
theorem light_fresh (L : C.TicketUse x w u ∨ C.TicketUse w x u) : False := by
  rcases L with L|L
  · have ha : G.Adj u x := triangle_subset_edges G A.third.triangle (by simp : s(u,x) ∈ _)
    have hb := triangle_mem G ha (L.base.adj h.feasible) L.red.adj
    rw [book_sides,pair_comm] at hb
    have hv := C.mem_fullTriangles.mpr
      ⟨hb,_,J.call.blue h.feasible,_,.inl L.red.rev.out,rfl⟩
    rw [A.lengths.singleton h A.third,mem_singleton] at hv
    have hh := (C.basic_triangle_iff A.lengths.single A.lengths.last
      hb A.third.triangle rfl rfl A.third.contact.occupied L.red.rev.out).mpr hv
    have hxz := A.red.adj.ne
    have hxu := ha.ne
    have huz := (show C.TicketBase u z from ⟨_,A.third.call⟩).adj h.feasible
    rw [Sym2.eq_iff] at hh
    have := huz.ne
    grind only
  exact TicketSingle.no_outer ⟨_,A.lengths.single,by rw [eq_swap]; exact A.third.edge⟩ L.red

include hinj
/-- A further use sharing the reciprocal basic red vw would put
v on the source base paired with xw. That source has base uz. -/
theorem no_more (ht : {T} ∈ F) (hw : s(w,z) ∈ T)
    (B : C.SideBase T s(w,z) e p q s(v,w)) : False := by
  have hv : v ∈ p := by
    have hne : e ≠ p := B.contact.miss h.feasible ht B.edge
    rcases triangle_two_edges B.triangle (by simp : s(v,w) ∈ _) (by simp : v ∈ _)
        (by simp : e ∈ _) (by simp : p ∈ _) hne with hv|hv
    · have hvw : G.Adj v w := triangle_subset_edges G J.triangle (by simp : s(v,w) ∈ _)
      have he := triangle_ends ((h.feasible.valid _ ht).subset (mem_singleton_self _))
        B.edge hw hv (by simp : w ∈ _) hvw.ne
      exact False.elim (ho (mem_union_left _ (IsFeasible.single_sub ht he)))
    exact hv
  have hh : C.Calls s(x,w) l := J.call
  have hu : G.Adj w z := triangle_subset_edges G
    ((h.feasible.valid _ ht).subset (mem_singleton_self _)) hw
  have hr := A.red
  have ht' := triangle_mem G hu hr.adj.symm
    (show G.Adj x w from (show C.TicketBase x w from ⟨l,J.call⟩).adj h.feasible)
  rw [book_sides,eq_swap (a := w) (b := x),eq_swap (a := z) (b := x)] at ht'
  have hn := (A.lengths.short_distinct h A.third A.lengths.basic.1 J
    (.inl ⟨ho,rfl⟩ : C.Tag s(v,w) s(v,w))).1
  have P := C.two_base_contacts h hinj ht hw B.edge B.other.symm ht' B.triangle rfl rfl
    hh B.call (.inl A.lengths.basic.1) B.red (.inl ⟨A.lengths.basic.1,rfl⟩) (.inl ⟨ho,rfl⟩) hn.symm
  have Q := A.lengths.short_pair h hinj A.third A.lengths.basic.1 J
  obtain rfl := P.unique h.feasible Q.symm
  obtain rfl := B.call.same_input A.third.call h.feasible hinj
  have h₁ := (A.spoke.adj h.feasible).ne
  have h₂ := (tri_distinct ((h.feasible.valid _ A.lengths.single).subset (mem_singleton_self _))).1
  rw [Sym2.mem_iff] at hv
  grind only

end ThirdSpoke
end Tuza.ColorPlan
