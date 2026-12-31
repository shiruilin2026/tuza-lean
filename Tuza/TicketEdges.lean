import Tuza.RegularHead
import Tuza.TicketUnion

/-! # Edge types at the endpoints of a released base (§18)

A use is oriented with its single at b and its exterior edge at x.
For a fixed third vertex the reverse orientation is impossible.
-/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {a b x y u v : V} {e f r : Sym2 V} {T : Finset (Sym2 V)}

def TicketSingle (F : GroupFamily (Sym2 V)) (u v : V) : Prop :=
  ∃ S, {S} ∈ F ∧ s(u,v) ∈ S

structure TicketOuter (G : SimpleGraph V) (F : GroupFamily (Sym2 V)) (u v : V) : Prop where
  adj : G.Adj u v
  out : s(u,v) ∉ extended G F

def TicketBase (C : ColorPlan G F) (b x : V) : Prop := ∃ d, C.Calls s(b,x) d

structure TicketUse (C : ColorPlan G F) (b x a : V) : Prop where
  base : C.TicketBase b x
  single : TicketSingle F b a
  red : TicketOuter G F x a

omit [Fintype V] [DecidableEq V] in
theorem TicketSingle.rev (A : TicketSingle F u v) : TicketSingle F v u := by
  obtain ⟨S,hs,he⟩ := A
  exact ⟨S,hs,eq_swap ▸ he⟩

theorem TicketSingle.adj (A : TicketSingle F u v) (h : IsFeasible (triangles G) F) :
    G.Adj u v := by
  obtain ⟨S,hs,he⟩ := A
  exact triangle_subset_edges G ((h.valid _ hs).subset (mem_singleton_self _)) he

theorem TicketSingle.no_spoke (A : TicketSingle F u v) (B : C.OrdinarySpoke s(u,v)) :
    False := by
  obtain ⟨S,hs,he⟩ := A
  exact B.off_single hs he

theorem TicketSingle.no_outer (A : TicketSingle F u v) (B : TicketOuter G F u v) :
    False := by
  obtain ⟨S,hs,he⟩ := A
  exact B.out (mem_union_left _ (IsFeasible.single_sub hs he))

theorem TicketOuter.rev (A : TicketOuter G F u v) : TicketOuter G F v u :=
  ⟨A.adj.symm,by rw [eq_swap]; exact A.out⟩

theorem TicketOuter.no_spoke (A : TicketOuter G F u v) (B : C.OrdinarySpoke s(u,v)) :
    False := A.out (mem_union_left _ (in_old_support (mem_sdiff.mp B.nonbase).1))

theorem TicketOuter.no_single_pair (A : TicketOuter G F u a) (h : IsOptimal (triangles G) F)
    (C : ColorPlan G F) (B : TicketOuter G F v a) (H : TicketSingle F u v) : False := by
  have ht := triangle_mem G (H.adj h.feasible) B.adj A.adj.symm
  rw [book_sides] at ht
  obtain ⟨_,hs,he⟩ := H
  exact C.no_two_loose h (C.single_nonbase h.feasible hs he) ht
    (k := s(u,a)) (l := s(v,a)) (.inl ⟨A.out,rfl⟩) (.inl ⟨B.out,rfl⟩)

theorem TicketOuter.no_spoke_pair (A : TicketOuter G F u a) (h : IsOptimal (triangles G) F)
    (B : TicketOuter G F v a) (H : C.OrdinarySpoke s(u,v)) : False :=
  H.no_loose_pair h A.adj B.adj (.inl A.out) (.inl B.out)

namespace TicketBase
variable (B : C.TicketBase b x)
include B

theorem rev : C.TicketBase x b := by unfold TicketBase; rw [eq_swap]; exact B

theorem blue (h : IsFeasible (triangles G) F) : s(b,x) ∈ C.blue := B.choose_spec.blue h

theorem adj (h : IsFeasible (triangles G) F) : G.Adj b x :=
  h.occupied_edges (in_old_support (mem_sdiff.mp (B.blue h)).1)

theorem no_two_red (h : IsOptimal (triangles G) F) (ht : {s(b,x),e,f} ∈ triangles G)
    (he : C.Red e) (hf : C.Red f) : False := by
  have hb := B.blue h.feasible
  have hn : C.Nonface {s(b,x),e,f} := fun i hi hs =>
    disjoint_left.mp (C.block_disjoint_ordinary h.feasible hi) (mem_sdiff.mp hb).1
      (hs (mem_insert_self _ _))
  have hc : C.compulsory ⊆ occupied (F \ C.B) := by
    intro z hz
    obtain ⟨_,hi,he⟩ := mem_biUnion.mp hz
    exact support_subset_occupied (mem_filter.mp (mem_sdiff.mp hi).1).1 (fixed_subset _ he)
  have hu : Disjoint {s(b,x),e,f} C.compulsory := by
    refine disjoint_left.mpr ?_
    intro z hz hm
    rw [mem_insert,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact (mem_sdiff.mp hb).2 hm
    · exact C.red_out h.feasible he (hc hm)
    exact C.red_out h.feasible hf (hc hm)
  have hh := C.two_blue h ht hn hu
  have hs : ({s(b,x),e,f} : Finset _) ∩ C.blue ⊆ {s(b,x)} := by
    intro z hz
    obtain ⟨hz,hm⟩ := mem_inter.mp hz
    rw [mem_insert,mem_insert,mem_singleton] at hz
    have hm' := (mem_sdiff.mp hm).1
    exact mem_singleton.mpr (hz.resolve_right (fun hq => hq.elim
      (fun hq => C.red_out h.feasible he (hq ▸ hm')) (fun hq => C.red_out h.feasible hf (hq ▸ hm'))))
  have := hh.trans (card_le_card hs)
  simp at this

theorem no_outer_pair (h : IsOptimal (triangles G) F)
    (A : TicketOuter G F b y) (H : TicketOuter G F x y) : False :=
  B.no_two_red h (by rw [← book_sides]; exact triangle_mem G (B.adj h.feasible) H.adj A.adj.symm)
    (.inl A.out) (.inl H.out)

theorem no_outer_spoke (h : IsOptimal (triangles G) F)
    (A : TicketOuter G F b y) (H : C.OrdinarySpoke s(x,y)) : False := by
  have ht := triangle_mem G (B.adj h.feasible) (H.adj h.feasible) A.adj.symm
  have hb := B.blue h.feasible
  have hf := H.blue
  obtain ⟨_,i,hi,he,_⟩ := B
  obtain ⟨j,hj,hf',_⟩ := H
  have hr : C.Red s(b,y) := .inl A.out
  by_cases hn : i = j
  · subst j
    have hh := C.red_inter h.feasible ht (tip_edge _ _ _) hr (mem_filter.mp (C.ordinary hi)).1
    have heq := card_le_one.mp hh _
      (mem_inter.mpr ⟨by simp [tri],fixed_subset _ he⟩) _ (mem_inter.mpr ⟨by simp [tri],hf'⟩)
    rw [Sym2.eq_iff] at heq
    have := tri_distinct ht
    grind only
  exact C.no_two_books h ht (by rw [tri,eq_swap (a := y) (b := b)]) (C.red_out h.feasible hr)
    hb hf (C.ordinary hi) hj hn (fixed_subset _ he) hf'

end TicketBase

namespace TicketUse
variable (A : C.TicketUse b x a)
include A

theorem distinct (h : IsFeasible (triangles G) F) : a ≠ b ∧ a ≠ x :=
  ⟨(A.single.adj h).ne.symm,A.red.adj.ne.symm⟩

theorem not_rev : ¬ C.TicketUse x b a := fun H => H.single.no_outer A.red

theorem triangle (h : IsFeasible (triangles G) F) : tri b x a ∈ triangles G :=
  triangle_mem G (A.base.adj h) A.red.adj (A.single.adj h).symm

theorem contact (h : IsFeasible (triangles G) F) : tri b x a ∈ C.baseTriangles s(b,a) := by
  obtain ⟨d,hd⟩ := A.base
  exact C.mem_baseTriangles.mpr ⟨A.triangle h,_,d,_,hd,.inl A.red.out,
    by rw [book_sides,insert_comm]⟩

end TicketUse
end Tuza.ColorPlan
