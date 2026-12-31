import Tuza.TicketGraph

/-! # The conditional bits are the actual crossing tests

Under activation of the base contact the recorded extra test is
exactly inactivity of the named basic spoke contact. Simultaneous
reciprocal activations therefore enable a common purchase.
-/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {a b x y : V} {t : Bool} {D : Tickets.Tests V}

def Simultaneous (c : V → Bool) (e f : Sym2 V) :=
  Cut.same c e = false ∧ Cut.same c f = false

structure NamedSpoke (C : ColorPlan G F) (e f r : Sym2 V) : Prop where
  first : ∃ S, {S} ∈ F ∧ e ∈ S
  partner : C.OrdinarySpoke f
  red : r ∉ extended G F
  triangle : {e,f,r} ∈ triangles G

theorem NamedSpoke.basic {e f r : Sym2 V} (A : C.NamedSpoke e f r) :
    C.BasicSpoke e {e,f,r} := ⟨A.triangle,_,_,A.partner,A.red,rfl⟩

theorem TicketProbe.named (P : C.TicketProbe b x a y t) (h : IsFeasible (triangles G) F) :
    ∃ e f r, C.NamedSpoke e f r ∧ (e = s(b,a) ∨ r = s(x,a)) ∧
    ∀ c : V → Bool, c b ≠ c x → c a = c x →
      (¬Simultaneous c e f ↔ (c y == c b) = t) := by
  cases P.kind with
  | first hp hr _ =>
    refine ⟨_,_,_,⟨P.single,hp,hr.out,?_⟩,.inl rfl,?_⟩
    · rw [← book_sides]
      exact triangle_mem G (P.single.adj h) hr.adj (hp.adj h).symm
    intro c hx ha
    simp [Simultaneous,ha,hx]
    exact eq_comm
  | second hp hr _ =>
    refine ⟨_,_,_,⟨P.single,hp,hr.out,?_⟩,.inl rfl,?_⟩
    · rw [pair_comm,← book_sides]
      exact triangle_mem G (P.single.adj h) (hp.adj h) hr.adj.symm
    intro c hx ha
    unfold Simultaneous
    simp only [Cut.same_mk,ha]
    cases hb : c b <;> cases hu : c x <;> cases c y <;> simp_all
  | shared hp hs _ =>
    have hy : G.Adj a y := triangle_subset_edges G
      ((h.valid _ hs).subset (mem_singleton_self _)) (by simp [tri] : s(a,y) ∈ _)
    refine ⟨s(a,y),_,_,⟨⟨_,hs,by simp [tri]⟩,hp.rev,P.red.out,?_⟩,.inr rfl,?_⟩
    · exact triangle_mem G hy (hp.adj h).symm P.red.adj
    intro c hx ha
    unfold Simultaneous
    simp only [Cut.same_mk,ha]
    cases hb : c b <;> cases hu : c x <;> cases c y <;> simp_all

theorem UseOn.contact (U : C.UseOn D a) (h : IsFeasible (triangles G) F) :
    {demandAt D a,s(D.b,D.x),redAt D a} ∈ C.baseTriangles (demandAt D a) ∧
      redAt D a ∉ extended G F := by
  unfold UseOn at U
  unfold demandAt redAt
  split_ifs at *
  · refine ⟨?_,U.red.out⟩
    have ht := U.contact h
    rw [book_sides,insert_comm,eq_swap (a := D.x) (b := D.b)] at ht
    exact ht
  refine ⟨?_,U.red.out⟩
  have ht := U.contact h
  rw [book_sides,insert_comm] at ht
  exact ht

omit [DecidableEq V] [Fintype V] in
theorem activation (D : Tickets.Tests V) (a : V) (c : V → Bool) :
    D.cross c ∧ D.active a c ↔ Simultaneous c (demandAt D a) s(D.b,D.x) := by
  unfold Tickets.Tests.cross Tickets.Tests.active spin Simultaneous demandAt
  cases D.side a <;> simp only [Bool.false_eq_true,↓reduceIte,Cut.same_mk] <;>
    cases c D.b <;> cases c D.x <;> cases c a <;> decide

theorem ProbeOn.activation (P : C.ProbeOn D a) (h : IsFeasible (triangles G) F) :
    ∃ e f r, C.NamedSpoke e f r ∧ (e = demandAt D a ∨ r = redAt D a) ∧
      ∀ c, D.cross c ∧ D.need a c ↔
        Simultaneous c (demandAt D a) s(D.b,D.x) ∧ ¬Simultaneous c e f := by
  have he : ∃ e f r, C.NamedSpoke e f r ∧ (e = demandAt D a ∨ r = redAt D a) ∧
      ∀ c, D.cross c → D.active a c → (¬Simultaneous c e f ↔ D.extra a c) := by
    unfold ProbeOn at P
    unfold demandAt redAt
    cases hs : D.side a
    · rw [hs] at P
      obtain ⟨e,f,r,H,hn,hh⟩ := P.named h
      refine ⟨_,_,_,H,hn,?_⟩
      intro c hc ha
      unfold Tickets.Tests.active spin at ha
      unfold Tickets.Tests.cross spin at hc
      rw [hs] at ha
      exact hh c (by simpa [ne_comm] using hc) (by
        cases hb : c D.b <;> cases hx : c D.x <;> cases hy : c a <;> simp_all)
    rw [hs] at P
    obtain ⟨e,f,r,H,hn,hh⟩ := P.named h
    refine ⟨_,_,_,H,hn,?_⟩
    intro c hc ha
    unfold Tickets.Tests.active spin at ha
    unfold Tickets.Tests.cross spin at hc
    rw [hs] at ha
    rw [hh c (by simpa using hc) (by simpa using ha)]
    unfold Tickets.Tests.extra spin
    cases hb : c D.b <;> cases hx : c D.x <;> cases c (D.tip a) <;>
      cases D.want a <;> simp_all
  obtain ⟨e,f,r,H,hn,hh⟩ := he
  refine ⟨_,_,_,H,hn,fun c => ?_⟩
  rw [← ColorPlan.activation,Tickets.Tests.need,← and_assoc]
  exact and_congr_right fun h => (hh c h.1 h.2).symm

end Tuza.ColorPlan
