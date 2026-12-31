import Tuza.TicketEdges

/-! # The three conditional tests at one base

The boolean argument records which endpoint the extra vertex should
match when the specified spoke is inactive. It is true for b, false for x.
-/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {a b x y u v : V} {t : Bool}

theorem TicketOuter.no_triangle (A : TicketOuter G F u a) (h : IsOptimal (triangles G) F)
    (B : TicketOuter G F v a) (H : TicketOuter G F u v) : False := by
  have ht := triangle_mem G H.adj B.adj A.adj.symm
  obtain ⟨e,he,hf⟩ := h.occupied_cover (triangles_triple G) _ ht
  rw [book_sides,mem_insert,mem_insert,mem_singleton] at he
  have hn := mem_union_left (supplement G F) hf
  rcases he with rfl|rfl|rfl
  · exact H.out hn
  · exact A.out hn
  exact B.out hn

def SoleProbe (C : ColorPlan G F) (b a y : V) : Prop :=
  ∀ T, C.BasicSpoke s(b,a) T → T = tri b a y

inductive ProbeKind (C : ColorPlan G F) (b x a y : V) : Bool → Prop
  | first (spoke : C.OrdinarySpoke s(b,y)) (red : TicketOuter G F a y)
      (sole : C.SoleProbe b a y) : ProbeKind C b x a y true
  | second (spoke : C.OrdinarySpoke s(a,y)) (red : TicketOuter G F b y)
      (sole : C.SoleProbe b a y) : ProbeKind C b x a y false
  | shared (spoke : C.OrdinarySpoke s(x,y)) (single : {tri b a y} ∈ F)
      (none : ¬ C.HasBasicSpoke s(b,a)) : ProbeKind C b x a y false

structure TicketProbe (C : ColorPlan G F) (b x a y : V) (t : Bool) : Prop extends
    C.TicketUse b x a where
  kind : C.ProbeKind b x a y t

theorem TicketProbe.sole (A : C.TicketProbe b x a y t) : C.SoleProbe b a y := by
  cases A.kind with
  | first _ _ hu | second _ _ hu => exact hu
  | shared _ _ hn => exact fun _ h => (hn ⟨_,h⟩).elim

/-- In each line, exclusions on the unnamed pairs apply even when
the graph is not complete. -/
theorem TicketProbe.table (A : C.TicketProbe b x a y t) (h : IsOptimal (triangles G) F) :
    (t = true ∧ C.OrdinarySpoke s(b,y) ∧ ¬TicketOuter G F x y ∧
      ¬TicketSingle F x y ∧ ¬C.OrdinarySpoke s(x,y)) ∨
    (t = false ∧ TicketOuter G F b y ∧ C.OrdinarySpoke s(a,y) ∧
      ¬TicketOuter G F x y ∧ ¬C.OrdinarySpoke s(x,y)) ∨
    (t = false ∧ TicketSingle F b y ∧ C.OrdinarySpoke s(x,y)) := by
  cases A.kind with
  | first hp hr _ =>
    exact .inl ⟨rfl,hp,A.red.no_triangle h hr.rev,A.red.no_single_pair h C hr.rev,
      A.red.no_spoke_pair h hr.rev⟩
  | second hp hr _ =>
    exact .inr (.inl ⟨rfl,hr,hp,A.base.no_outer_pair h hr,A.base.no_outer_spoke h hr⟩)
  | shared hp hs _ => exact .inr (.inr ⟨rfl,⟨_,hs,tip_edge _ _ _⟩,hp⟩)

theorem TicketProbe.distinct (A : C.TicketProbe b x a y t) (h : IsFeasible (triangles G) F) :
    y ≠ b ∧ y ≠ x ∧ y ≠ a := by
  cases A.kind with
  | first hp hr _ =>
    have hy : y ≠ x := by
      intro he
      subst y
      have ho := hp
      obtain ⟨_,_,_,hn⟩ := ho
      obtain ⟨_,g,hg,hf,_⟩ := A.base
      exact hn (mem_biUnion.mpr ⟨g,(mem_filter.mp (C.ordinary hg)).1,hf⟩)
    exact ⟨(hp.adj h).ne.symm,hy,hr.adj.ne.symm⟩
  | second hp hr _ =>
    exact ⟨hr.adj.ne.symm,fun he => A.red.rev.no_spoke (he ▸ hp),(hp.adj h).ne.symm⟩
  | shared hp hs _ =>
    have hn := tri_distinct ((h.valid _ hs).subset (mem_singleton_self _))
    exact ⟨hn.2.2,(hp.adj h).ne.symm,hn.2.1.symm⟩

/-- An extra bit can coincide only with a use with the opposite
orientation, and only in the second line of the table. -/
theorem TicketProbe.not_same (A : C.TicketProbe b x a y t) (h : IsOptimal (triangles G) F)
    (H : C.TicketUse b x y) : False := by
  rcases A.table h with ⟨_,_,hn,_⟩|⟨_,_,_,hn,_⟩|⟨_,_,hp⟩
  · exact hn H.red
  · exact hn H.red
  exact H.red.no_spoke hp

theorem TicketProbe.coincidence (A : C.TicketProbe b x a y t) (h : IsOptimal (triangles G) F)
    (H : C.TicketUse x b y) :
    t = false ∧ C.OrdinarySpoke s(a,y) ∧ C.BasicSpoke s(x,y) (tri x y a) := by
  rcases A.table h with ⟨_,_,_,hn,_⟩|⟨ht,_,hp,_⟩|⟨_,hs,_⟩
  · exact (hn H.single).elim
  · have ht' := triangle_mem G (H.single.adj h.feasible) (hp.adj h.feasible).symm A.red.adj.symm
    exact ⟨ht,hp,ht',_,_,hp.rev,A.red.out,by rw [book_sides,pair_comm]⟩
  exact (hs.no_outer H.red).elim

theorem TicketProbe.reciprocal {t' : Bool} (A : C.TicketProbe b x a y t)
    (h : IsOptimal (triangles G) F) (B : C.TicketProbe x b y u t') :
    u = a ∧ t = false ∧ t' = false := by
  obtain ⟨ht,_,H⟩ := A.coincidence h B.toTicketUse
  have hu := tri_tip_inj H.1 (B.sole _ H)
  subst u
  exact ⟨rfl,ht,(B.coincidence h A.toTicketUse).1⟩

end Tuza.ColorPlan
