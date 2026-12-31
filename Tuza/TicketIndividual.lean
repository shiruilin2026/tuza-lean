import Tuza.TicketReciprocal

/-! # Request geometry at an individual use from D'

The third vertex of the request cannot be a third vertex of another
use. If it is a conditional probe tip, that probe can require payment
only at the very bit which makes this request inactive.
-/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {a y b x u : V} {D : Tickets.Tests V} {t w : Bool}

inductive RequestKind (C : ColorPlan G F) (b x a y : V) : Bool → Prop
  | first (bySingle : TicketSingle F b y) (ayOuter : TicketOuter G F a y) :
      RequestKind C b x a y true
  | second (aySingle : TicketSingle F a y) (byOuter : TicketOuter G F b y)
      (sole : ∀ k, C.BasicKey s(a,y) k → k = s(b,y)) : RequestKind C b x a y false
  | shared (bySingle : TicketSingle F b y) (aySingle : TicketSingle F a y)
      (xySingle : TicketSingle F x y) : RequestKind C b x a y false

structure Individual (C : ColorPlan G F) (b x a y : V) (t : Bool) : Prop extends
    C.TicketUse b x a where
  kind : C.RequestKind b x a y t

namespace Individual
variable (P : C.Individual b x a y t) (h : IsOptimal (triangles G) F)
include P

theorem distinct (hf : IsFeasible (triangles G) F) :
    y ≠ b ∧ y ≠ x ∧ y ≠ a := by
  cases P.kind with
  | first hs hr =>
    have hn : y ≠ x := by
      rintro rfl
      obtain ⟨S,hs,he⟩ := hs
      obtain ⟨_,i,hi,hb,_⟩ := P.base
      have hbo : s(b,y) ∈ bases (F \ C.B) := mem_biUnion.mpr ⟨i,C.ordinary hi,hb⟩
      exact (mem_sdiff.mp (C.single_nonbase hf hs he)).2 hbo
    exact ⟨(hs.adj hf).ne.symm,hn,hr.adj.ne.symm⟩
  | second hs hr _ =>
    exact ⟨hr.adj.ne.symm,fun he => hs.no_outer (he.symm ▸ P.red.rev),(hs.adj hf).ne.symm⟩
  | shared hs ha hx =>
    exact ⟨(hs.adj hf).ne.symm,(hx.adj hf).ne.symm,(ha.adj hf).ne.symm⟩

include h

theorem table :
    ¬ TicketOuter G F x y ∧ ¬ C.OrdinarySpoke s(x,y) ∧ ¬ C.OrdinarySpoke s(b,y) ∧
      (TicketSingle F b y ∨ (TicketOuter G F b y ∧ ¬ TicketSingle F x y ∧ t = false)) := by
  cases P.kind with
  | first hs hr =>
    exact ⟨P.red.no_triangle h hr.rev,P.red.no_spoke_pair h hr.rev,hs.no_spoke,.inl hs⟩
  | second hs hr hu =>
    refine ⟨P.base.no_outer_pair h hr,P.base.no_outer_spoke h hr,hr.no_spoke,.inr ⟨hr,?_,rfl⟩⟩
    intro hx
    have ht := triangle_mem G (hs.adj h.feasible) (hx.adj h.feasible).symm P.red.adj
    obtain ⟨S,hS,he⟩ := hx
    have H : C.BasicKey s(a,y) s(x,a) := ⟨P.red.out,_,C.single_nonbase h.feasible hS he,
      by rw [eq_swap (a := x) (b := y)]; exact ht⟩
    have hq := hu _ H
    have hne := (P.base.adj h.feasible).ne
    have hy := P.distinct h.feasible
    rw [Sym2.eq_iff] at hq
    grind only
  | shared hs _ hx => exact ⟨hx.no_outer,hx.no_spoke,hs.no_spoke,.inl hs⟩

theorem outside (U : C.TicketUse b x y ∨ C.TicketUse x b y) : False := by
  obtain ⟨ho,_,_,hs⟩ := P.table h
  rcases U with U|U
  · exact ho U.red
  exact hs.elim (fun hh => hh.no_outer U.red) (fun hh => hh.2.1 U.single)

theorem consistent (Q : C.TicketProbe b x u y w) : w = t := by
  obtain ⟨_,hn,hp,hu⟩ := P.table h
  rcases Q.table h with ⟨_,h₁,_⟩|⟨ht,h₁,_⟩|⟨_,_,h₁⟩
  · exact (hp h₁).elim
  · exact ht.trans ((hu.resolve_left (fun hs => hs.no_outer h₁)).2.2.symm)
  exact (hn h₁).elim

theorem consistent_rev (Q : C.TicketProbe x b u y w) : !w = t := by
  obtain ⟨ho,hn,hp,_⟩ := P.table h
  rcases Q.table h with ⟨_,h₁,_⟩|⟨_,h₁,_⟩|⟨_,_,h₁⟩
  · exact (hn h₁).elim
  · exact (ho h₁).elim
  exact (hp h₁).elim

end Individual

structure IndividualOn (C : ColorPlan G F) (D : Tickets.Tests V) (a y : V) (t : Bool) : Prop
    extends C.FreeUse D a where
  request : if D.side a then C.Individual D.x D.b a y (!t) else C.Individual D.b D.x a y t

namespace IndividualOn
variable (P : C.IndividualOn D a y t)
include P

theorem distinct (hf : IsFeasible (triangles G) F) :
    y ≠ D.b ∧ y ≠ D.x ∧ y ≠ a := by
  have H := P.request
  split at H
  · obtain ⟨h₁,h₂,h₃⟩ := H.distinct hf
    exact ⟨h₂,h₁,h₃⟩
  exact H.distinct hf

theorem off_use (h : IsOptimal (triangles G) F) (U : C.UseOn D y) : False := by
  have H := P.request
  unfold UseOn at U
  split_ifs at H U <;> apply H.outside h <;> first | exact .inl U | exact .inr U

theorem agrees (h : IsOptimal (triangles G) F) (U : C.ProbeOn D u) (he : D.tip u = y) :
    D.want u = t := by
  have H := P.request
  unfold ProbeOn at U
  rw [he] at U
  split_ifs at H U
  · simpa using H.consistent h U
  · simpa using H.consistent_rev h U
  · simpa using H.consistent_rev h U
  exact H.consistent h U

end IndividualOn
end Tuza.ColorPlan
