import Tuza.TicketRows

/-! # From graph probes to the joint validity conditions

Each use is indexed by its third vertex. A true side bit means that
the exterior edge goes to b and a false bit means it goes to x.
-/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {a b x y u : V} {t t' : Bool} {D : Tickets.Tests V} {S A : Finset V}

namespace TicketProbe
variable (h : IsOptimal (triangles G) F)
include h

theorem agree (P : C.TicketProbe b x a y t) (Q : C.TicketProbe b x u y t') :
    t = t' := by
  have aux {a u} (H : C.TicketProbe b x a y true) (J : C.TicketProbe b x u y false) : False := by
    obtain ⟨_,hp,_⟩ := (H.table h).resolve_right (by simp)
    rcases (J.table h).resolve_left (by simp) with ⟨_,he,_⟩|⟨_,hs,_⟩
    · exact he.no_spoke hp
    exact hs.no_spoke hp
  cases t <;> cases t' <;> first | rfl | exact (aux P Q).elim | exact (aux Q P).elim

theorem reverse_agree (P : C.TicketProbe b x a y t) (Q : C.TicketProbe x b u y t') :
    t = !t' := by
  cases t <;> cases t' <;> try rfl
  · rcases (P.table h).resolve_left (by simp) with ⟨_,he,_,hn,_⟩|⟨_,hs,hp⟩ <;>
      rcases (Q.table h).resolve_left (by simp) with ⟨_,he',_,hn',_⟩|⟨_,hs',hp'⟩
    · exact (hn he').elim
    · exact (he.no_spoke hp').elim
    · exact (he'.no_spoke hp).elim
    exact (hs.no_spoke hp').elim
  obtain ⟨_,_,_,_,hn⟩ := (P.table h).resolve_right (by simp)
  obtain ⟨_,hp,_⟩ := (Q.table h).resolve_right (by simp)
  exact (hn hp).elim

end TicketProbe

def ProbeOn (C : ColorPlan G F) (D : Tickets.Tests V) (a : V) :=
  if D.side a then C.TicketProbe D.x D.b a (D.tip a) (!D.want a)
  else C.TicketProbe D.b D.x a (D.tip a) (D.want a)

def UseOn (C : ColorPlan G F) (D : Tickets.Tests V) (a : V) :=
  if D.side a then C.TicketUse D.x D.b a else C.TicketUse D.b D.x a

def demandAt (D : Tickets.Tests V) (a : V) := if D.side a then s(D.x,a) else s(D.b,a)
def redAt (D : Tickets.Tests V) (a : V) := if D.side a then s(D.b,a) else s(D.x,a)

structure FreeUse (C : ColorPlan G F) (D : Tickets.Tests V) (a : V) : Prop where
  use : C.UseOn D a
  none : ¬ C.HasBasicSpoke (demandAt D a)

theorem UseOn.away (U : C.UseOn D a) (h : IsFeasible (triangles G) F) :
    a ≠ D.b ∧ a ≠ D.x := by
  unfold UseOn at U
  split at U
  · exact (U.distinct h).symm
  exact U.distinct h

theorem ProbeOn.use (U : C.ProbeOn D a) : C.UseOn D a := by
  unfold UseOn
  unfold ProbeOn at U
  split_ifs at * <;> exact U.toTicketUse

theorem ProbeOn.distinct (U : C.ProbeOn D a) (h : IsFeasible (triangles G) F) :
    D.tip a ≠ D.b ∧ D.tip a ≠ D.x ∧ D.tip a ≠ a := by
  unfold ProbeOn at U
  split at U
  · obtain ⟨hb,hx,hn⟩ := U.distinct h
    exact ⟨hx,hb,hn⟩
  exact U.distinct h

theorem ProbeOn.same (U : C.ProbeOn D a) (H : C.ProbeOn D y) (h : IsOptimal (triangles G) F)
    (he : D.tip a = D.tip y) : D.want a = D.want y := by
  unfold ProbeOn at U H
  rw [he] at U
  split_ifs at U H
  · simpa using U.agree h H
  · simpa using U.reverse_agree h H
  · simpa using U.reverse_agree h H
  exact U.agree h H

theorem ProbeOn.pair (U : C.ProbeOn D a) (H : C.ProbeOn D (D.tip a))
    (h : IsOptimal (triangles G) F) :
    D.tip (D.tip a) = a ∧ D.want a = !D.side (D.tip a) := by
  unfold ProbeOn at U H
  split_ifs at U H
  · exact (U.not_same h H.toTicketUse).elim
  · obtain ⟨he,hw,_⟩ := U.reciprocal h H
    exact ⟨he,by simp_all only [Bool.not_eq_false',Bool.not_false]⟩
  · obtain ⟨he,hw,_⟩ := U.reciprocal h H
    exact ⟨he,by simp_all only [Bool.not_true]⟩
  exact (U.not_same h H.toTicketUse).elim

theorem ProbeOn.free (U : C.ProbeOn D a) (H : C.FreeUse D (D.tip a))
    (h : IsOptimal (triangles G) F) : False := by
  obtain ⟨H,hn⟩ := H
  unfold ProbeOn at U
  unfold UseOn at H
  unfold demandAt at hn
  split_ifs at U H hn
  · exact U.not_same h H
  · exact hn ⟨_,(U.coincidence h H).2.2⟩
  · exact hn ⟨_,(U.coincidence h H).2.2⟩
  exact U.not_same h H

theorem probes_valid (h : IsOptimal (triangles G) F)
    (H : ∀ a ∈ S, C.ProbeOn D a) : D.Valid S where
  left a ha := ((H a ha).use.away h.feasible).1
  right a ha := ((H a ha).use.away h.feasible).2
  fresh a ha := ((H a ha).distinct h.feasible).2.2
  offLeft a ha := ((H a ha).distinct h.feasible).1
  offRight a ha := ((H a ha).distinct h.feasible).2.1
  same a ha y hy := (H a ha).same (H y hy) h
  pair a ha hy := (H a ha).pair (H _ hy) h

theorem free_fresh (h : IsOptimal (triangles G) F) (H : ∀ a ∈ S, C.ProbeOn D a)
    (J : ∀ a ∈ A, C.FreeUse D a) (hd : Disjoint S A) : D.Fresh S A where
  left a ha := ((J a ha).use.away h.feasible).1
  right a ha := ((J a ha).use.away h.feasible).2
  separate := hd
  tips a ha hu := (H a ha).free (J _ hu) h

end Tuza.ColorPlan
