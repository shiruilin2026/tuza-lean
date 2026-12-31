import Tuza.ScarceLocal
import Tuza.TicketSettlement
import Tuza.LateRow
import Tuza.ThirdTicket

/-! # A single graph nomination for the shared ticket account

All coordinates are local. In particular the single is at b and the
exterior edge is at x, even if another nomination on bx uses the reverse
orientation. The register will choose the common labels. -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J] {S T : Finset (Sym2 V)}
    {a b x y z w : V} {t : Bool} {c : V → Bool}
    (h : IsOptimal (triangles G) F)

inductive TicketRole
  | both | heads | light | prime | late
  deriving DecidableEq

namespace TicketRole
def rate : TicketRole → ℚ
  | both => 15/2
  | heads => 5
  | light => 27/4
  | prime => 28
  | late => 14

def conditional (r : TicketRole) : Prop := r = both ∨ r = heads

end TicketRole

structure Nomination (C : ColorPlan G F) where
  role : TicketRole
  b : V
  x : V
  a : V
  y : V
  w : V
  flag : Bool
  paired : Bool
  use : C.TicketUse b x a
  probe : role.conditional → C.TicketProbe b x a y flag
  free : ¬role.conditional → ¬C.HasBasicSpoke s(b,a)
  late : role = .late → C.MixedRow b x a y w flag
  individual : role = .prime → paired = true → C.Individual b x a y flag

namespace Nomination
variable (N : C.Nomination)

def base := s(N.b,N.x)
def demand := s(N.b,N.a)
def contact := tri N.b N.x N.a
def book : C.release :=
  let H := N.use.base.choose_spec
  ⟨H.choose,H.choose_spec.1⟩

theorem fixed : N.base ∈ fixedEdges N.book.val :=
  N.use.base.choose_spec.choose_spec.2.1

theorem single : ∃ S, {S} ∈ F ∧ N.demand ∈ S := N.use.single

theorem triangle (hv : IsFeasible (triangles G) F) : N.contact ∈ triangles G :=
  N.use.triangle hv

theorem mem_base : N.base ∈ N.contact := by simp [base,contact,tri]
theorem mem_demand : N.demand ∈ N.contact := tip_edge _ _ _

def active (c : V → Bool) := Simultaneous c N.demand N.base

theorem bits (ha : N.active c) : c N.b ≠ c N.x ∧ c N.a = c N.x := by
  simp only [active,Simultaneous,demand,base,Cut.same_mk] at ha
  cases hb : c N.b <;> cases hx : c N.x <;> cases hu : c N.a <;>
    simp [hb,hx,hu] at ha ⊢

theorem activated {K : C.BlockKit} {σ : C.B → Fin 3} {coin : Bool}
    (hv : IsFeasible (triangles G) F) (hn : ¬K.secured coin σ c N.contact) :
    N.active c := by
  obtain ⟨S,hs,he⟩ := N.single
  exact ⟨Bool.eq_false_iff.mpr fun he' => hn ⟨_,N.mem_demand,
      .inl ⟨C.single_edge_blue hv hs he,he'⟩⟩,
    Bool.eq_false_iff.mpr fun he' => hn ⟨_,N.mem_base,.inl ⟨N.use.base.blue hv,he'⟩⟩⟩

def light (A : C.TicketUse b x a) (hf : ¬C.HasBasicSpoke s(b,a)) : C.Nomination :=
  ⟨.light,b,x,a,a,a,false,false,A,by simp [TicketRole.conditional],fun _ => hf,by simp,by simp⟩

def conditional (A : C.TicketProbe b x a y t) (both : Bool) : C.Nomination :=
  ⟨if both then .both else .heads,b,x,a,y,a,t,false,A.toTicketUse,fun _ => A,
    by cases both <;> simp [TicketRole.conditional],by cases both <;> simp,by cases both <;> simp⟩

def growth (A : C.MixedRow b x a y w t) (hf : ¬C.HasBasicSpoke s(b,a)) : C.Nomination :=
  ⟨.late,b,x,a,y,w,t,false,A.toTicketUse,by simp [TicketRole.conditional],fun _ => hf,
    fun _ => A,by simp⟩

def prime (A : C.TicketUse b x a) (hf : ¬C.HasBasicSpoke s(b,a)) : C.Nomination :=
  ⟨.prime,b,x,a,a,a,false,false,A,by simp [TicketRole.conditional],fun _ => hf,
    by simp,by simp⟩

def pair (A : C.Individual b x a y t) (hf : ¬C.HasBasicSpoke s(b,a)) : C.Nomination :=
  ⟨.prime,b,x,a,y,a,t,true,A.toTicketUse,by simp [TicketRole.conditional],fun _ => hf,
    by simp,fun _ _ => A⟩

end Nomination

theorem LightContact.nominate (H : C.LightContact T) (hv : IsFeasible (triangles G) F) :
    ∃ N : C.Nomination, N.contact = T ∧ N.role = .light := by
  choose b x hn hf using C.release_ends hv
  obtain ⟨i,a,⟨hu,hf⟩,rfl⟩ := H.name b x hn hf hv
  unfold UseOn at hu
  unfold demandAt at hf
  split_ifs at hu hf
  · exact ⟨Nomination.light hu hf,tri_swap _ _ _,rfl⟩
  exact ⟨Nomination.light hu hf,rfl,rfl⟩

theorem LongJoin.nominate (A : C.LongJoin b a y x) (hv : IsFeasible (triangles G) F)
    (ht : T ∈ C.baseTriangles s(a,y)) (hf : ¬C.HasBasicSpoke s(b,a)) :
    ∃ N : C.Nomination, N.contact = tri b x a ∧ N.role = .late ∧
      N.a = a ∧ N.y = y ∧ T = tri a y N.w := by
  obtain ⟨w,t,he,H⟩ := A.row hv ht
  exact ⟨Nomination.growth H hf,rfl,rfl,rfl,rfl,he⟩


end
end Tuza.ColorPlan

