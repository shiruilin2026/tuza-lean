import Tuza.SharedTicketsRegister

/-! # Pointwise graph protection in the mixed register -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J] {S T : Finset (Sym2 V)}
    {a b x y z w : V} {t : Bool} {c : V → Bool}
    (h : IsOptimal (triangles G) F)

namespace Nomination
variable (N : C.Nomination)

/-- The class G exception is available precisely on the specified bits
of the two long contacts. -/
def lateException (c : V → Bool) : Prop :=
  c N.y ≠ c N.x ∧ spin N.b N.w N.flag c

def required (coin : Bool) (c : V → Bool) := N.active c ∧
  match N.role with
  | .light => coin = true
  | .heads => coin = true ∧ spin N.b N.y N.flag c
  | .both => spin N.b N.y N.flag c
  | .late => ¬ N.lateException c
  | .prime => True

theorem test (hv : IsFeasible (triangles G) F) (hp : N.role.conditional) :
    ∃ e f r, C.NamedSpoke e f r ∧ (e = N.demand ∨ r = s(N.x,N.a)) ∧
      ∀ c, N.active c → (¬Simultaneous c e f ↔ spin N.b N.y N.flag c) := by
  obtain ⟨e,f,r,he,hr,ht⟩ := (N.probe hp).named hv
  exact ⟨_,_,_,he,hr,fun c ha => ht c (N.bits ha).1 (N.bits ha).2⟩

theorem exception (hv : IsFeasible (triangles G) F) (hl : N.role = .late)
    (ha : N.active c) (he : N.lateException c) :
    Simultaneous c s(N.a,N.y) s(N.y,N.x) ∧
      ∃ g, tri N.a N.y N.w ∈ C.baseTriangles s(N.a,N.y) ∧ g ∈ tri N.a N.y N.w ∧
        (∃ d, C.Calls g d) ∧ ¬Simultaneous c s(N.a,N.y) g :=
  (N.late hl).discount hv c (N.bits ha).1 (N.bits ha).2 he.1 he.2

end Nomination

namespace TicketSheet
variable (A : C.TicketSheet J) (j : J) (i : C.release) (hv : IsFeasible (triangles G) F)

variable (U : A.Reserve)

def alone (hv : IsFeasible (triangles G) F) (U : A.Reserve) (j : J) :=
  (A.row j).role = .prime ∧ (A.portfolio hv U (A.row j).book).pairedMode

include hv

theorem individual (ha : A.alone hv U j) : (A.row j).paired = true := by
  have hh := A.member j
  rw [ha.1] at hh
  obtain ⟨k,hk,hp,he⟩ := (A.paired _).mp (ha.2.2.2.2.2 hh)
  obtain rfl := A.at_pair k hv hk he
  exact hp

omit [Fintype J] in
theorem spin_eq (ha : (A.row j).active c) (v : V) :
    spin (A.data (A.row j).book).b v (A.sign j) c ↔ spin (A.row j).b v (A.row j).flag c := by
  have hn := ((A.row j).bits ha).1
  unfold spin sign
  change ((c v == c (A.b _)) = _) ↔ _
  rcases A.orientation j hv with ⟨hs,hb,hx⟩|⟨hs,hb,hx⟩
  · simp [hs,hb]
  rw [hs,← hx]
  cases h₁ : c (A.row j).b <;> cases h₂ : c (A.row j).x <;> cases c v <;>
    cases (A.row j).flag <;> simp [h₁,h₂] at hn ⊢

omit [Fintype J] in
theorem late_bits (ha : (A.row j).active c)
    (he : (A.data (A.row j).book).discount (A.row j).a
      (A.row j).y (A.row j).w (A.sign j) c) : (A.row j).lateException c := by
  refine ⟨?_,(A.spin_eq j hv ha _).mp he.2.2.2⟩
  have hn := ((A.row j).bits ha).1
  have hy := he.2.2.1
  rw [(A.seen j hv).1] at hy
  change ¬(c (A.row j).y == c (A.b _)) = _ at hy
  rcases A.orientation j hv with ⟨hs,hb,hx⟩|⟨hs,hb,hx⟩
  · rw [hs,← hb] at hy
    cases h₁ : c (A.row j).b <;> cases h₂ : c (A.row j).x <;> cases h₃ : c (A.row j).y <;>
      simp [h₁,h₂,h₃] at hn hy ⊢
  simpa [hs,← hx] using hy

theorem light (hl : (A.row j).role = .light) :
    (A.register hv U).HasLight (A.row j).contact := by
  have ha := A.member j
  rw [hl] at ha
  exact ⟨_,_,ha,A.contact j hv⟩

theorem serves {coin : Bool} (hr : (A.row j).required coin c) (hn : ¬A.alone hv U j) :
    (A.row j).base ∈ (A.register hv U).edges coin c := by
  let i := (A.row j).book
  let D := A.data i
  let P := A.portfolio hv U i
  have hm : Simultaneous c (demandAt D (A.row j).a) s(D.b,D.x) := by
    rw [show demandAt D _ = _ from A.demand j hv,
      show s(D.b,D.x) = _ from (A.label j hv).symm]
    exact hr.1
  obtain ⟨hc,ha⟩ := (activation D _ c).mpr hm
  rw [← A.edge j hv U]
  refine mem_biUnion.mpr ⟨_,mem_univ i,P.mem_edges.mpr ?_⟩
  have H := P.serves coin c hc
  have ht (hs : spin (A.row j).b (A.row j).y (A.row j).flag c) :
      D.need (A.row j).a c := by
    refine ⟨ha,?_⟩
    unfold D Tickets.Tests.extra
    rw [(A.seen j hv).2.1,(A.seen j hv).2.2]
    exact (A.spin_eq j hv hr.1 _).mpr hs
  have hmem := A.member j
  have hu := hr.2
  cases he : (A.row j).role <;> rw [he] at hmem hu
  · apply H.probe _ _ (ht hu)
    cases coin
    · exact hmem
    exact mem_union_left _ hmem
  · obtain ⟨rfl,hs⟩ := hu
    exact H.probe _ (mem_union_right _ hmem) (ht hs)
  · exact H.light hu _ hmem ha
  · exact H.extra (fun hh => hn ⟨he,hh⟩) _ hmem ha
  refine (H.mixed _ hmem ha).resolve_right fun hh => hu (A.late_bits j hv hr.1 ?_)
  simp only [P,i,portfolio,A.at_row j hv] at hh
  exact hh

theorem hits {coin : Bool} (hr : (A.row j).required coin c) (hn : ¬A.alone hv U j) :
    ¬Disjoint (A.row j).contact ((A.register hv U).edges coin c) :=
  not_disjoint_iff.mpr ⟨_,(A.row j).mem_base,A.serves j hv U hr hn⟩

end TicketSheet


end
end Tuza.ColorPlan

