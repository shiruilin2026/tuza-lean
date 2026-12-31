import Tuza.TicketDeployment

/-! # From ticket events to coverage of graph contacts

The individual fallback is a common edge of the base and request
triangles. On a cancellation the base was already paid, and the
request is inactive.
-/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {a y b x : V}
    {D : Tickets.Tests V} {c : V → Bool} {t : Bool} {S A : Finset V}

structure LocalRequest (G : SimpleGraph V) (F : GroupFamily (Sym2 V)) (e f r : Sym2 V) : Prop where
  demand : ∃ S, {S} ∈ F ∧ e ∈ S
  partner : ∃ T, {T} ∈ F ∧ f ∈ T
  red : r ∉ extended G F
  triad : {e,f,r} ∈ triangles G

theorem Individual.witness (P : C.Individual b x a y t) (h : IsFeasible (triangles G) F) :
    ∃ e f r, LocalRequest G F e f r ∧ (e = s(b,a) ∨ r = s(x,a)) ∧
      ∀ c : V → Bool, c b ≠ c x → c a = c x →
        (¬ Simultaneous c e f ↔ (c y == c b) = t) := by
  cases P.kind with
  | first hs hr =>
    refine ⟨_,_,_,⟨P.single,hs,hr.out,?_⟩,.inl rfl,?_⟩
    · rw [← book_sides]
      exact triangle_mem G (P.single.adj h) hr.adj (hs.adj h).symm
    intro c hn he
    simp [Simultaneous,he,hn]
    exact eq_comm
  | second hs hr _ =>
    refine ⟨_,_,_,⟨P.single,hs,hr.out,?_⟩,.inl rfl,?_⟩
    · rw [pair_comm,← book_sides]
      exact triangle_mem G (P.single.adj h) (hs.adj h) hr.adj.symm
    intro c hn he
    simp only [Simultaneous,Cut.same_mk,he]
    cases hb : c b <;> cases hx : c x <;> cases c y <;> simp [hb,hx] at hn ⊢
  | shared _ ha hx =>
    refine ⟨_,_,_,⟨ha,hx,P.red.out,?_⟩,.inr rfl,?_⟩
    · rw [eq_swap (a := x) (b := y)]
      exact triangle_mem G (ha.adj h) (hx.adj h).symm P.red.adj
    intro c hn he
    simp only [Simultaneous,Cut.same_mk,he]
    cases hb : c b <;> cases hx : c x <;> cases c y <;> simp [hb,hx] at hn ⊢

theorem IndividualOn.request_witness (P : C.IndividualOn D a y t) (h : IsFeasible (triangles G) F) :
    ∃ e f r, LocalRequest G F e f r ∧ (e = demandAt D a ∨ r = redAt D a) ∧
      ∀ c, D.cross c → D.active a c →
        (¬ Simultaneous c e f ↔ spin D.b y t c) := by
  have H := P.request
  unfold demandAt redAt
  cases hs : D.side a <;> rw [hs] at H
  · obtain ⟨e,f,r,A,hn,hh⟩ := H.witness h
    refine ⟨_,_,_,A,hn,fun c hc ha => ?_⟩
    unfold Tickets.Tests.cross spin at hc
    unfold Tickets.Tests.active spin at ha
    rw [hs] at ha
    exact hh c (by simpa [ne_comm] using hc) (by
      cases hl : c D.b <;> cases hr : c D.x <;> cases hu : c a <;> simp [hl,hr,hu] at hc ha ⊢)
  obtain ⟨e,f,r,A,hn,hh⟩ := H.witness h
  refine ⟨_,_,_,A,hn,fun c hc ha => ?_⟩
  unfold Tickets.Tests.cross spin at hc
  unfold Tickets.Tests.active spin at ha
  rw [hs] at ha
  rw [hh c (by simpa using hc) (by simpa using ha)]
  unfold spin
  cases hl : c D.b <;> cases hr : c D.x <;> cases c y <;> cases t <;> simp [hl,hr] at hc ⊢

namespace TicketPortfolio
variable (P : C.TicketPortfolio D) (h : IsFeasible (triangles G) F)
    {coin : Bool}
include h

theorem conditional_hit (ha : a ∈ P.singles coin) :
    ∃ e f r, C.NamedSpoke e f r ∧ (e = demandAt D a ∨ r = redAt D a) ∧
      ∀ c, Simultaneous c (demandAt D a) s(D.b,D.x) → ¬ Simultaneous c e f →
        s(D.b,D.x) ∈ P.edges coin c := by
  have hu : a ∈ P.L ∪ P.M := by
    cases coin
    · exact mem_union_left _ ha
    exact ha
  obtain ⟨e,f,r,H,hn,hm⟩ := (P.group.probe a hu).activation h
  refine ⟨_,_,_,H,hn,fun c he hf => ?_⟩
  obtain ⟨hc,hu⟩ := (hm c).mpr ⟨he,hf⟩
  exact P.mem_edges.mpr ((P.serves coin c hc).probe a ha hu)

theorem growth_hit (ha : a ∈ P.Z) (hc : Simultaneous c (demandAt D a) s(D.b,D.x))
    (hn : s(D.b,D.x) ∉ P.edges coin c) :
    (∃ f, Simultaneous c s(a,P.Y a) f ∧ {s(a,P.Y a),f,redAt D a} ∈ triangles G) ∧
    ∃ g, tri a (P.Y a) (P.W a) ∈ C.baseTriangles s(a,P.Y a) ∧ g ∈ tri a (P.Y a) (P.W a) ∧
      (∃ d, C.Calls g d) ∧ ¬ Simultaneous c s(a,P.Y a) g := by
  obtain ⟨hc,hu⟩ := (activation D a c).mpr hc
  exact ((P.mixed a ha).exception h
    (((P.serves coin c hc).mixed a ha hu).resolve_left (fun h => hn (P.mem_edges.mpr h)))).2

theorem cancelled (hp : P.pairedMode) (ha : a ∈ P.I) :
    ∃ e f r, LocalRequest G F e f r ∧ (e = demandAt D a ∨ r = redAt D a) ∧
      ∀ b c, D.cancel (P.singles b) (P.unconditional ∅ b) a (P.Y a) (P.T a) c →
        Simultaneous c (demandAt D a) s(D.b,D.x) ∧ ¬Simultaneous c e f ∧
          s(D.b,D.x) ∈ P.edges b c := by
  obtain ⟨hl,hz,hi,hk⟩ := hp
  obtain ⟨e,f,r,H,hn,hh⟩ := (P.individual a ha (hk.2 ha)).request_witness h
  refine ⟨_,_,_,H,hn,?_⟩
  rintro b c ⟨hc,hu,hs⟩
  refine ⟨(activation D a c).mp ⟨hc.1,hu⟩,(hh c hc.1 hu).mpr hs,P.mem_edges.mpr ?_⟩
  rw [event,ite_eq_right hl,dite_eq_right hz,ite_eq_right hi,ite_eq_left hk]
  exact hc

end TicketPortfolio
end
end Tuza.ColorPlan
