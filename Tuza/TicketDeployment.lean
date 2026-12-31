import Tuza.TicketPolicy

/-! # Actual purchases for the selected ticket

This separates the cost of taking the base from the individual
request allowances and simultaneous substitutions. Coverage uses
the same events as the price calculations.
-/
namespace Tuza.ColorPlan.TicketPortfolio
open Finset Sym2 Tickets
open Credits (bit)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {D : Tickets.Tests V} (P : C.TicketPortfolio D)

def singles (b : Bool) := if b then P.L ∪ P.M else P.L

def unconditional (A : Finset V) (b : Bool) := if b then A ∪ P.B else A

def event (b : Bool) (c : V → Bool) :=
  if 9 ≤ P.count then D.cross c
  else if hz : P.Z.Nonempty then
    D.adjusted (P.singles b) (P.unconditional (P.Z ∪ P.I) b) hz.choose
      (P.Y hz.choose) (P.W hz.choose) (P.T hz.choose) c
  else if P.I = ∅ then D.pay (P.singles b) (P.unconditional ∅ b) c
  else if P.I.card ≤ 2 ∧ P.I ⊆ P.paired then D.pay (P.singles b) (P.unconditional ∅ b) c
  else D.pay (P.singles b) (P.unconditional P.I b) c

def edges (b : Bool) (c : V → Bool) : Finset (Sym2 V) :=
  if P.event b c then {s(D.b,D.x)} else ∅

def outlay : ℚ := 72 * (𝔼 c, ((P.edges true c).card : ℚ)) +
  44 * (𝔼 c, ((P.edges false c).card : ℚ))

def pairedMode := ¬ 9 ≤ P.count ∧ ¬ P.Z.Nonempty ∧ P.I ≠ ∅ ∧
  P.I.card ≤ 2 ∧ P.I ⊆ P.paired

def rebate := ¬ 9 ≤ P.count ∧ ¬ P.Z.Nonempty ∧ P.I = ∅ ∧ P.exceptional ∧ P.reciprocal

def localDebit : ℚ :=
  if P.pairedMode then ∑ a ∈ P.I, (261/8 - D.saved P.L P.M P.B a (P.Y a) (P.T a))
  else if P.rebate then -(72 * mass (D.bonus (P.L ∪ P.B) P.reserve P.T)) else 0

theorem mem_edges {b : Bool} {c : V → Bool} : s(D.b,D.x) ∈ P.edges b c ↔ P.event b c := by
  unfold edges
  split <;> simp_all

theorem outlay_eq : P.outlay = 72 * mass (P.event true) + 44 * mass (P.event false) := by
  have he (b : Bool) : (𝔼 c, ((P.edges b c).card : ℚ)) = mass (P.event b) := by
    refine expect_congr rfl fun c _ => ?_
    by_cases h : P.event b c <;> simp [edges,h]
  rw [outlay,he,he]

theorem account : P.outlay + P.localDebit = P.select.1 := by
  rw [P.outlay_eq]
  unfold localDebit select pairedMode rebate
  simp only [many,mixedPolicy,basic,pairPolicy,collective,Tickets.Tests.individualCost,
    Tickets.Tests.adjustedCost,Tickets.Tests.weight]
  by_cases hl : 9 ≤ P.count
  · simp [mass,event,hl]
    ring
  by_cases hz : P.Z.Nonempty
  · simp [mass,event,singles,unconditional,hl,hz]
  by_cases hi : P.I = ∅
  · by_cases he : P.exceptional ∧ P.reciprocal
    · simp [mass,event,singles,unconditional,hl,hz,hi,he,sub_eq_add_neg]
    simp [mass,event,singles,unconditional,hl,hz,hi,he]
  by_cases hp : P.I.card ≤ 2 ∧ P.I ⊆ P.paired
  · simp [mass,event,singles,unconditional,hl,hz,hi,hp]
  simp [mass,event,singles,unconditional,hl,hz,hi,hp]

structure Serves (b : Bool) (c : V → Bool) : Prop where
  probe : ∀ a ∈ P.singles b, D.need a c → P.event b c
  light : b = true → ∀ a ∈ P.B, D.active a c → P.event b c
  extra : ¬ P.pairedMode → ∀ a ∈ P.I, D.active a c → P.event b c
  mixed : ∀ a ∈ P.Z, D.active a c →
    P.event b c ∨ D.discount a (P.Y a) (P.W a) (P.T a) c

theorem serves (b : Bool) (c : V → Bool) (hc : D.cross c) : P.Serves b c := by
  have hpaid (A) (a) (ha : a ∈ A) : a ∈ P.unconditional A b := by
    cases b
    · exact ha
    exact mem_union_left _ ha
  by_cases hl : 9 ≤ P.count
  · have he : P.event b c := by rw [event,ite_eq_left hl]; exact hc
    exact ⟨fun _ _ _ => he,fun _ _ _ _ => he,fun _ _ _ _ => he,fun _ _ _ => .inl he⟩
  by_cases hz : P.Z.Nonempty
  · have hchosen := hz.choose_spec
    have he : P.event b c ↔ D.adjusted (P.singles b) (P.unconditional (P.Z ∪ P.I) b)
        hz.choose (P.Y hz.choose) (P.W hz.choose) (P.T hz.choose) c := by simp [event,hl,hz]
    refine ⟨fun a ha h => he.mpr ⟨hc,.inl ⟨a,ha,h⟩⟩,?_,?_,?_⟩
    · intro hb a ha h
      have h₁ : a ∈ P.unconditional (P.Z ∪ P.I) b := by rw [hb]; exact mem_union_right _ ha
      have h₂ : a ≠ hz.choose := fun ha' =>
        disjoint_left.mp P.separate (mem_union_right _ ha) (mem_union_left _ (ha'.symm ▸ hchosen))
      exact he.mpr ⟨hc,.inr ⟨a,h₁,h,.inl h₂⟩⟩
    · intro _ a ha h
      have h₂ : a ≠ hz.choose := fun ha' => disjoint_left.mp P.distinct hchosen (ha' ▸ ha)
      exact he.mpr ⟨hc,.inr ⟨a,hpaid _ _ (mem_union_right _ ha),h,.inl h₂⟩⟩
    intro a ha h
    by_cases hn : a = hz.choose
    · subst a
      by_cases hq : D.discount hz.choose (P.Y hz.choose) (P.W hz.choose) (P.T hz.choose) c
      · exact .inr hq
      exact .inl (he.mpr ⟨hc,.inr ⟨_,hpaid _ _ (mem_union_left _ hchosen),h,.inr hq⟩⟩)
    exact .inl (he.mpr ⟨hc,.inr ⟨_,hpaid _ _ (mem_union_left _ ha),h,.inl hn⟩⟩)
  have hn : P.Z = ∅ := not_nonempty_iff_eq_empty.mp hz
  let A := if P.pairedMode then ∅ else P.I
  have he : P.event b c ↔ D.pay (P.singles b) (P.unconditional A b) c := by
    by_cases hi : P.I = ∅
    · simp [A,event,hl,hz,hi]
    simp [event,hl,hz,A,pairedMode,hi]
    split <;> rfl
  refine ⟨fun a ha h => he.mpr ⟨hc,.inl ⟨a,ha,h⟩⟩,?_,?_,by simp [hn]⟩
  · intro hb a ha h
    exact he.mpr ⟨hc,.inr ⟨a,by rw [hb]; exact mem_union_right _ ha,h⟩⟩
  intro hp a ha h
  exact he.mpr ⟨hc,.inr ⟨a,hpaid A a (by simpa [A,hp] using ha),h⟩⟩

theorem budget (h : IsOptimal (triangles G) F) :
    P.outlay + P.localDebit ≤ 14 + P.select.2 := by rw [P.account]; exact P.ticket h

end
end Tuza.ColorPlan.TicketPortfolio
