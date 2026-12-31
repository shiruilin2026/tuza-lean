import Tuza.TicketBridge

/-! # Selecting the ticket rule before sampling the cut

A portfolio partitions the actual third vertices among the four
roles of §18, distinguishing conditional uses on different branches.
It also records which individual requests have a paired partner.
The optional single extra test in the reciprocal case is fixed here.
-/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open Credits (PricedBase)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {D : Tickets.Tests V}

structure TicketPortfolio (C : ColorPlan G F) (D : Tickets.Tests V) where
  L : Finset V
  M : Finset V
  B : Finset V
  I : Finset V
  Z : Finset V
  group : C.TicketGroup D L M B
  extra : ∀ a ∈ Z ∪ I, C.FreeUse D a
  separate : Disjoint (L ∪ M ∪ B) (Z ∪ I)
  distinct : Disjoint Z I
  paired : Finset V
  Y : V → V
  W : V → V
  T : V → Bool
  individual : ∀ a ∈ I, a ∈ paired → C.IndividualOn D a (Y a) (T a)
  mixed : ∀ a ∈ Z, C.MixedOn D a (Y a) (W a) (T a)
  reserve : Finset V
  offLeft : D.b ∉ reserve
  offRight : D.x ∉ reserve
  fresh : Disjoint (L ∪ B) reserve
  small : reserve.card ≤ 1

namespace TicketPortfolio
variable (P : C.TicketPortfolio D) (h : IsOptimal (triangles G) F)

/-- First component is the joint price inclusive of substitutions,
second component the contributions before the base's 14-unit budget. -/
abbrev Quote := ℚ × ℚ

def contribution := Credits.C P.L.card P.M.card P.B.card

def exceptional := P.L.card = 2 ∧ P.M.card = 0 ∧ P.B.card = 1

def reciprocal := ∃ a ∈ P.L, D.tip a ∈ P.L

def basic : Quote :=
  if P.exceptional ∧ P.reciprocal then
    (D.weight P.L P.M P.B ∅ - 72 * mass (D.bonus (P.L ∪ P.B) P.reserve P.T),P.contribution)
  else (D.weight P.L P.M P.B ∅,P.contribution)

def pairPolicy : Quote :=
  (D.individualCost P.L P.M P.B P.I P.Y P.T,P.contribution + 28 * P.I.card)

def collective : Quote :=
  (D.weight P.L P.M P.B P.I,P.contribution +
    (if P.I.card = 1 then 28 - Credits.singleAllowance P.L.card P.M.card P.B.card
      else if P.I.card = 2 then 27/2 + 16 else 27/2 * P.I.card))

def mixedPolicy (a : V) : Quote :=
  (D.adjustedCost P.L P.M P.B (P.Z ∪ P.I) a (P.Y a) (P.W a) (P.T a),
    14 * P.Z.card + 27/2 * P.I.card + P.contribution)

def count := P.Z.card + P.I.card + P.L.card + P.M.card + P.B.card

def many : Quote :=
  (116 * mass D.cross,14 * P.Z.card + 27/2 * P.I.card + P.contribution)

def select : Quote :=
  if 9 ≤ P.count then P.many
  else if hz : P.Z.Nonempty then P.mixedPolicy hz.choose
  else if P.I = ∅ then P.basic
  else if P.I.card ≤ 2 ∧ P.I ⊆ P.paired then P.pairPolicy
  else P.collective

def priced (q : Quote) : Prop := PricedBase q.1 q.2

theorem many_priced (hc : 9 ≤ P.count) : priced P.many := by
  refine ⟨_,_,.large _ _ _ _ _ hc,?_,le_rfl⟩
  simp [many,D.crossing_mass]
  norm_num

include h

theorem basic_priced : priced P.basic := by
  unfold basic
  by_cases he : P.exceptional
  · obtain ⟨hl,hm,hb⟩ := id he
    by_cases hr : P.reciprocal
    · rw [ite_eq_left ⟨he,hr⟩]
      exact P.group.bonus_price h hl hm hb P.T P.offLeft P.offRight P.small P.fresh
    rw [ite_eq_right (fun hh => hr hh.2)]
    exact P.group.independent h hl hm hb fun _ hu ht => hr ⟨_,hu,ht⟩
  rw [ite_eq_right (fun hh => he hh.1)]
  unfold exceptional at he
  exact P.group.normal_quote h (by tauto)

theorem mixed_priced {a : V} (ha : a ∈ P.Z) : priced (P.mixedPolicy a) :=
  P.group.mixed_quote h (P.mixed a ha) ha P.extra P.separate P.distinct

theorem pair_priced (hn : P.I ≠ ∅) (hp : P.I.card ≤ 2 ∧ P.I ⊆ P.paired) :
    priced P.pairPolicy :=
  P.group.individual_quote h P.Y P.T (fun a ha => P.individual a ha (hp.2 ha))
    (P.separate.mono_right subset_union_right) (card_pos.mpr (nonempty_iff_ne_empty.mpr hn)) hp.1

theorem collective_priced (hn : P.I ≠ ∅) : priced P.collective :=
  P.group.collective_quote h (fun a ha => P.extra a (mem_union_right _ ha))
    (P.separate.mono_right subset_union_right) (card_pos.mpr (nonempty_iff_ne_empty.mpr hn))

/-- A single choice of rule funds every use on this base, including
the large-group convention of §23. -/
theorem quote : PricedBase P.select.1 P.select.2 := by
  unfold select
  split
  · exact P.many_priced (by assumption)
  split
  · rename_i hz
    exact P.mixed_priced h hz.choose_spec
  split
  · exact P.basic_priced h
  split
  · exact P.pair_priced h (by assumption) (by assumption)
  exact P.collective_priced h (by assumption)

theorem ticket : P.select.1 ≤ 14 + P.select.2 := by
  exact_mod_cast (P.quote h).bound

end TicketPortfolio
end
end Tuza.ColorPlan
