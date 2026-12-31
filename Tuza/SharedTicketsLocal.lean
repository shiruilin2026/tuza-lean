import Tuza.SharedTicketsPrice

/-! # The net heads count for a mixed register

At a reciprocal switch two short payments are replaced by one spoke
and one base. Its net increment is zero. Otherwise the increment is
the base purchase itself. This gives one local term per released book. -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J] {S T : Finset (Sym2 V)}
    {a b x y z w : V} {t : Bool} {c : V → Bool}
    (h : IsOptimal (triangles G) F)

open Credits (bit)
namespace TicketPortfolio
variable {D : Tickets.Tests V} (P : C.TicketPortfolio D)

def increment (c : V → Bool) : ℕ := if P.switch c then 0 else (P.edges true c).card

include h in
theorem increment_eq (c : V → Bool) :
    (P.increment c : ℚ) + bit (P.switch c) = (P.edges true c).card := by
  by_cases hs : P.switch c
  · have hn : P.L.Nonempty := card_pos.mp (by rw [hs.1.2.2.2.1.1]; decide)
    have he := P.mem_edges.mp (P.switched h hs hn.choose_spec).1
    simp [increment,bit,hs,edges,he]
  simp [increment,bit,hs]

theorem increment_reads : Cut.Reads 19 P.increment := by
  by_cases hr : P.rebate
  case neg =>
    have he : P.increment = fun c => (P.edges true c).card := by
      ext c; simp [increment,switch,hr]
    rw [he]
    exact P.reads.map Finset.card
  have hz := not_nonempty_iff_eq_empty.mp hr.2.1
  have hi := hr.2.2.1
  obtain ⟨hl,hm,hb⟩ := hr.2.2.2.1
  have hx : P.users.card = 3 := by rw [P.users_card,count,hz,hi,hl,hm,hb]; simp
  have hs : P.specialBits = ∅ := by rw [specialBits,dite_eq_right hr.2.1]
  have hb' : P.readsBits.card ≤ 7 := by
    rw [readsBits,hs,union_empty]
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add card_le_two hx.le))
      ((card_image_le (s := P.L ∪ P.M) (f := D.tip)).trans ((card_union_le P.L P.M).trans
        (by rw [hl,hm]))))
  refine ⟨P.readsBits ∪ P.reserve,(card_union_le _ _).trans
    ((Nat.add_le_add hb' P.small).trans (by decide)),?_⟩
  intro c d he
  have h₀ := fun v hv => he v (mem_union_left P.reserve hv)
  have hn := h₀ D.b (by simp [readsBits])
  have hu := h₀ D.x (by simp [readsBits])
  have ha (a) (ha : a ∈ P.L ∪ P.B) : c a = d a := by
    refine h₀ _ (mem_union_left _ (mem_union_right _ (mem_union_left _ ?_)))
    exact (union_subset_union subset_union_left (Subset.refl P.B)) ha
  have hw (a) (ha : a ∈ P.reserve) : c a = d a := he _ (mem_union_right _ ha)
  have he' : P.switch c ↔ P.switch d := by
    refine and_congr Iff.rfl (and_congr (and_congr ?_ ?_) ?_)
    · simp [Tests.cross,spin,hn,hu]
    · exact forall_congr' fun a => forall_congr' fun h => by simp [spin,hn,ha a h]
    exact forall_congr' fun a => forall_congr' fun h => by simp [spin,hn,hw a h]
  simp only [increment,edges,P.event_bits c d h₀,he']

end TicketPortfolio

namespace Register
variable (R : C.Register)

def increase (c : V → Bool) : ℚ := ∑ i, ((R.portfolio i).increment c : ℚ)

def netCost : ℚ :=
  72 * (𝔼 c, R.increase c) + 44 * (𝔼 c, ((R.edges false c).card : ℚ))

theorem local_increase :
    Cut.IntegerBill 19 C.release.card (fun x => (R.increase (Cut.color x) : ℝ)) := by
  have hh := Cut.IntegerBill.list univ
    (fun i x => (((R.portfolio i).increment (Cut.color x)) : ℝ))
    (fun i _ => Cut.IntegerBill.natural (R.portfolio i).increment_reads)
  simpa only [increase,Rat.cast_sum,Rat.cast_natCast,card_univ,Fintype.card_coe,mul_one] using hh

include h

theorem increase_eq (c : V → Bool) :
    R.increase c + ∑ i, bit ((R.portfolio i).switch c) = ((R.edges true c).card : ℚ) := by
  rw [increase,← sum_add_distrib,R.edges_card h.feasible,Nat.cast_sum]
  exact sum_congr rfl fun i _ => (R.portfolio i).increment_eq h c

theorem net_budget : R.netCost + R.individuals + R.allowance ≤
    14 * C.release.card + R.gross := by
  have hb := R.budget h
  rw [outlay,R.debit_eq] at hb
  have he := congrArg (fun f : (V → Bool) → ℚ => 𝔼 c, f c) (funext (R.increase_eq h))
  simp only [expect_add_distrib,expect_sum_comm] at he
  unfold netCost
  unfold mass at hb
  linarith only [he,hb,R.receipt]

theorem substitute_le (hu : R.Unique) {A : Finset (Sym2 V)} (ha : R.remove c ⊆ A) :
    ((R.substitute A c).card : ℚ) ≤ (A.card : ℚ) + R.increase c := by
  linarith only [R.substitute_card h hu A ha,R.increase_eq h c]

theorem substitute_counts (hu : R.Unique) {A : Cut.Trader V (Sym2 V)} {B : ℝ}
    {d : ℕ} {u : (V → Bool) → ℝ} (hc : Cut.Counts d B A u) (ha : ∀ c, R.remove c ⊆ A c) :
    Cut.Counts (max d 19) (B + C.release.card) (fun c => R.substitute (A c) c)
      (fun c => u c + (R.increase c : ℝ)) := by
  refine ⟨fun c => le_trans ?_ (add_le_add (hc.upper c) le_rfl),hc.terms.add R.local_increase⟩
  simpa only [Rat.cast_natCast,Rat.cast_add] using
    (Rat.cast_le (K := ℝ)).mpr (R.substitute_le h hu (ha c))

end Register


end
end Tuza.ColorPlan

