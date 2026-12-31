import Tuza.Draft22Conclusion
import Tuza.Draft18Switch
import Tuza.CountedComparison

/-! # §§18–22. Using the common released-base calculation in the final sum

The local rules supply the purchases before the base substitutions.
The remaining balance contains no 14-unit tickets. Those are introduced
exactly once by the simultaneous purchase theorem.
-/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (K : C.BlockKit) (P : X.Plans)

namespace Draft22
variable {J I : Type*} [Fintype J] [Fintype I] {A : C.TicketSheet J}
    (S : A.Assembly I)

/-- Actual sums of the §18 contributions, excluding the ticket.
A D′ request without a registered end pays 14.5. At an unpaired end
the available 12 (or 10.75 in the restricted case) is returned. -/
def input18 : ℝ :=
  ((∑ j, (A.row j).role.rate : ℚ) : ℝ) + 29/2 * S.outside -
    ((∑ j ∈ A.unpairedRows, A.tariff18 j : ℚ) : ℝ)

/-- No permission in this predicate may be obtained by presuming that
another user did not activate. The alternatives are retained purchases,
a nominated use, a paired request, or the regular order. -/
def Duties (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (Q : X.Orders) (Y : C.MarkBuy) : Prop :=
  ∀ b σ c, ∀ i ∈ X.further, ∀ T e k, C.Incidence (X.entry i) T e k →
    ¬ C.Dispensable (X.entry i) T → ¬ K.secured b σ c T →
    A.safe (A.guard18 h hi) Y b σ c T ∨
      (∃ j, T = (A.row j).contact ∧ (A.row j).required b c) ∨
      (∃ a, T = (S.claim a).request) ∨ (X.ToRegular i T ∧ X.fulfills i T Q b)

include h hi in
theorem protect18 {Q : X.Orders} {Y Z : C.MarkBuy} {x z : C.MarkTally} {d : ℕ} {n : ℝ}
    (hd : Duties X K S h hi Q Y)
    (hs : S.Settled18 h (A.guard18 h hi) Y x d n Z z) : X.Protects22 K Q Z := by
  intro b σ c i hu T e k H hnd hn hmiss
  rcases hd b σ c i hu T e k H hnd hn with ha|⟨j,rfl,hj⟩|⟨a,rfl⟩|hr
  · exact (hs.retained b σ c T ha hmiss).elim
  · exact (hs.contact b σ c j hj hmiss).elim
  · exact (hs.request K b σ c a hn hmiss).elim
  exact hr

include h in
/-- Injecting the paired requests into their first singles gives a
linear number of integer terms for the base purchases. -/
theorem terms18 (labels : I ↪ Fin (singleCount F)) :
    (C.release.card : ℝ) + S.terms ≤ 3 * packingNumber G := by
  have he := Fintype.card_le_of_injective labels labels.injective
  rw [Fintype.card_fin] at he
  have hb := NormalBlocks.group_capacity C
  have hm : F.card ≤ packingNumber G := h.feasible.card_le_nu (triangles_triple G)
  have ht := S.accounting.2
  exact_mod_cast (show C.release.card + S.terms ≤ 3 * packingNumber G by omega)

include h hi in
theorem after18 {Q : X.Orders} {Y : C.MarkBuy} {x : C.MarkTally} {d : ℕ} {L : ℝ}
    (labels : I ↪ Fin (singleCount F)) (hd : A.Separate)
    (hr : ∀ j, (A.row j).role = .both → (A.row j).local18 Y)
    (hy : C.MarkBound Y x d (L * packingNumber G))
    (hp : Duties X K S h hi Q Y) :
    ∃ (Z : C.MarkBuy) (z : C.MarkTally), X.Protects22 K Q Z ∧
      C.MarkBound Z z (max d 21) ((L+3) * packingNumber G) ∧
      C.tallyWeight z ≤ C.tallyWeight x + input18 S + 14 * C.release.card := by
  obtain ⟨Z,z,hZ⟩ := S.simultaneous18 h hi hd hr hy
  refine ⟨Z,z,protect18 X h hi K S hp hZ,hZ.localCount.relax le_rfl ?_,?_⟩
  · rw [add_mul]
    linarith only [terms18 h S labels]
  unfold input18
  linarith only [hZ.cost]

include h hi in
theorem from_purchases {Q : X.Orders} {Z : C.MarkBuy} {z : C.MarkTally} {d : ℕ} {L : ℝ}
    (ha : X.Protects22 K Q Z)
    (hl : C.MarkBound Z z d (L * packingNumber G))
    (hb : C.tallyWeight z + X.totalOrders P Q ≤
      (∑ i ∈ X.further, X.share22 i) + 14 * C.release.card) :
    ∃ B : X.Balanced K P,
      Cut.IntegerBill (max 17 d) ((5+L) * packingNumber G)
        (fun x => B.rule.count true (Cut.color x)) := by
  obtain ⟨Y,u,hu,hR,hm,hloc,hcost⟩ :=
    X.outside22 h hi K P (X.protects22_complementary K ha) hl
  have hh : X.totalCharge P u + X.totalOrders P Q ≤ X.allowance := by
    linarith only [X.allocated22 h hi,hcost,hb]
  obtain ⟨w,π,σ,B,hB⟩ := X.settle_items h hi K P Q hu hR hm hh
  refine ⟨B,?_⟩
  rw [hB]
  have ht := X.itemized_local h hi K _ hu hR hloc w π σ
  rw [← max_assoc,show max 17 7 = 17 by decide,← add_mul,
    show (2:ℝ)+(3+L) = 5+L by ring] at ht
  exact ht

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

include h hi in
theorem from_bases {d : ℕ} {L : ℝ} (labels : I ↪ Fin (singleCount F))
    (Q : Ω → X.Orders) (Y : Ω → C.MarkBuy) (x : Ω → C.MarkTally)
    (hd : A.Separate) (hr : ∀ ω j, (A.row j).role = .both → (A.row j).local18 (Y ω))
    (hy : ∀ ω, C.MarkBound (Y ω) (x ω) d (L * packingNumber G))
    (hp : ∀ ω, Duties X K S h hi (Q ω) (Y ω))
    (hc : (𝔼 ω, (C.tallyWeight (x ω) + X.totalOrders P (Q ω))) + input18 S ≤
      ∑ i ∈ X.further, X.share22 i) :
    ∃ B : X.Balanced K P,
      Cut.IntegerBill (max 21 d) ((8+L) * packingNumber G)
        (fun x => B.rule.count true (Cut.color x)) := by
  obtain ⟨ω,_,hw⟩ := exists_le_of_expect_le univ_nonempty (le_sub_iff_add_le.mpr hc)
  obtain ⟨Z,z,ha,hl,hb⟩ := after18 X h hi K S labels hd (hr ω) (hy ω) (hp ω)
  have ht := from_purchases X h hi K P ha hl (by linarith only [hb,hw])
  rw [max_comm d 21,← max_assoc,show max 17 21 = 21 by decide,
    show (5:ℝ)+(L+3) = 8+L by ring] at ht
  exact ht

end Draft22

end
end Tuza.ColorPlan.RegularIndex
