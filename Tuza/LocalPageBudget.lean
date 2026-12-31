import Tuza.LocalTeamBudget

/-! # Fixing a common page and priority draw while retaining the local charges -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T : Edges V}
  {e f r : Sym2 V} (X : C.RegularIndex) {p q n m : ℝ} {d a : ℕ}
  {i j : Fin (singleCount F)} {U : Finset (Fin (singleCount F))}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (P : X.Plans) (K : C.BlockKit) (D : Finset (Edges V))
variable (W : JointDraw V → GroupLaw V)
variable {E : Finset (Edges V)} {L M : GroupLaw V}

def LocalPageTeam (p : ℝ) (d : ℕ) (n : ℝ) : Prop :=
  ∃ q : JointDraw V → ℝ, (𝔼 w, q w) ≤ p ∧ ∀ w, X.LocalTeam K P D (W w) (q w) d n

def LocalPageBill (i : Fin (singleCount F)) (p : ℝ) (d : ℕ) (n : ℝ) : Prop :=
  ∃ q : JointDraw V → ℝ, (𝔼 w, q w) ≤ p ∧ ∀ w, X.LocalOnBill P D (W w) i (q w) d n

theorem LocalPageTeam.plain {X : C.RegularIndex} {K : C.BlockKit} {P : X.Plans}
    {D : Finset (Edges V)} {W : JointDraw V → GroupLaw V}
    (H : X.LocalPageTeam P K D W p d n) :
    X.PageTeam P K D W p := by
  obtain ⟨q, hq, ha⟩ := H
  exact ⟨q, hq, fun w => (ha w).plain⟩

theorem LocalPageBill.plain {X : C.RegularIndex} {P : X.Plans} {i : Fin (singleCount F)}
    {D : Finset (Edges V)} {W : JointDraw V → GroupLaw V}
    (H : X.LocalPageBill P D W i p d n) :
    X.PageBill P D W i p := by
  obtain ⟨q, hq, ha⟩ := H
  exact ⟨q, hq, fun w => (ha w).plain⟩

theorem LocalPageBill.relax {X : C.RegularIndex} {P : X.Plans} {i : Fin (singleCount F)}
    {D : Finset (Edges V)} {W : JointDraw V → GroupLaw V}
    (H : X.LocalPageBill P D W i p d n) (hp : p ≤ q) (hd : d ≤ a) (hn : n ≤ m) :
    X.LocalPageBill P D W i q a m := by
  obtain ⟨v, hv, ha⟩ := H
  exact ⟨v, hv.trans hp, fun w => (ha w).relax le_rfl hd hn⟩

theorem page_constant_local (H : X.LocalContributes P D i p d n) :
    X.LocalPageBill P D W i p d n :=
  ⟨fun _ => p, by simp, fun w => X.on_draw_local P D (W w) H⟩

theorem page_team_constant (H : X.LocalTeam K P D L p d n) :
    X.LocalPageTeam P K D (fun _ => L) p d n :=
  ⟨fun _ => p, by simp, fun _ => H⟩

include h hi

theorem simultaneous_local_pages {q : Fin (singleCount F) → ℝ}
    (A : X.LocalPageTeam P K D W p d n)
    (B : ∀ i ∈ X.outsiders D, X.LocalPageBill P D W i (q i) a m) :
    ∃ (Y : X.Extra) (u : X.Amount) (Q : X.Orders),
      X.Accounts Y u ∧ X.Remainder K Q Y ∧ X.ExtraBuys Y ∧
      X.LocalAmount u (max (max 7 a) d) (X.fixedTeamTerms + (X.outsiders D).card * m + n) ∧
      X.totalCharge P u + X.totalOrders P Q ≤ X.fixedCost + (∑ i ∈ X.outsiders D, q i) + p := by
  obtain ⟨u, hu, ha⟩ := A
  unfold LocalPageBill at B
  choose! v hv hb using B
  have hh : (𝔼 w, ((∑ i ∈ X.outsiders D, v i w) + u w)) ≤
      (∑ i ∈ X.outsiders D, q i) + p := by
    rw [expect_add_distrib, expect_sum_comm]
    exact add_le_add (sum_le_sum hv) hu
  obtain ⟨w, _, hw⟩ := exists_le_of_expect_le univ_nonempty hh
  obtain ⟨Y, a, Q, hY, hR, hr, hl, hp⟩ := X.paid_draw_local h hi P D K
    (q := fun i => v i w) (ha w) (fun i hi => hb i hi w)
  exact ⟨Y, a, Q, hY, hR, hr, hl, by linarith only [hw, hp]⟩

end
end Tuza.ColorPlan.RegularIndex
