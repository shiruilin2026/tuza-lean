import Tuza.Direct20Mixed

/-! ## Sections 20–22. Cost of the joint purchase

The late rows may use the light requests and the reduced priority
purchase inside the §18–19 substitutions. The 14-unit reserve for each
released base occurs once, in those substitutions. -/
namespace Tuza.ColorPlan.RegularIndex.Draft14.Direct20
open Finset Sym2 FullCut Tuza.Requests
open Credits (bit)
open Credits.Priority (key wins_pair)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {K : C.BlockKit} {P : X.Plans}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    {S T W Z : Edges V} {e f g p r k t : Sym2 V} {i j : Fin (singleCount F)}
    {σ : C.B → Fin 3} {c : V → Bool} {b : Bool} {w : JointDraw V} {s : Coin V}


namespace Book
variable {h} {D : Policy X} (R : Book D h K P) (A : Finset C.scarceSites)

def remaining (long : Fin (singleCount F) → Edges V → Prop) (d : ℕ) (p : ℝ) :=
  ∃ U : JointDraw V → Supply F, MeanSupply X (early X) U ∧
  ∃ (O : JointDraw V → Coin V → X.Orders) (W : JointDraw V → Coin V → C.MarkBuy)
    (u : JointDraw V → Coin V → C.MarkTally),
    (∀ w s, R.received A w (W w s)) ∧
    (∀ w s, D.serves P U long K w s (O w s) (W w s)) ∧
    (∀ w s, C.MarkBound (W w s) (u w s) d (p * packingNumber G)) ∧
    (𝔼 w, 𝔼 s, (C.tallyWeight (u w s) + X.totalOrders P (O w s))) + D.openPrice A ≤
      86 * (late X).card + 14 * C.release.card + R.fees + 86 * A.card +
        (𝔼 π, C.tallyWeight (R.tally A π))

theorem terms (R : Book D h K P) (Z : R.Team A) (w : JointDraw V) :
    C.MarkBound (Z.extra w) (Z.u w) 12 (2 * packingNumber G) := by
  have hu := card_le_univ (team X)
  rw [Fintype.card_fin] at hu
  have hh : (team X).card ≤ packingNumber G := hu.trans ((show singleCount F ≤ F.card from Nat.sub_le _ _).trans
    (h.feasible.card_le_nu (triangles_triple G)))
  rw [team_size,X.main_card] at hh
  apply (Z.bound w).relax le_rfl
  exact_mod_cast (show X.fanMembers.card + 2 * X.shortMembers.card ≤ 2 * packingNumber G by omega)

end Book

include h hi
set_option maxHeartbeats 1000000 in
theorem complete {d : ℕ} {p : ℝ}
    (H : ∀ long, validLong X long →
      ∃ (D : Policy X) (R : Book D h K P) (A : Finset C.scarceSites),
        D.permitted A ∧ R.remaining A long d p) :
    counted X K P (max 12 d) (2+p) := by
  intro long hl
  obtain ⟨D,R,A,ha,U,hu,O,W,u,hc,hv,hw,hp⟩ := H long hl
  obtain ⟨Z⟩ := R.install hi A ha
  refine ⟨D.give P U,D.give_mean h hi P U hu,fun w s => merge X (Z.orders w) (O w s),
    fun w s b σ c => Z.extra w b σ c ∪ W w s b σ c,fun w s b σ c => Z.u w b σ c + u w s b σ c,
    fun w s => R.protects hi (Z.route w) (hc w s) (hv w s),?_,?_⟩
  · intro w s
    rw [add_mul]
    exact (R.terms A Z w).union (hw w s)
  have hh (w : JointDraw V) (s : Coin V) :
      C.tallyWeight (fun b σ c => Z.u w b σ c + u w s b σ c) +
        X.totalOrders P (merge X (Z.orders w) (O w s)) ≤
      C.tallyWeight (Z.u w) + X.totalOrders P (Z.orders w) +
        (C.tallyWeight (u w s) + X.totalOrders P (O w s)) := by
    rw [C.tally_add]
    linarith only [merge_cost X P (Z.orders w) (O w s)]
  refine (expect_le_expect (s := univ) fun w _ => expect_le_expect (s := univ)
    fun s _ => hh w s).trans ?_
  have he := Z.price
  rw [expect_add_distrib,expect_add_distrib,mean_first (fun π => C.tallyWeight (R.tally A π))] at he
  simp_rw [expect_add_distrib,Fintype.expect_const] at hp ⊢
  linarith only [hp,he]

end
end Tuza.ColorPlan.RegularIndex.Draft14.Direct20
