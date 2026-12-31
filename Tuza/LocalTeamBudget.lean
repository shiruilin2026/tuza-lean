import Tuza.LocalTeamDraw

/-! # Combining the team and ordinary charges at a fixed page draw -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T : Edges V}
  {e f r : Sym2 V} (X : C.RegularIndex) {p q n m : ℝ} {d a : ℕ}
  {i j : Fin (singleCount F)} {U W : Finset (Fin (singleCount F))}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (P : X.Plans) (D : Finset (Edges V)) (K : C.BlockKit)
variable {E : Finset (Edges V)} {L M : GroupLaw V}

include h hi

theorem team_resolves_local {A : Bool → (V → Bool) → Edges V} {Y : C.MarkBuy}
    {Q R : X.Orders} (ha : X.DrawKept D L Q A) (hR : X.TeamRoute K D L Y R) :
    X.Resolves K (X.combineOrders (fun j : Bool => if j then Q else R))
      (fun b σ c => A b c ∪ Y b σ c) := by
  let W := fun j : Bool => if j then Q else R
  have ready (b σ c i) (hu : i ∈ X.outsideSites) (hout : X.entry i ∉ D) {T e k}
      (I : C.Incidence (X.entry i) T e k) (hd : ¬C.Dispensable (X.entry i) T)
      (hn : ¬K.secured b σ c T) (hdis : Disjoint T (A b c ∪ Y b σ c)) :
      X.ToRegular i T ∧ X.fulfills i T (X.combineOrders W) b := by
    rcases ha K b σ c i hu hout T e k I hd hn (hdis.mono_right subset_union_left) with
      hq|⟨hb, U, hU, hD, f, r, J⟩
    · exact ⟨hq.1, X.fulfill_lift (B := W) true hq.2⟩
    obtain ⟨rfl, S, e', t, M, rfl, hm, _⟩ := hR b σ c U hU T f r J hD hn
      (hdis.mono_right subset_union_right)
    obtain ⟨z, rfl⟩ := (X.mem _).mp M.left
    obtain ⟨j, rfl⟩ := (X.mem _).mp M.right
    have hji := X.other_unique h J (X.incident_meets (partner M h.feasible))
      (fun hh => (M.common h.feasible).ne (congrArg X.entry hh.symm))
      (X.incident_meets I) (fun hh => hout (hh ▸ hU))
    subst j
    exact False.elim ((hb.resolve_left (Ne.symm Bool.false_ne_true)) ⟨_, hU, _, _, _, M, rfl, hm⟩)
  intro b σ c i hu T e k I hd hn hdis
  by_cases hi' : X.entry i ∈ D
  case neg => exact ready b σ c i hu hi' I hd hn hdis
  obtain ⟨rfl, U, f, r, J, rfl, _, hout, hnd, hq⟩ := hR b σ c (X.entry i) hi' T e k I hd hn
    (hdis.mono_right subset_union_right)
  obtain ⟨j, rfl⟩ := (X.mem _).mp J.right
  by_cases hj : j ∈ X.sites
  · let z : X.sites := ⟨j, hj⟩
    have ht : X.Target i {e, f, r} z f e r :=
      ⟨J.flip.common h.feasible, insert_comm _ _ _⟩
    refine ⟨⟨z, _, _, _, ht⟩, ?_⟩
    intro z' a d t ht' w
    obtain ⟨he, hf, hg, hr'⟩ := X.targets_unique h hi ht ht'
    rw [← he, ← hf, ← hg]
    exact X.combineOrders_sub W false w z f true (hq z rfl w)
  have hj' : j ∈ X.outsideSites := mem_sdiff.mpr ⟨mem_univ _, hj⟩
  have hm := (ready true σ c j hj' hout (partner J h.feasible) hnd hn hdis).1
  have hne : i ≠ j := fun h' => (J.common h.feasible).ne (congrArg X.entry h')
  exact False.elim (X.no_partner_regular h (partner J h.feasible) hu hne (X.incident_meets I) hm)

theorem paid_draw_local {q : Fin (singleCount F) → ℝ}
    (H : X.LocalTeam K P D L p d n)
    (B : ∀ i ∈ X.outsiders D, X.LocalOnBill P D L i (q i) a m) :
    ∃ (Y : X.Extra) (u : X.Amount) (Q : X.Orders),
      X.Accounts Y u ∧ X.Remainder K Q Y ∧ X.ExtraBuys Y ∧
      X.LocalAmount u (max (max 7 a) d) (X.fixedTeamTerms + (X.outsiders D).card * m + n) ∧
      X.totalCharge P u + X.totalOrders P Q ≤ X.fixedCost + (∑ i ∈ X.outsiders D, q i) + p := by
  obtain ⟨Q, A, v, ha, hr, hl, hp⟩ := X.draw_bill_local h hi P D L B
  obtain ⟨Y, R, u, hu, hY, hR⟩ := H
  let Z : C.MarkBuy := fun b _ => A b
  let t : C.MarkTally := fun b _ c => if b then v c else (A false c).card
  have ht : C.MarkBound Z t (max 7 a) (X.fixedTeamTerms + (X.outsiders D).card * m) :=
    MarkBound.of_counts (fun _ => hl)
  have hb := ht.union hu
  refine ⟨_, _, _, hb.accounts X, X.pool_rest h hi K (X.team_resolves_local h hi D K ha hR),
    fun _ _ _ c _ he hc => mem_union_left _ (hr c _ he hc), hb.local_amount X, ?_⟩
  rw [C.tally_total, C.tally_add]
  have he : C.tallyWeight t =
      72 * (𝔼 c, v c) + 44 * (𝔼 c, ((A false c).card : ℝ)) := by
    simp only [tallyWeight, t, ↓reduceIte, Bool.false_eq_true, Fintype.expect_const]
  rw [he]
  linarith only [hp, hY, X.paired_price P Q R]

end
end Tuza.ColorPlan.RegularIndex
