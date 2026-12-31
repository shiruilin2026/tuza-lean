import Tuza.Draft21Joint

/-! §§14 and 21, aggregate price. The common draw includes the
permissions of both families. The total keeps any unused portions
of the §21 price available for transfers. -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {T : Edges V} {e f r : Sym2 V} (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
  {K : C.BlockKit} {X : C.RegularIndex} {B : Finset (Fin (singleCount F))}

namespace DraftFamily
variable (A : X.DraftFamily K B) {i j : B}

namespace Permissions
variable {A} {P : A.Permissions} {J : Type*} [Fintype J] {D : C.TicketSheet J}
    {U : Draft14.Supply F} {E : Finset (Fin (singleCount F))}
    (L : X.Plans)

structure Combined (P : A.Permissions) (D : C.TicketSheet J)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (E : Finset (Fin (singleCount F))) (U : Draft14.Supply F) (Q : X.Orders)
    (Y : Draft14.Coin V → C.MarkBuy) (u : Draft14.Coin V → C.MarkTally) : Prop where
  localCount : ∀ s, C.MarkBound (Y s) (u s) 21 (3 * (E ∪ B).card)
  cost : (𝔼 s, C.tallyWeight (u s)) + X.totalOrders L Q + (↑A.Fee : ℝ) +
        (∑ i, (P.credit i : ℝ)) ≤ 86 * (E ∪ B).card
  credit_ok : ∀ i, 0 ≤ P.credit i
  remaining : ∀ b σ c s, ∀ i ∈ E ∪ B, ∀ T e k, C.Incidence (X.entry i) T e k →
    (¬ C.Dispensable (X.entry i) T ∨ k ∉ extended G F) → ¬ K.secured b σ c T →
    ¬ D.safe (D.guard18 h hi) (Y s) b σ c T →
    (∃ j, T = (D.row j).contact ∧ (D.row j).required b c) ∨
    (X.ToRegular i T ∧ X.fulfills i T Q b) ∨ P.leaves E U i T b s

include h hi in
theorem combine (P : A.Permissions) (ho : B ⊆ X.outsideSites) (he : E ⊆ X.outsideSites)
    (hd : Disjoint E B) (ha : A.Registered D)
    (hf : ∀ i ∈ E, ∀ j, (D.row j).role = .both → (D.row j).demand ∉ X.entry i)
    (hc : ∀ i ∈ E, Draft14.classOf X i) (hu : Draft14.Sufficient X E U)
    (hl : (P.route h hi ho).long E) :
    ∃ Q Y u, (P.route h hi ho).Combined L D h hi E U Q Y u := by
  let P' := P.route h hi ho
  obtain ⟨Q',W,w,H',hp,hq⟩ := P.regular h hi L ho ha (D.guard18 h hi)
  obtain ⟨Q,Y,u,hy,hc',H⟩ := Draft14.protected14 X h hi L E (P'.supply U)
    (D.guard18 h hi) hf (P'.sufficient hl hu) he hc
  let R (a : Bool) := if a then Q else Q'
  let Z (s : Draft14.Coin V) : C.MarkBuy := fun b σ c => Y s b σ c ∪ W s b σ c
  let z (s : Draft14.Coin V) : C.MarkTally := fun b σ c => u s b σ c + w s b σ c
  refine ⟨X.combineOrders R,Z,z,?_,?_,P.route_credit h hi ho,?_⟩
  · intro s
    refine ((hy s).union (H'.localCount s)).relax (by decide) ?_
    rw [card_union_of_disjoint hd,Nat.cast_add]
    linarith only [Nat.cast_nonneg (α := ℝ) E.card]
  · have hprice := X.combineOrders_price L R
    rw [Fintype.sum_bool] at hprice
    change X.totalOrders L (X.combineOrders R) ≤ X.totalOrders L Q + X.totalOrders L Q' at hprice
    simp only [z,C.tally_add,expect_add_distrib,card_union_of_disjoint hd,Nat.cast_add]
    linarith only [hp,hc',hprice]
  intro b σ c s i hm T e k I hd' hn hs
  exact jointly h hi ho hd H H' hq
    (s := s) (Z := Z s) (fun _ _ _ => subset_union_left)
    (fun _ _ _ => subset_union_right) hm I hd' hn hs

include h hi in
theorem standard (A : X.DraftFamily K B) (ho : B ⊆ X.outsideSites) (he : E ⊆ X.outsideSites)
    (hd : Disjoint E B) (ha : A.Registered D)
    (hf : ∀ i ∈ E, ∀ j, (D.row j).role = .both → (D.row j).demand ∉ X.entry i)
    (hc : ∀ i ∈ E, Draft14.classOf X i) (hu : Draft14.Sufficient X E U) :
    ∃ Q Y u, ((A.ordinary h hi).route h hi ho).Combined L D h hi E U Q Y u :=
  combine h hi L (A.ordinary h hi) ho he hd ha hf hc hu (ordinary_long h hi A hd he ho)

variable {Q : X.Orders} {Y : Draft14.Coin V → C.MarkBuy} {u : Draft14.Coin V → C.MarkTally}
    {I : Type*} [Fintype I] (S : D.Assembly I)

include h hi in
theorem Combined.duties (H : P.Combined L D h hi E U Q Y u) (s : Draft14.Coin V)
    {Z : C.MarkBuy} {R : X.Orders}
    (hy : ∀ b σ c, Y s b σ c ⊆ Z b σ c)
    (hq : ∀ i T b, X.fulfills i T Q b → X.fulfills i T R b)
    (ho : ∀ b σ c, ∀ i ∈ X.further, ∀ T e k, C.Incidence (X.entry i) T e k →
       ¬ C.Dispensable (X.entry i) T → ¬ K.secured b σ c T →
       (i ∉ E ∪ B ∨ P.leaves E U i T b s) →
       D.safe (D.guard18 h hi) Z b σ c T ∨
       (∃ j, T = (D.row j).contact ∧ (D.row j).required b c) ∨
       (∃ a, T = (S.claim a).request) ∨ (X.ToRegular i T ∧ X.fulfills i T R b)) :
    Draft22.Duties X K S h hi R Z := by
  intro b σ c i hx T e k I hd hn
  by_cases hm : i ∈ E ∪ B
  case neg => exact ho b σ c i hx T e k I hd hn (.inl hm)
  by_cases hs : D.safe (D.guard18 h hi) Z b σ c T
  · exact .inl hs
  rcases H.remaining b σ c s i hm T e k I (.inl hd) hn
      (fun h => hs (safe_larger (hy b σ c) h)) with hj|⟨hr,hq'⟩|hp
  · exact .inr (.inl hj)
  · exact .inr (.inr (.inr ⟨hr,hq _ _ _ hq'⟩))
  exact ho b σ c i hx T e k I hd hn (.inr hp)

end Permissions
end DraftFamily
end
end Tuza.ColorPlan.RegularIndex
