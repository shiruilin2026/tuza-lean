import Tuza.MultipleReserveBridge

/-! # The reduced four cases at an exterior-free long demand -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable (M : Contract C)
variable {v : CoinSet F} {w : JointDraw V} {s : Draw (ContactIndex V)} {z : ℝ}

open Credits (bit halfPow)
variable (L' : C.KLabels X.shortMembers) (N : ShortGrouping X.shortMembers L'.red L'.spoke)
    {a b m d p l q : Sym2 V} {j' : PageGroup (Sym2 V)} (Q : X.Orders)

def ReserveMix (i : Fin (singleCount F)) (α β z : ℝ) :=
  ∃ a b c, (1-α-β)*(a-86) + β*(b-86) + α*(c-86) ≤ z ∧
    (i ∈ X.uSites → 371/4 ≤ a ∧ 371/4 ≤ b ∧ 371/4 ≤ c) ∧
    (i ∉ X.uSites → C.DuoExpensive (X.entry i) → 365/4 ≤ a ∧ 365/4 ≤ b ∧ 365/4 ≤ c) ∧
    (i ∉ X.uSites → ¬C.DuoExpensive (X.entry i) → X.ReservePrices i a b c)

theorem reserve_three {α β z : ℝ} (hz : 27/4 ≤ z)
    (H : i ∉ X.uSites → ¬C.DuoExpensive (X.entry i) →
      ∃ a b c, (1-α-β)*(a-86) + β*(b-86) + α*(c-86) ≤ z ∧ X.ReservePrices i a b c) :
    X.ReserveMix i α β z := by
  by_cases hn : i ∉ X.uSites ∧ ¬C.DuoExpensive (X.entry i)
  · obtain ⟨a,b,c,hp,hq⟩ := H hn.1 hn.2
    exact ⟨a,b,c,hp,fun h => False.elim (hn.1 h),fun _ h => False.elim (hn.2 h),fun _ _ => hq⟩
  exact ⟨371/4,371/4,371/4,by linarith only [hz],by norm_num,by norm_num,
    fun hu hd => False.elim (hn ⟨hu,hd⟩)⟩

variable {u v x : V}
include h hi
theorem reserve_zero_reduced (hout : i ∈ X.outsiders X.paidSitesAll)
    (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅) (hx : (C.exteriorBases s(v,x)).card = 0) :
    X.ReservePrices i (751/8) (751/8) 67 ∨ X.ReservePrices i (183/2) (183/2) 78 ∨
      i ∈ X.matchedSites ∧
        (X.ReservePrices i (399/4) (399/4) 67 ∨ X.ReservePrices i (385/4) (385/4) 78) := by
  by_cases hs : (C.exteriorBases s(u,x)).card ≤ 1 ∧ C.OnlySingles (tri u v x) s(u,x)
  · left
    intro K P Z N
    have hh := X.claim_mark K P _ _ (X.reserve_small h hi K P X.paidSitesAll
      (X.reserveSelected Z N) he A hg hx hs.1)
    exact ⟨X.direct_net K P _ _ _ hh (fun _ _ _ _ _ => id),X.assist_mark K P _ _ hh le_rfl,
      X.reserve_assisted h hi K P _ _ he A hg hs.2⟩
  right
  by_cases hn : i ∈ X.matchedSites
  · right
    refine ⟨hn,?_⟩
    rcases A.short_kind h with hsg|⟨p,r,B,hp⟩
    · left
      apply X.reserve_of_supply
      intro K P Z
      have hh := X.multiple_ordinary h hi K P Z he A hg
      exact ⟨hh,X.assist_mark K P _ _ hh le_rfl,X.reserve_assisted h hi K P _ _ he A hg hsg⟩
    right
    apply X.reserve_of_supply
    apply X.assist_three
    refine X.shared_three ?_ (fun K P _ => X.multiple_bases h K P _ _ he A hg)
    intro K P Z
    apply X.claim_mark
    by_cases hy : (C.exteriorBases s(u,x)).card ≤ 2
    · exact X.reserve_spoke h hi K P _ _ he A hg B hp hy
    have hb : 3 ≤ (C.baseTriangles s(u,x)).card := by have := (A.counts h hi).2; omega
    obtain ⟨R,Q,Y,hq,hY,hR⟩ := X.reserve_few h hi K P X.paidSitesAll (X.selectedRule Z)
      he A hg hx (by omega) (A.few hb).2
    exact ⟨R,Q,Y,hq.trans (by norm_num),hY,hR⟩
  left
  intro K P Z N
  have hh := X.claim_mark K P _ _ (X.reserve_lower h hi K P he A hg hx hs hn hout Z N)
  exact ⟨X.direct_net K P _ _ _ hh (fun _ _ _ _ _ => id),X.assist_mark K P _ _ hh le_rfl,
    X.assist_shared K P _ _ (X.shared_partial K P _ _
      (X.multiple_bases h K P _ _ he A hg) le_rfl)⟩

end
end Tuza.ColorPlan.RegularIndex
