import Tuza.BareRegular
import Tuza.BareGiant
import Tuza.UnsharedFineTotal

/-! # Accepting all orders at the uniform regular price of 116 -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (P : X.Plans) (K : C.BlockKit) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable (M : Contract C)
variable {v : CoinSet F} {w : JointDraw V} {s : Draw (ContactIndex V)} {z : ℝ}

theorem bare_of_fine (H : X.FineSweep K P D L M i z) :
    X.BareSweep K P D L M i z := by
  obtain ⟨R,Q,A,hp,hA,hR⟩ := H
  refine ⟨R,Q,A,le_trans (add_le_add ?_ le_rfl) hp,hA,hR⟩
  refine expect_le_expect fun v _ => expect_le_expect fun w _ => ?_
  unfold ClaimCost
  rw [X.no_orders P]
  exact add_le_add (X.orders_nonneg P _) le_rfl

def BareJoint (p : ℝ) :=
  ∃ (v : CoinSet F) (M : Contract C)
    (R : ∀ i, C.TicketSite (X.entry i)) (Q : Fin (singleCount F) → JointDraw V → X.Orders)
    (A : Fin (singleCount F) → JointDraw V → Draw (ContactIndex V) → C.MarkBuy),
    X.Flat (X.outsiders D) R ∧
    (∑ i ∈ X.outsiders D, 𝔼 w, X.ClaimCost P (fun _ => X.noRequests) (A i) w) +
      (∑ i ∈ X.outsiders D, ((R i).fineFee : ℝ)) ≤ p ∧
    ∀ i ∈ X.outsiders D, ∀ w, X.SweepStep K D L M v i w (R i) (Q i w) (A i w)

theorem contracts_bare (q : Fin (singleCount F) → ℝ)
    (H : ∀ i ∈ X.outsiders D, X.BareSweep K P D L M i (q i)) :
    X.BareJoint P K D L (∑ i ∈ X.outsiders D, q i) := by
  let : ∀ i, Nonempty (C.TicketSite (X.entry i)) :=
    fun i => ⟨TicketSite.nil C (X.entry_single i)⟩
  let : Nonempty X.Orders := ⟨X.noRequests⟩
  unfold BareSweep at H
  choose! R Q A hp ha hf using H
  have hh := sum_le_sum (s := X.outsiders D) hp
  rw [sum_add_distrib,←expect_sum_comm] at hh
  obtain ⟨v,_,hv⟩ := exists_le_of_expect_le univ_nonempty (le_refl
    (𝔼 v, ∑ i ∈ X.outsiders D, 𝔼 w, X.ClaimCost P (fun _ => X.noRequests) (A i v) w))
  exact ⟨v,M,R,fun i => Q i v,fun i => A i v,hf,
    (add_le_add hv le_rfl).trans hh,fun i hi w => ha i hi v w⟩

include h hi
theorem close_bare {p : ℝ} {q : Fin (singleCount F) → ℝ}
    (H : ∀ R : ∀ i, C.TicketSite (X.entry i), X.Flat (X.outsiders D) R →
      X.CarePages P K D L (X.claimList (X.outsiders D) R)
        (p + ∑ i ∈ X.outsiders D, ((R i).fineFee : ℝ)))
    (B : X.BareJoint P K D L (∑ i ∈ X.outsiders D, q i)) :
    ∃ Q A, X.Resolves K Q A ∧ (∀ σ c, ∀ r ∈ X.moveReds, Cut.same c r = true → r ∈ A true σ c) ∧
      (markBill (C := C) A : ℝ) ≤
        X.fixedCost + (∑ i ∈ X.outsiders D, q i) + p := by
  obtain ⟨u,M,R,Q,A,hf,hp,ha⟩ := B
  obtain ⟨v,hv,ht⟩ := H R hf
  let Fw (w : JointDraw V) := ∑ i ∈ X.outsiders D, X.ClaimCost P (fun _ => X.noRequests) (A i) w
  have hm : (𝔼 w, (Fw w + v w)) ≤ (∑ i ∈ X.outsiders D, q i) + p := by
    unfold Fw
    rw [expect_add_distrib,expect_sum_comm]
    linarith only [hp,hv]
  obtain ⟨w,_,hw⟩ := exists_le_of_expect_le univ_nonempty hm
  obtain ⟨s,_,hs⟩ := exists_le_of_expect_le univ_nonempty
    (X.outside_mean P D (fun _ => X.noRequests) (fun i => A i w)).le
  change _ ≤ Fw w at hs
  obtain ⟨W,Y,hY,hR,hc⟩ := X.assemble_bare h hi P K D (L w) R
    (fun i => Q i w) (X.swept u s A w) (X.sweepDraw u s) (ht w)
    (X.sweep_pass K D L M u R Q A ha w s)
  simp only [outsidePrice,swept,↓reduceIte] at hc
  unfold outsidePrice at hs
  exact ⟨W,Y,hY,hR,by linarith only [hc,hs,hw]⟩

end
end Tuza.ColorPlan.RegularIndex

namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


open Tuza.Requests
variable (P : X.Plans)

variable (D : Finset (Edges V))
variable (q : Fin (singleCount F) → ℝ)

include h hi

theorem bare_solution (K : C.BlockKit) {L : JointDraw V → GroupLaw V} {p : ℝ}
    (hd : D ⊆ X.further.image X.entry) (H : ∀ R : ∀ i, C.TicketSite (X.entry i), X.Flat (X.outsiders D) R →
      X.CarePages P K D L (X.claimList (X.outsiders D) R)
        (p + ∑ i ∈ X.outsiders D, ((R i).fineFee : ℝ)))
    (Hq : X.BareJoint P K D L (∑ i ∈ X.outsiders D, q i)) :
    ∃ (A : C.Corrections K) (R : Repairs G F), A.Buys X.moveReds ∧
      A.weight - 36 * C.specialSingles.card + (-30) * (X.sites.card : ℝ) + X.extraCredit ≤
       86 * (singleCount F : ℝ) + (X.balanceGap D q + p - 86 * D.card + 30 * X.moveSites.card) +
         44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  obtain ⟨Q,A,ha,hr,hp⟩ := X.close_bare h hi P K D L H (q := q)
    Hq
  have ht := X.pool_rest h hi K ha
  have hY : X.outside P (X.asExtra A) ≤
      116 * X.simple.card + 86 * X.remaining.card + 30 * X.moveSites.card + X.balanceGap D q +
        p - 86 * D.card := by
    rw [X.outside_mark]
    linarith only [hp,X.team_count h hi D q hd]
  obtain ⟨w,π,σ,hw⟩ := X.fix_auxiliary K P Q h hi ht
  obtain ⟨R,hR⟩ := X.latent_repair h hi P
  refine ⟨X.combined K Q h hi ht w π σ,R,
    fun c _ he hc => mem_union_right _ (hr σ c _ he hc),?_⟩
  have hl := X.regular_cap K P Q h hi
  have h₁ := congrArg (Nat.cast : ℕ → ℝ) X.simple_count
  have h₂ := congrArg (Nat.cast : ℕ → ℝ) X.remaining_count
  have h₃ := congrArg (Nat.cast : ℕ → ℝ) X.closed_count
  rw [Nat.cast_add] at h₁ h₂ h₃
  unfold extraCredit
  have hs : 0 ≤ ∑ s, (1 - P.p s) := sum_nonneg (fun s _ => sub_nonneg.mpr (P.p_bounds s).2)
  linarith only [h₁,h₂,h₃,hl,hR,hw,hY,hs]

end
end Tuza.ColorPlan.RegularIndex

namespace Tuza
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F B O J : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {e f r : Sym2 V} {T E P : Edges V} {c : V → Bool}


open Components
namespace NormalBlocks
variable (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
   (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
   (K : C.BlockKit) {σ : C.B → Fin 3}
include N hb

variable (X : C.RegularIndex) (hi : C.DistinctInputs)
    (hr : C.release.card = (supplement G O).card)
include hm hi hr

theorem bare_estimate (D : Finset (Edges V)) (q : Fin (singleCount (B ∪ O)) → ℝ) {L : ColorPlan.RegularIndex.JointDraw V → ColorPlan.RegularIndex.GroupLaw V} {p : ℝ}
    (hd : D ⊆ X.further.image X.entry) (H : ∀ K P, ∀ R : ∀ i, C.TicketSite (X.entry i), X.Flat (X.outsiders D) R →
      X.CarePages P K D L (X.claimList (X.outsiders D) R)
        (p + ∑ i ∈ X.outsiders D, ((R i).fineFee : ℝ)))
    (Hq : ∀ K P, X.BareJoint P K D L (∑ i ∈ X.outsiders D, q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      14 * C.release.card + (-30) * (X.sites.card : ℝ) + X.extraCredit + 6 * X.moveSites.card ≤
    392 * (packingNumber G : ℝ) + X.balanceGap D q + p - 86 * D.card := by
  obtain ⟨K⟩ := C.blockKit N.optimal.feasible
  obtain ⟨P⟩ := X.plan_exists
  obtain ⟨A,R,hA,hw⟩ := X.bare_solution N.optimal hi P D q K hd (H K P) (Hq K P)
  have hc := N.moved_inequality hb hm K X.moves hi A hA R
  rw [X.changed_count N.optimal] at hc
  have hs := (Nat.cast_le (α := ℝ)).mpr N.supplement_bound
  rw [← hr,Nat.cast_add] at hs
  linarith only [hc,hw,hs]



variable [Nonempty V]

theorem sweep_bare_network (q : Fin (singleCount (B ∪ O)) → ℝ)
    (Hq : ∀ K P (L : C.KLabels X.shortMembers) (M : ShortGrouping X.shortMembers L.red L.spoke),
      X.BareJoint P K X.paidSitesAll (X.reserveSelected L M) (∑ i ∈ X.outsiders X.paidSitesAll, q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (-30) * (X.sites.card : ℝ) + X.extraCredit + 6 * X.moveSites.card +
      3/2 * X.fanMembers.card +
      37/2 * (X.givers \ X.outsiders X.paidSitesAll).card ≤
    392 * (packingNumber G : ℝ) + X.balanceGap X.paidSitesAll q := by
  obtain ⟨L⟩ := X.choose_K
  let L' : C.KLabels X.shortMembers :=
    ⟨L.red,L.spoke,L.short,L.long,fun S hs => L.valid S (mem_sdiff.mp hs).1⟩
  obtain ⟨M⟩ := L'.group_exists
  have ht := N.bare_estimate hb hm X hi hr X.paidSitesAll q (p := X.mainPrice - 37/2 * (X.givers \ X.outsiders X.paidSitesAll).card) X.all_sub
    (fun K P R => X.fine_net_cheap N.optimal hi P K R L' M) (fun K P => Hq K P L' M)
  unfold ColorPlan.RegularIndex.mainPrice at ht
  rw [X.all_card,X.main_card] at ht
  simp only [Nat.cast_add] at ht
  linarith only [ht]

end NormalBlocks
end
end Tuza

