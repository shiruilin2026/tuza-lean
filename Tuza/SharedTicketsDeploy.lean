import Tuza.SharedTicketsBatch
import Tuza.ScarcePayment

/-! # Deploying the priority rules together with other ticket users

This version of the §20 ledger exposes all light nominations before
forming the register. It includes the actual heads orders at regular
sites and the enlarged set of prepaid K groups. -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J] {S T : Finset (Sym2 V)}
    {a b x y z w : V} {t : Bool} {c : V → Bool}
    (h : IsOptimal (triangles G) F)

namespace ScarceTable
variable (Y : C.ScarceTable) {D E : Finset (Finset (Sym2 V))} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (pre : Finset (Finset (Sym2 V)))
    (I : C.RegularIndex) (P : I.Plans)
    (Q : C.scarceSites → Finset (Sym2 V)) (K : C.BlockKit)
    (sites : ∀ i : E, C.TicketSite i.val)


structure Shared where
  price : C.scarceSites → ℚ
  rule : ∀ i : C.scarceSites, K.WeakRule i.val (Y.first i) (Y.obligation L M pre I P Q i) (price i)
  paid : (∑ i, (price i : ℝ)) + I.totalOrders P (Y.orders I Q h.feasible) +
        (∑ T ∈ D, L.budget (Y.enlarged L M pre Q) T) ≤
      86 * C.scarceSites.card + (∑ T ∈ D, L.budget pre T) + Y.revenue Q

variable (hi : C.DistinctInputs)

include hi in
theorem external (hd : ∀ T ∈ D, ∀ z, T ≠ I.single z)
    (hQ : ∀ i, Q i ⊆ C.basicKeys (Y.first i)) :
    Nonempty (Y.Shared h L M pre I P Q K) := by
  choose q H hq using fun i => L.offer h hi M pre I P hd (Y.face i) (Y.row i) K (hQ i)
  refine ⟨q,fun i => Classical.choice (H i).rule,?_⟩
  have hc := sum_le_sum (s := univ) fun i _ => Y.charges h hi L M pre I P Q i
  rw [sum_add_distrib,sum_add_distrib] at hc
  have ho := I.combineOrders_price P (Y.notices I Q · h.feasible)
  have hf : (∑ i, (q i : ℝ)) ≤
      86 * C.scarceSites.card + ∑ i, Y.funding h L M pre I P Q i := by
    have hr := sum_le_sum (s := univ) fun i _ => (show (q i : ℝ) ≤
      86 + Y.funding h L M pre I P Q i by unfold funding; linarith only [hq i])
    simpa only [sum_add_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,
      mul_comm _ (86 : ℝ)] using hr
  unfold orders revenue
  linarith only [hc,ho,hf,Y.cost_K L M pre Q]

namespace Shared
variable {h Y L M pre I P Q K} (B : Y.Shared h L M pre I P Q K)

def batch : WeakBatch K :=
  ⟨C.scarceSites,fun _ hs => (mem_filter.mp hs).2.1.1,Y.first,
    Y.obligation L M pre I P Q,B.price,B.rule⟩

theorem sheet (hd : Disjoint E C.scarceSites) :
    ∃ A : C.TicketSheet (TicketSite.Slots sites ⊕ B.batch.lights), A.Separate ∧
      (∀ j, A.row (.inl j) = TicketSite.row sites j) ∧
      ∀ i : B.batch.lights, (A.row (.inr i)).contact = i.val ∧
        (A.row (.inr i)).role = .light :=
  B.batch.with_sites h.feasible sites hd

variable (A : C.TicketSheet (J ⊕ B.batch.lights)) (U : A.Reserve)
    (X : Order V → C.MarkBuy)
    (hl : ∀ i : B.batch.lights, (A.row (.inr i)).contact = i.val ∧ (A.row (.inr i)).role = .light)
    (hd : A.Separate) (hx : ∀ π, A.ready U (X π))

include hl hd hx in
theorem budget :
    (((𝔼 π, markBill (C := C) (B.batch.shared h A U X π)) +
      (A.register h.feasible U).individuals + (A.register h.feasible U).allowance : ℚ) : ℝ) +
      I.totalOrders P (Y.orders I Q h.feasible) +
      (∑ T ∈ D, L.budget (Y.enlarged L M pre Q) T) ≤
    86 * C.scarceSites.card + 14 * C.release.card + (∑ T ∈ D, L.budget pre T) +
      Y.revenue Q + ((𝔼 π, markBill (C := C) (X π)) : ℚ) +
        ((∑ j, (A.row (.inl j)).role.rate : ℚ) : ℝ) := by
  have hh := (Rat.cast_le (K := ℝ)).mpr (B.batch.shared_budget h A U X hl hd hx)
  simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_sum] at hh ⊢
  change _ ≤ ((_ : ℝ) + (∑ i, (B.price i : ℝ)) + _ + _) at hh
  linarith only [hh,B.paid]

include hi hl in
theorem head (π : Order V) (σ : C.B → Fin 3) (c : V → Bool)
    (i : C.scarceSites) {W : Finset (Sym2 V)} {e k : Sym2 V}
    (H : C.Incidence i.val W e k) (hu : ¬K.secured true σ c W)
    (ha : Disjoint W (B.batch.shared h A U X π true σ c)) :
    e = Y.first i ∧ k ∉ Q i ∧
      ∃ T p, T ∉ C.scarceSites ∧ C.PriorityJoin i.val T e p k ∧ W = {e,p,k} ∧
        ¬ C.Dispensable T W ∧
        (∀ z, T = I.single z → ∀ w, e ∈ (Y.orders I Q h.feasible w z p).active true) ∧
        ∀ ρ, ¬ L.referral M (Y.enlarged L M pre Q) ρ true T W p := by
  obtain ⟨rfl,hk,T',p,hT',Z,rfl,he,ho⟩ :=
    Y.head_boundary h hi L M pre I P Q (π := π)
      (fun j _ _ _ H hn hm => B.batch.shared_head h A U X hl π σ c j H hn hm) i H hu ha
  refine ⟨rfl,hk,T',p,hT',Z,rfl,he,?_,fun ρ => Y.no_referral h hi L M pre I P Q i ρ Z ho⟩
  rintro z rfl w
  exact Y.order_regular h hi L M pre I P Q i Z ho w

include hi in
theorem tail (π : Order V) (σ : C.B → Fin 3) (c : V → Bool)
    (i : C.scarceSites) {W : Finset (Sym2 V)} {e k : Sym2 V}
    (H : C.Incidence i.val W e k) (hu : ¬K.secured false σ c W)
    (ha : Disjoint W (B.batch.shared h A U X π false σ c)) :
    C.Dispensable i.val W ∧ ∃ T p, T ∉ C.scarceSites ∧
      C.Incidence T W p k ∧ ¬ C.Dispensable T W :=
  tail_boundary h hi
    (fun j _ _ _ H hn hm => B.batch.shared_tail h A U X π σ c j H hn hm) i H hu ha

end Shared
end ScarceTable


end
end Tuza.ColorPlan

