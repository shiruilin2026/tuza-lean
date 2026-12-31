import Tuza.ScarceOrders

/-! # Combining §20 purchases with the regular orders and K ledger

The same enlarged set of prepaid singles is used in both the price
and the protection statements. Thus a common contact missed by this
family cannot be referred back to it by a member of K. -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t u v : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


namespace RegularIndex
variable (I : C.RegularIndex) (P : I.Plans) (H : Purchase V) (T : C.TailRule)

def scarceExtra : I.Extra := fun _ π σ coin c => if coin then H π c else T c σ

theorem scarce_outside : I.outside P (I.scarceExtra H T) =
    ((72 * (𝔼 π, 𝔼 c, ((H π c).card : ℚ)) +
      44 * (𝔼 c, 𝔼 σ, ((T c σ).card : ℚ)) : ℚ) : ℝ) := by
  unfold outside scarceExtra
  rw [← sum_mul,P.law_total,one_mul]
  simp only [Bool.false_eq_true,↓reduceIte,expect_add_distrib,← mul_expect,Fintype.expect_const]
  rw [expect_comm (f := fun σ c => ((T c σ).card : ℝ))]
  simp [Fintype.expect_eq_sum_div_card]

end RegularIndex

namespace ScarceTable
variable (Y : C.ScarceTable) {D : Finset (Finset (Sym2 V))} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (pre : Finset (Finset (Sym2 V)))
    (I : C.RegularIndex) (P : I.Plans)
    (hd : ∀ T ∈ D, ∀ z, T ≠ I.single z)
    (Q : C.scarceSites → Finset (Sym2 V)) (K : C.BlockKit)

def revenue := ∑ i, (ScarceRate.incoming (Q i).card (Y.rate i) : ℝ)

include h hi hd

theorem ledger (hQ : ∀ i, Q i ⊆ C.basicKeys (Y.first i)) :
    ∃ A : I.Extra,
      (∀ w π, A w π = A (fun _ => false) π) ∧
      (∀ w π σ, Cut.IntegerBill 19 (packingNumber G)
        (fun x => ((A w π σ true (Cut.color x)).card : ℝ))) ∧
      I.outside P A + I.totalOrders P (Y.orders I Q h.feasible) +
        (∑ T ∈ D, L.budget (Y.enlarged L M pre Q) T) ≤
          86 * C.scarceSites.card + 14 * C.release.card +
            (∑ T ∈ D, L.budget pre T) + Y.revenue Q ∧
      (∀ w π σ c, ∀ i : C.scarceSites, ∀ W e k, C.Incidence i.val W e k →
        ¬ K.secured true σ c W → Disjoint W (A w π σ true c) →
        e = Y.first i ∧ k ∉ Q i ∧
        ∃ T p, T ∉ C.scarceSites ∧ C.PriorityJoin i.val T e p k ∧ W = {e,p,k} ∧
          ¬ C.Dispensable T W ∧
          (∀ z, T = I.single z → e ∈ (Y.orders I Q h.feasible w z p).active true) ∧
          ∀ ρ, ¬ L.referral M (Y.enlarged L M pre Q) ρ true T W p) ∧
      (∀ w π σ c, ∀ i : C.scarceSites, ∀ W e k, C.Incidence i.val W e k →
        ¬ K.secured false σ c W → Disjoint W (A w π σ false c) →
        C.Dispensable i.val W ∧ ∃ T p, T ∉ C.scarceSites ∧
          C.Incidence T W p k ∧ ¬ C.Dispensable T W) := by
  obtain ⟨H,T,hb,hH,hT,hcost⟩ := Y.deploy h hi L M pre I P hd Q K hQ
  refine ⟨I.scarceExtra H T,fun _ _ => rfl,fun _ π _ => hb π,?_,?_,?_⟩
  · have hc := sum_le_sum (s := univ) fun i _ => Y.charges h hi L M pre I P Q i
    rw [sum_add_distrib,sum_add_distrib] at hc
    have ho := I.combineOrders_price P (Y.notices I Q · h.feasible)
    rw [I.scarce_outside]
    unfold orders revenue
    linarith only [hc,ho,hcost,Y.cost_K L M pre Q]
  · intro w π σ c i W e k J hn ha
    obtain ⟨rfl,hk,T',p,hT',Z,rfl,hu,ho⟩ :=
      Y.head_boundary h hi L M pre I P Q (π := π) (fun j => hH j π σ c) i J hn ha
    refine ⟨rfl,hk,T',p,hT',Z,rfl,hu,?_,fun ρ => Y.no_referral h hi L M pre I P Q i ρ Z ho⟩
    rintro z rfl
    exact Y.order_regular h hi L M pre I P Q i Z ho w
  intro w π σ c i W e k J hn ha
  exact tail_boundary h hi (fun j => hT j σ c) i J hn ha

end ScarceTable


end
end Tuza.ColorPlan

