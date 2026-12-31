import Tuza.ScarceLedger
import Tuza.HeadGroup

/-! # Realizing the scarce sites and the enlarged K account simultaneously

First fix one order and one page draw by averaging. The resulting
purchases work for every cut and every matching of the blocks.
The regular orders are merged, including repeated requests. -/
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
variable (I : C.RegularIndex) (P : I.Plans)

theorem fix_order (A : I.Extra) (hw : ∀ w π, A w π = A (fun _ => false) π) :
    ∃ π, (markBill (C := C) (fun b σ => A (fun _ => false) π σ b) : ℝ) ≤ I.outside P A := by
  have hx : I.outside P A = 𝔼 π, (markBill (C := C)
      (fun b σ => A (fun _ => false) π σ b) : ℝ) := by
    unfold outside
    have he (w : I.sites → Bool) : A w = A (fun _ => false) := funext (hw w)
    simp_rw [he]
    rw [← sum_mul,P.law_total,one_mul]
    refine expect_congr rfl fun π _ => ?_
    rw [expect_add_distrib,← mul_expect,← mul_expect,expect_comm,expect_comm _ _ (fun σ c =>
      ((A (fun _ => false) π σ false c).card : ℝ))]
    simp [markBill,Fintype.expect_eq_sum_div_card]
  obtain ⟨π,_,hπ⟩ := exists_le_of_expect_le univ_nonempty hx.ge
  exact ⟨π,hπ⟩

end RegularIndex

namespace ScarceTable
variable (Y : C.ScarceTable) {D : Finset (Finset (Sym2 V))} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (pre : Finset (Finset (Sym2 V)))
    (I : C.RegularIndex) (P : I.Plans)
    (hd : ∀ T ∈ D, ∀ z, T ≠ I.single z)
    (Q : C.scarceSites → Finset (Sym2 V)) (K : C.BlockKit)

include h hi hd

theorem fixed (hQ : ∀ i, Q i ⊆ C.basicKeys (Y.first i)) :
    ∃ A : C.MarkBuy,
      (∀ σ, Cut.IntegerBill 19 (packingNumber G)
        (fun x => ((A true σ (Cut.color x)).card : ℝ))) ∧
      (markBill (C := C) A : ℝ) + I.totalOrders P (Y.orders I Q h.feasible) +
        (∑ T ∈ D, L.budget (Y.enlarged L M pre Q) T) ≤
          86 * C.scarceSites.card + 14 * C.release.card +
            (∑ T ∈ D, L.budget pre T) + Y.revenue Q ∧
      (∀ σ c, ∀ i : C.scarceSites, ∀ W e k, C.Incidence i.val W e k →
        ¬ K.secured true σ c W → Disjoint W (A true σ c) →
        e = Y.first i ∧ k ∉ Q i ∧
        ∃ T p, T ∉ C.scarceSites ∧ C.PriorityJoin i.val T e p k ∧ W = {e,p,k} ∧
          ¬ C.Dispensable T W ∧
          (∀ z, T = I.single z → ∀ w, e ∈ (Y.orders I Q h.feasible w z p).active true) ∧
          ∀ ρ, ¬ L.referral M (Y.enlarged L M pre Q) ρ true T W p) ∧
      (∀ σ c, ∀ i : C.scarceSites, ∀ W e k, C.Incidence i.val W e k →
        ¬ K.secured false σ c W → Disjoint W (A false σ c) →
        C.Dispensable i.val W ∧ ∃ T p, T ∉ C.scarceSites ∧
          C.Incidence T W p k ∧ ¬ C.Dispensable T W) := by
  obtain ⟨A,hw,hb,hp,hh,ht⟩ := Y.ledger h hi L M pre I P hd Q K hQ
  obtain ⟨π,hπ⟩ := I.fix_order P A hw
  let w₀ := fun _ : I.sites => false
  refine ⟨fun b σ => A w₀ π σ b,hb w₀ π,
    le_trans (add_le_add (add_le_add hπ le_rfl) le_rfl) hp,?_,ht w₀ π⟩
  intro σ c i W e k J hu ha
  obtain ⟨rfl,hk,T,p,hT,Z,rfl,hd',hz,hr⟩ := hh w₀ π σ c i W e k J hu ha
  refine ⟨rfl,hk,T,p,hT,Z,rfl,hd',?_,hr⟩
  intro z he w
  have heq : Y.orders I Q h.feasible w = Y.orders I Q h.feasible w₀ := rfl
  rw [heq]
  exact hz z he

theorem joint (hQ : ∀ i, Q i ⊆ C.basicKeys (Y.first i)) :
    ∃ (A B : C.MarkBuy) (R : I.Orders),
      (∀ σ, Cut.IntegerBill 19 (packingNumber G)
        (fun x => ((A true σ (Cut.color x)).card : ℝ))) ∧
      (markBill (C := C) A : ℝ) + markBill (C := C) B + I.totalOrders P R ≤
          86 * C.scarceSites.card + 14 * C.release.card +
            (∑ T ∈ D, L.budget pre T) + Y.revenue Q ∧
      (∀ σ c, ∀ i : C.scarceSites, ∀ W e k, C.Incidence i.val W e k →
        ¬ K.secured true σ c W → Disjoint W (A true σ c ∪ B true σ c) →
        e = Y.first i ∧ k ∉ Q i ∧
        ∃ T p, T ∉ C.scarceSites ∪ D ∧ C.PriorityJoin i.val T e p k ∧ W = {e,p,k} ∧
          ¬ C.Dispensable T W ∧
          ∀ z, T = I.single z → ∀ w, e ∈ (R w z p).active true) ∧
      (∀ σ c, ∀ i : C.scarceSites, ∀ W e k, C.Incidence i.val W e k →
        ¬ K.secured false σ c W → Disjoint W (A false σ c ∪ B false σ c) →
        C.Dispensable i.val W ∧ ∃ T p, T ∉ C.scarceSites ∪ D ∧
          C.Incidence T W p k ∧ ¬ C.Dispensable T W) ∧
      ∃ ρ, ∀ b σ c, ∀ T ∈ D, ∀ W p k, C.Incidence T W p k →
        ¬ K.secured b σ c W → Disjoint W (B b σ c) →
        L.referral M (Y.enlarged L M pre Q) ρ b T W p ∧
        ∀ z f t, C.PriorityJoin T (I.single z) p f t → W = {p,f,t} →
          ∀ w, p ∈ (R w z f).active b := by
  obtain ⟨A,hb,hp,hh,ht⟩ := Y.fixed h hi L M pre I P hd Q K hQ
  obtain ⟨B,U,hcost,hB⟩ := L.pool_settles h hi M (Y.enlarged L M pre Q) K I P
  obtain ⟨ρ,_,hρ⟩ := exists_le_of_expect_le univ_nonempty hcost
  let R := fun b : Bool => if b then Y.orders I Q h.feasible else U ρ
  refine ⟨A,B ρ,I.combineOrders R,hb,?_,?_,?_,ρ,?_⟩
  · unfold R
    linarith only [hp,hρ,I.paired_price P (Y.orders I Q h.feasible) (U ρ)]
  · intro σ c i W e k J hu ha
    obtain ⟨he,hk,T,p,hT,Z,rfl,hd',hz,hr⟩ :=
      hh σ c i W e k J hu (ha.mono_right subset_union_left)
    refine ⟨he,hk,T,p,?_,Z,rfl,hd',fun z he w =>
      I.combineOrders_sub R true w z p true (hz z he w)⟩
    intro hT'
    exact hr ρ (hB ρ true σ c T ((mem_union.mp hT').resolve_left hT) _ _ _
      (RegularIndex.partner Z h.feasible) hu (ha.mono_right subset_union_right)).1
  · intro σ c i W e k J hu ha
    obtain ⟨he,T,p,hT,Z,hd'⟩ := ht σ c i W e k J hu (ha.mono_right subset_union_left)
    refine ⟨he,T,p,?_,Z,hd'⟩
    intro hT'
    exact Bool.false_ne_true (hB ρ false σ c T ((mem_union.mp hT').resolve_left hT)
      _ _ _ Z hu (ha.mono_right subset_union_right)).1.2.2.1
  intro b σ c T hT W p k J hu ha
  obtain ⟨hR,hq⟩ := hB ρ b σ c T hT W p k J hu ha
  exact ⟨hR,fun z f t Z he w => I.combineOrders_sub R false w z f b (hq z f t Z he w)⟩

end ScarceTable


end
end Tuza.ColorPlan

