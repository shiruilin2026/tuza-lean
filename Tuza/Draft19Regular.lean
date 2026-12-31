import Tuza.Draft19Faces
import Tuza.Draft19One

/-! # §19. The regular and tails alternatives for unpaired D′ requests -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (K : C.BlockKit) (P : X.Plans)

namespace Draft14
open Tuza.Requests
open Tuza.Credits (Permission bit)
variable (D : Finset (Fin (singleCount F))) {i j : Fin (singleCount F)}
    {T R W Z : Edges V} {e f r k : Sym2 V}

variable (L : C.KLabels X.shortMembers)

variable (D' : ∀ j : late X, Draft19.Client C (X.entry j))


include h hi in
theorem regular_or_tail (j : late X) :
    ∃ (R : X.Orders) (Y : Coin V → C.MarkBuy) (u : Coin V → C.MarkTally),
      (∀ s, C.MarkBound (Y s) (u s) 4 1) ∧
      (𝔼 s, C.tallyWeight (u s)) + X.totalOrders P R ≤ 12 ∧
      ∀ s b σ c, ¬ K.secured b σ c (D' j).request → Disjoint (D' j).request (Y s b σ c) →
        (X.ToRegular j (D' j).request ∧ X.fulfills j (D' j).request R b) ∨
        (b = true ∧ ¬X.ToRegular j (D' j).request) := by
  by_cases hr : X.ToRegular j (D' j).request
  · obtain ⟨R,hR,ha⟩ := X.designation_order h hi P j (D' j).request true
    refine ⟨R,fun _ _ _ _ => ∅,fun _ _ _ _ => 0,?_,?_,fun _ b _ _ _ _ =>
      .inl ⟨hr,ha b (.inl rfl)⟩⟩
    · intro _
      exact ⟨by simp,fun _ => (Cut.IntegerBill.zero _ _).relax le_rfl zero_le_one⟩
    simp [tallyWeight,designationFee,hr] at hR ⊢
    linarith
  obtain ⟨Y,u,hl,hu,hh⟩ := one_tails X h j _ _ (D' j).second (D' j).basic
  refine ⟨X.noRequests,Y,u,hl,by rw [hu,X.no_orders]; norm_num,?_⟩
  rintro s (_|_) σ c hn hd
  · exact (hh s K σ c hn hd).elim
  exact .inr ⟨rfl,hr⟩

include h hi in
theorem unpaired_orders :
    ∃ (R : X.Orders) (Y : Coin V → C.MarkBuy) (u : Coin V → C.MarkTally),
      (∀ s, C.MarkBound (Y s) (u s) 4 (packingNumber G)) ∧
      (𝔼 s, C.tallyWeight (u s)) + X.totalOrders P R ≤ 12 * (clients X D').singlesLeft.card ∧
      ∀ j ∈ (clients X D').singlesLeft, ∀ s b σ c, ¬ K.secured b σ c (D' j).request →
        Disjoint (D' j).request (Y s b σ c) →
        (X.ToRegular j (D' j).request ∧ X.fulfills j (D' j).request R b) ∨
        (b = true ∧ ¬X.ToRegular j (D' j).request) := by
  let B := clients X D'
  choose R Y u hl hu hh using fun j : B.singlesLeft => regular_or_tail X h hi K P D' j
  refine ⟨X.combineOrders R,fun s => MarkBuy.pack (fun j => Y j s),
    fun s b σ c => ∑ j, u j s b σ c,?_,?_,?_⟩
  · intro s
    have hm := MarkBound.pack (N := fun _ => 1) (fun j => hl j s)
    simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one] at hm
    exact hm.relax le_rfl ((Nat.cast_le.mpr (card_le_univ _)).trans (B.client_count h X))
  · have hs := sum_le_sum (s := univ) fun j _ => hu j
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe] at hs
    simp only [C.tally_sum,expect_sum_comm]
    change _ ≤ 12 * (B.singlesLeft.card : ℝ)
    linarith only [hs,X.combineOrders_price P R]
  intro j hj s b σ c hn hd
  let v : B.singlesLeft := ⟨j,hj⟩
  have ht : Disjoint (D' j).request (Y v s b σ c) :=
    hd.mono_right (subset_biUnion_of_mem (fun i => Y i s b σ c) (mem_univ v))
  exact (hh v s b σ c hn ht).imp_left fun H => ⟨H.1,X.fulfill_lift (B := R) v H.2⟩

end Draft14
end
end Tuza.ColorPlan.RegularIndex
