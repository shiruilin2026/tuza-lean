import Tuza.Extend19Count

/-! # Exterior reassignment strictly improves the integer obstruction

Selected sites have already left the discount set. They therefore
lose no separate savings upon reassignment to the shared register.
-/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)




variable [Nonempty V] (X : C.RegularIndex) (all : Bool)

theorem ext_remainder19 :
    X.openClaims (X.paidExt19 all) = X.openClaims X.paidGZD19 \ X.extSites19 X.paidGZD19 all := by
  ext i
  rw [X.openExt19,mem_sdiff,extSites19,mem_filter]
  tauto

theorem ext_discount19 : X.discounted (X.paidExt19 all) = X.discounted X.paidGZD19 := by
  unfold discounted
  rw [X.otherAfter21,X.otherAfter21]
  ext i
  simp only [mem_inter,mem_filter,paidExt19,mem_union]
  constructor
  · exact fun hi => ⟨⟨hi.1.1,fun h => hi.1.2 (.inl h)⟩,hi.2⟩
  rintro ⟨⟨ho,hn⟩,hd⟩
  refine ⟨⟨ho,fun h => ?_⟩,hd⟩
  obtain ⟨j,hj,he⟩ := mem_image.mp (h.resolve_left hn)
  obtain rfl := X.entry.injective he
  exact (mem_sdiff.mp hd).2 (X.claim_costly_sub (mem_sdiff.mp (mem_filter.mp hj).1).1)

omit [Nonempty V] in
theorem ext_floor19 (i) : 26 ≤ X.fallbackUnits i := by
  unfold fallbackUnits smallFee
  split_ifs <;> decide

theorem ext_units19 :
    X.unitsAfter21 (X.paidExt19 all) + 26 * (X.extSites19 X.paidGZD19 all).card ≤
      X.unitsAfter21 X.paidGZD19 := by
  have hs : X.extSites19 X.paidGZD19 all ⊆ X.openClaims X.paidGZD19 := filter_subset _ _
  have hx := sum_le_sum (s := X.extSites19 X.paidGZD19 all) (fun i _ => X.ext_floor19 i)
  simp only [sum_const,smul_eq_mul,mul_comm _ 26] at hx
  rw [unitsAfter21,X.ext_remainder19,unitsAfter21]
  exact (Nat.add_le_add_left hx _).trans (sum_sdiff hs).le

theorem ext_hard_count19 :
    (X.extHard19 X.paidGZD19 all).card ≤ (X.extSites19 X.paidGZD19 all).card := by
  simpa [X.ext_card19] using (card_le_univ (X.extHard19 X.paidGZD19 all))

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



variable [Nonempty V]


variable (all : Bool)


omit N hb hm hi hr in
theorem ext_credit_eq19 :
    creditExt19 O B X all = (X.extSites19 X.paidGZD19 all).card +
      19 * (X.extOutside19 X.paidGZD19 all).card + 4 * jointCreditGZD19 O B X := by
  rw [creditExt19,X.ext_discount19]
  rfl

omit N hb hm hi hr in
theorem ext_debt_reduction19 :
    debtExt19 X all + 75 * (X.extSites19 X.paidGZD19 all).card ≤
      4 * X.unitsAfter21 X.paidGZD19 := by
  unfold debtExt19
  have := X.ext_hard_count19 all
  have := X.ext_units19 all
  omega

theorem ext_improvement19 :
    640 * coveringNumber G + 512 * deficit (triangles G) + jointCreditGZD19 O B X +
      19 * (X.extSites19 X.paidGZD19 all).card + 4 * (X.extOutside19 X.paidGZD19 all).card ≤
      1568 * packingNumber G + X.unitsAfter21 X.paidGZD19 := by
  have hh := N.exterior19_count hb hm X hi hr all
  rw [ext_credit_eq19] at hh
  have := ext_debt_reduction19 X all
  omega

theorem ext_necessary19 (h : ¬Bound49 G) :
    32 + 512 * deficit (triangles G) + jointCreditGZD19 O B X +
      19 * (X.extSites19 X.paidGZD19 all).card + 4 * (X.extOutside19 X.paidGZD19 all).card ≤
      X.unitsAfter21 X.paidGZD19 := by
  have := N.ext_improvement19 hb hm X hi hr all
  unfold Bound49 at h
  omega

end NormalBlocks
end
end Tuza

