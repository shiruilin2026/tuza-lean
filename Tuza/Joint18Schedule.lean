import Tuza.Joint18AllPairs

/-! # Disjoint paired nominations and the exact residual allowance for §19 -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}

namespace TicketSheet
variable (A : C.TicketSheet J) (hv : IsFeasible (triangles G) F) (U : A.Reserve)
    (h : IsOptimal (triangles G) F) {ι : Type*} [Fintype ι]

def pairedRows := A.primes.filter (fun j => (A.row j).paired = true)
def unpairedRows := A.primes.filter (fun j => (A.row j).paired ≠ true)

/-- The unpaired tariff is determined by the contents of the whole
base, not by the opposite end of the individual request. -/
def unpairedRate (j : J) : ℚ :=
  let i := (A.row j).book
  if (A.rangeAt i .prime).card = 1 then
    Credits.singleAllowance (A.rangeAt i .both).card (A.rangeAt i .heads).card
      (A.rangeAt i .light).card
  else 12

theorem unpaired_eq {j} (hj : j ∈ A.unpairedRows) :
    A.requestRate hv U j = A.unpairedRate j := by
  obtain ⟨hm,hn⟩ := mem_filter.mp hj
  have hp := (mem_filter.mp hm).2
  have hi : ¬ A.alone hv U j := fun hh => hn (A.individual j hv U hh)
  have hh : (A.row j).a ∉ (A.portfolio hv U (A.row j).book).paired := by
    intro ha
    obtain ⟨k,hk,hq,he⟩ := (A.paired _).mp ha
    obtain rfl := A.at_pair k hv hk he
    exact hn hq
  rw [requestRate,TicketPortfolio.requestRate,ite_eq_right (fun h => hi ⟨hp,h⟩),ite_eq_right hh]
  rfl

theorem unpaired_bounds (j : J) :
    A.unpairedRate j = 43/4 ∨ A.unpairedRate j = 12 := by
  unfold unpairedRate Credits.singleAllowance
  dsimp only
  split_ifs <;> simp

theorem row_cap :
    (∑ j ∈ A.pairedRows, A.requestRate hv U j) + (∑ j ∈ A.unpairedRows, A.unpairedRate j)
      ≤ (A.register hv U).individuals + (A.register hv U).allowance := by
  rw [← sum_congr rfl (fun j hj => A.unpaired_eq hv U hj)]
  change (∑ j ∈ A.primes.filter (fun j => (A.row j).paired = true), A.requestRate hv U j) +
    (∑ j ∈ A.primes.filter (fun j => ¬ (A.row j).paired = true), A.requestRate hv U j) ≤ _
  rw [sum_filter_add_sum_filter_not]
  exact A.request_sum hv U

/-- Each paired request is listed once with its two rows, in either order. -/
structure Pairing (A : C.TicketSheet J) (ι : Type*) where
  left : ι → J
  right : ι → J
  distinct : Function.Injective (Sum.elim left right)
  full : ∀ j ∈ A.pairedRows, (∃ i, left i = j) ∨ ∃ i, right i = j
  r : ι → V
  u : ι → V
  w : ι → V
  v : ι → V
  z : ι → V
  pair : ∀ i, C.RequestPair (r i) (u i) (w i) (v i) (z i)
  first : ∀ i, (A.row (left i)).PairedAt (r i) (u i) (w i) (v i)
  second : ∀ i, (A.row (right i)).PairedAt (r i) (w i) (u i) (z i)

namespace Pairing
variable {A} (P : A.Pairing ι)

def request (i : ι) := tri (P.r i) (P.u i) (P.w i)

theorem image_eq : univ.image (Sum.elim P.left P.right) = A.pairedRows := by
  refine Subset.antisymm ?_ ?_
  · intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    cases i with
    | inl i => exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(P.first i).prime⟩,(P.first i).paired⟩
    | inr i => exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(P.second i).prime⟩,(P.second i).paired⟩
  intro j hj
  rcases P.full j hj with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact mem_image.mpr ⟨.inl i,mem_univ _,rfl⟩
  exact mem_image.mpr ⟨.inr i,mem_univ _,rfl⟩

include P in
theorem pair_count : A.pairedRows.card = 2 * Fintype.card ι := by
  rw [← P.image_eq,card_image_of_injective _ P.distinct,card_univ,Fintype.card_sum,two_mul]

theorem rate_sum :
    (∑ i, (A.requestRate hv U (P.left i) + A.requestRate hv U (P.right i))) =
      ∑ j ∈ A.pairedRows, A.requestRate hv U j := by
  rw [← P.image_eq,sum_image (f := A.requestRate hv U) P.distinct.injOn,
    Fintype.sum_sum_type,sum_add_distrib]
  rfl

include hv in
theorem joint_of_missed (i : ι) {K : C.BlockKit} {σ : C.B → Fin 3}
    (hn : ¬K.secured b σ c (P.request i)) :
    joint (P.r i) (P.u i) (P.w i) c := by
  refine ⟨Bool.eq_false_iff.mpr fun he => hn ⟨s(P.r i,P.u i),by simp [request,tri],
      .inl ⟨C.single_edge_blue hv (P.pair i).first (by simp [tri]) ,he⟩⟩,
    Bool.eq_false_iff.mpr fun he => hn ⟨s(P.r i,P.w i),tip_edge _ _ _,
      .inl ⟨C.single_edge_blue hv (P.pair i).second (by simp [tri]),he⟩⟩⟩

end Pairing
end TicketSheet

end
end Tuza.ColorPlan

