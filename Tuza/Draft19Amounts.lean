import Tuza.Draft19Assembly

/-! ## The exact contributions of the D′ users to the §22 comparison -/
namespace Tuza.ColorPlan.Draft19
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Edges V} {e f g k r : Sym2 V}
namespace Batch
variable {J : Type*} [Fintype J] (B : Batch C J) (h : IsOptimal (triangles G) F)
    {i j k : J}
variable {E : Finset (Edges V)} (P : ∀ i : E, C.TicketSite i.val)
    (hn : ∀ i j, ((P i).request j).role ≠ .prime)
    (ho : ∀ j, B.single j ∉ E)

def registeredSingles := univ.filter (fun i : B.exposed => i.val ∈ B.singlesLeft)
def plainSingles := B.singlesLeft \ B.exposed
def bare := univ \ B.exposed

theorem registered_image :
    B.registeredSingles.image Subtype.val = B.singlesLeft ∩ B.exposed := by
  ext i
  simp [registeredSingles,and_comm]

theorem single_count : B.registeredSingles.card + B.plainSingles.card = B.singlesLeft.card := by
  have hn := card_image_of_injective B.registeredSingles Subtype.val_injective
  rw [←hn,B.registered_image,plainSingles]
  exact card_inter_add_card_sdiff _ _

theorem total_count : B.exposed.card + B.bare.card = Fintype.card J := by
  rw [bare,card_sdiff_of_subset (subset_univ _),card_univ]
  have hh := card_le_univ B.exposed
  omega

namespace Setup
variable {B P h} (R : B.Setup h P)

theorem primes : R.A.primes = univ.image Sum.inl := by
  ext j
  cases j with
  | inl i => simp [TicketSheet.primes,R.first,(B.use_spec h i).2.2.1]
  | inr i => simp [TicketSheet.primes,R.nonprime]

theorem remaining : R.A.unpairedRows = B.registeredSingles.image Sum.inl := by
  ext j
  rw [TicketSheet.unpairedRows,R.primes]
  cases j with
  | inl i =>
    rw [mem_filter,R.first,ne_eq,(B.use_spec h i).2.2.2.1]
    simp [registeredSingles,singlesLeft]
  | inr i => simp

theorem outside :
    R.assembly.outside + B.plainSingles.card = B.bare.card := by
  have hq := R.assembly.accounting.1
  rw [Fintype.card_coe] at hq
  have ht : R.A.pairedRows.card + R.A.unpairedRows.card = R.A.primes.card :=
    card_filter_add_card_filter_not _
  rw [R.primes,R.remaining,card_image_of_injective _ Sum.inl_injective,
    card_image_of_injective _ Sum.inl_injective,card_univ,Fintype.card_coe] at ht
  have := B.pair_count h
  have := B.single_count
  have := B.total_count
  omega

theorem rates :
    (∑ j, (R.A.row j).role.rate) = 28 * B.exposed.card + ∑ i, (P i).fee := by
  rw [Fintype.sum_sum_type]
  have he : (∑ j : TicketSite.Slots P, (R.A.row (.inr j)).role.rate) = ∑ i, (P i).fee := by
    unfold TicketSite.fee
    rw [←TicketSite.charge P]
    exact sum_congr rfl fun j _ => by rw [R.other j.1 j.2]; rfl
  rw [he]
  simp [R.first,fun i => (B.use_spec h i).2.2.1,TicketRole.rate,mul_comm]

def tariff (j : J) : ℚ :=
  if he : j ∈ B.exposed then R.A.tariff18 (.inl ⟨j,he⟩) else 12

theorem tariff_values (j : J) : R.tariff j = 43/4 ∨ R.tariff j = 12 := by
  unfold tariff TicketSheet.tariff18
  split_ifs <;> simp

theorem tariffs :
    (∑ j ∈ B.singlesLeft, R.tariff j) =
    (∑ j ∈ R.A.unpairedRows, R.A.tariff18 j) + 12 * B.plainSingles.card := by
  rw [←sum_inter_add_sum_sdiff B.singlesLeft B.exposed,
    ←B.registered_image,sum_image Subtype.val_injective.injOn,R.remaining,
    sum_image Sum.inl_injective.injOn]
  congr 1
  · exact sum_congr rfl fun j _ => by rw [tariff,dite_eq_left j.property]
  rw [sum_congr rfl (g := fun _ => (12:ℚ)) (fun i hi =>
    show R.tariff i = 12 by rw [tariff,dite_eq_right (mem_sdiff.mp hi).2])]
  simp [plainSingles,mul_comm]

/-- The row allowance 28 remains after the 58-unit long payment. The
extra 11 is counted for every absent or marked addition, so the argument
also applies without deciding which of the two actually occurs. -/
theorem input :
    RegularIndex.Draft22.input18 R.assembly + 11 * B.bare.card +
      ((∑ j ∈ B.singlesLeft, R.tariff j : ℚ) : ℝ) ≤
      28 * Fintype.card J + ((∑ i, (P i).fee : ℚ) : ℝ) := by
  unfold RegularIndex.Draft22.input18
  rw [R.rates,R.tariffs]
  push_cast
  have ho : (R.assembly.outside : ℝ) + B.plainSingles.card = B.bare.card := by
    exact_mod_cast R.outside
  have ht : (B.exposed.card : ℝ) + B.bare.card = Fintype.card J := by
    exact_mod_cast B.total_count
  linarith only [ho,ht,Nat.cast_nonneg (α := ℝ) B.plainSingles.card,
    Nat.cast_nonneg (α := ℝ) R.assembly.outside]

end Setup
end Batch
end
end Tuza.ColorPlan.Draft19
