import Tuza.Close18Offer

/-! # Reducing the §20 batch without recharging any light nomination -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open FullCut RegularIndex
namespace WeakBatch
variable {K : C.BlockKit} (B : WeakBatch K) (R : Finset B.sites)

def piece (i : B.sites) (π : Order V) : C.MarkBuy := fun b σ c =>
  if i ∈ R then ∅ else if b then (B.rule i).heads π c else (B.rule i).tails c σ

def reduced (π : Order V) := MarkBuy.pack (fun i => B.piece R i π)
def reducedBill (π : Order V) : C.MarkTally :=
  fun b σ c => ∑ i, ((B.piece R i π b σ c).card : ℝ)

theorem reduced_bound (π : Order V) :
    C.MarkBound (B.reduced R π) (B.reducedBill R π) 9 B.sites.card := by
  have hh (i : B.sites) : C.MarkBound (B.piece R i π)
      (fun b σ c => (B.piece R i π b σ c).card) 9 1 := by
    apply MarkBound.exact_size
    intro σ
    obtain ⟨W,hw,hp⟩ := (B.rule i).bits π
    refine ⟨W,hw,fun c d hcd => ?_⟩
    simp only [piece,hp c d hcd,ite_true]
  unfold reduced reducedBill
  simpa only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one] using
    MarkBound.pack (N := fun _ => 1) hh

theorem piece_price (hc : ∀ i ∈ R, B.price i = 98 ∧ (B.rule i).lights = ∅) (i : B.sites) :
    (𝔼 π, markBill (C := C) (B.piece R i π)) + 27/4 * (B.rule i).lights.card +
      (if i ∈ R then 98 else 0) ≤ B.price i := by
  by_cases hr : i ∈ R
  · simp [piece,markBill,hr,(hc _ hr).1,(hc _ hr).2]
  simp only [markBill,piece,hr,↓reduceIte,Bool.false_eq_true,Fintype.expect_const,
    expect_add_distrib,← mul_expect]
  linarith only [(B.rule i).budget]

theorem reduced_weight (hc : ∀ i ∈ R, B.price i = 98 ∧ (B.rule i).lights = ∅) :
    (𝔼 π, C.tallyWeight (B.reducedBill R π)) + 27/4 * B.lights.card + 98 * R.card ≤
      ∑ i, (B.price i : ℝ) := by
  have he (π : Order V) :
      C.tallyWeight (B.reducedBill R π) = ((∑ i, markBill (C := C) (B.piece R i π) : ℚ) : ℝ) := by
    unfold reducedBill
    rw [C.tally_sum (fun i b σ c => (B.piece R i π b σ c).card),Rat.cast_sum]
    exact sum_congr rfl fun i _ => C.tally_exact _
  have hl : (B.lights.card : ℚ) ≤ ∑ i, ((B.rule i).lights.card : ℚ) := by
    exact_mod_cast card_biUnion_le
  have ht := sum_le_sum (s := univ) fun i _ => B.piece_price R hc i
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← expect_sum_comm,← sum_filter,
    filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul] at ht
  have hu : (𝔼 π, ∑ i, markBill (C := C) (B.piece R i π)) + 27/4 * B.lights.card + 98 * R.card ≤
      ∑ i, B.price i := by linarith only [ht,hl]
  simp_rw [he]
  have hh := (Rat.cast_le (K := ℝ)).mpr hu
  simpa [Fintype.expect_eq_sum_div_card] using hh

theorem piece_sub {i : B.sites} (hi : i ∉ R) (π : Order V) (σ : C.B → Fin 3) :
    (B.rule i).heads π c ⊆ B.reduced R π true σ c ∧
    (B.rule i).tails c σ ⊆ B.reduced R π false σ c := by
  constructor <;> intro e he <;> exact mem_biUnion.mpr ⟨i,mem_univ _,by simp [piece,hi,he]⟩

end WeakBatch

end
end Tuza.ColorPlan

