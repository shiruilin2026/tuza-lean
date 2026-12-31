import Tuza.ProtectedCut

/-! # Base costs on the two branches, with the block savings averaged

The inputless-block credit on tails holds in expectation. It need not
be a pointwise saving against a cut with all its block edges present.
-/
namespace Tuza
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F B O J : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {e f r : Sym2 V} {T E P : Edges V} {c : V → Bool}

theorem FullCut.Paid.real {p : Rule V} {n : ℕ} (h : Paid p n) :
    2 * (𝔼 c, ((p c).card : ℝ)) ≤ n := by
  unfold Paid at h
  simp only [Fintype.expect_eq_sum_div_card] at h ⊢
  simpa using (Rat.cast_le (K := ℝ)).mpr h

namespace NormalBlocks
variable (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
   (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
   (K : C.BlockKit) {σ : C.B → Fin 3}
include N hb

theorem heads_count (he : E ⊆ C.compulsory) :
    (extended G (B ∪ O)).card + (C.compulsory \ E).card + C.release.card + E.card ≤
       3 * singleCount (B ∪ O) + 6 * (books (B ∪ O)).card := by
  have h₁ := N.initial
  have h₂ := N.compulsory_size C hb
  have ho := N.optimal.feasible.mono (show O ⊆ B ∪ O from subset_union_right)
  rw [N.ordinary_eq,ho.card_bases (triangles_triple G)] at h₁
  have := card_sdiff_add_card_eq_card he
  have := singleCount_add (B ∪ O)
  omega

theorem heads_initial (he : E ⊆ C.compulsory) (σ : C.B → Fin 3) :
    2 * (𝔼 c, ((K.initial E true σ c).card : ℝ)) + C.release.card + E.card ≤
      3 * (singleCount (B ∪ O) : ℝ) + 6 * (books (B ∪ O)).card := by
  have hs : C.compulsory \ E ⊆ extended G (B ∪ O) := by
    intro e h
    obtain ⟨i,hi,hm⟩ := mem_biUnion.mp (mem_sdiff.mp h).1
    have hi' := (mem_filter.mp (mem_sdiff.mp hi).1).1
    exact mem_union_left _ (occupied_mono sdiff_subset (support_subset_occupied hi' (fixed_subset _ hm)))
  have hp : Paid (K.initial E true σ)
      ((extended G (B ∪ O)).card + (C.compulsory \ E).card) := by
    have H := Cut.mean_bound G (extended G (B ∪ O)) (C.compulsory \ E) ∅ ∅
    simp only [sdiff_eq_empty_iff_subset.mpr hs,card_empty,Nat.add_zero] at H
    simp only [Paid,ColorPlan.BlockKit.initial,↓reduceIte]
    linarith
  have hc := (Nat.cast_le (α := ℝ)).mpr (N.heads_count hb he)
  have h' := hp.real
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hc h'
  linarith

theorem block_prices :
    (∑ i, (K.block i).price false) + 2 * (inputless G O B).card = 6 * B.card := by
  have h0 : (∑ i, if (K.block i).inputs = ∅ then 1 else 0) = (inputless G O B).card := by
    simp only [N.kit_inputs hb]
    rw [sum_coe_sort C.B (fun g => if blockInputs G O g = ∅ then 1 else 0),hb,
      inputless,card_filter]
    apply sum_congr rfl
    intro i _
    simp only [blockInputs,← disjoint_iff_inter_eq_empty,disjoint_comm]
  rw [← h0,mul_sum,← sum_add_distrib]
  have hp (i : C.B) : (K.block i).price false +
      2 * (if (K.block i).inputs = ∅ then 1 else 0) = 6 := by
    by_cases hh : (K.block i).inputs = ∅ <;>
      simp [Block.price,Block.allEdges,nonempty_iff_ne_empty,hh]
  simp only [hp,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,hb,mul_comm,Nat.cast_id]

theorem tails_initial (E : Edges V) (σ : C.B → Fin 3) :
    2 * (𝔼 c, ((K.initial E false σ c).card : ℝ)) + C.release.card +
      2 * (inputless G O B).card ≤
      3 * (singleCount (B ∪ O) : ℝ) + 6 * (books (B ∪ O)).card := by
  have hp : Paid (K.initial E false σ)
      (2 * C.compulsory.card + C.blue.card + ∑ i, (K.block i).price false) :=
    ((paid_point (p := fun _ => C.compulsory) (c := C.compulsory.card)
      fun _ => le_rfl).union (paid_select G C.blue true)).union
      (Paid.many univ _ _ (fun i _ => (K.block i).pays G false (σ i)))
  have hh : 2 * C.compulsory.card + C.blue.card + (∑ i, (K.block i).price false) +
      C.release.card + 2 * (inputless G O B).card =
      3 * singleCount (B ∪ O) + 6 * (books (B ∪ O)).card := by
    have := N.released_count C hb
    have := N.block_prices hb K
    unfold singleCount
    omega
  have hc := congrArg (Nat.cast : ℕ → ℝ) hh
  have h' := hp.real
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hc h'
  linarith only [h',hc]

end NormalBlocks
end
end Tuza
