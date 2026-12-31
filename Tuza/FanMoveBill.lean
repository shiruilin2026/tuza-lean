import Tuza.FanMoveIndex

/-! # Paying both covers after the simultaneous book changes -/
namespace Tuza
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F B O J : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {e f r : Sym2 V} {T E P : Edges V} {c : V → Bool}

open Components
namespace ColorPlan
def reconfigured (C : ColorPlan G F) (E : Edges V) := bases C.chooseAll.selected ∪ E

def Corrections.Buys {K : C.BlockKit} (A : C.Corrections K) (R : Edges V) :=
  ∀ c, ∀ r ∈ R, Cut.same c r = true → r ∈ A.edges true c
end ColorPlan

namespace NormalBlocks
variable (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
   (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
   (K : C.BlockKit) {σ : C.B → Fin 3}
include N hb

variable {R : Edges V} (M : C.Moves E R) (hi : C.DistinctInputs)
    (A : C.Corrections K) (H : A.Buys R)
include M hi H

omit hb in
theorem moved_heads (c : V → Bool) :
    IsCover (triangles G) (A.purchases (C.reconfigured E) true c) := by
  intro T ht
  have purchase {e} (he : e ∈ T) (h : e ∈ C.compulsory \ C.reconfigured E ∨
      e ∈ extended G (B ∪ O) ∧ Cut.same c e = true) :
      e ∈ A.purchases (C.reconfigured E) true c := by
    refine mem_union_left _ ?_
    simp only [ColorPlan.BlockKit.initial,↓reduceIte]
    exact (Cut.mem_purchase (triangle_subset_edges G ht he) c).mpr
      (h.imp_right fun hh => .inl hh)
  by_cases hh : T ⊆ extended G (B ∪ O) ∪ R
  · obtain ⟨e,he,hc⟩ := Cut.noncrossing ht c
    rcases mem_union.mp (hh he) with he'|he'
    · exact ⟨_,he,purchase he (.inr ⟨he',hc⟩)⟩
    exact ⟨_,he,mem_union_right _ (H c e he' hc)⟩
  by_cases hd : Disjoint T C.compulsory
  · have he : ¬T ⊆ extended G (B ∪ O) := fun h => hh (h.trans subset_union_left)
    have hn : C.Nonface T := fun i hi' hs => he (hs.trans (C.block_subset_extended hi'))
    obtain ⟨e,he,he'⟩ := not_subset.mp he
    exact K.protected_contact (A.covers true c) ht
      ((C.external_triangle N.optimal ht hn hd).2 e he (.inl he'))
  obtain ⟨e,he,hp⟩ := not_disjoint_iff.mp (M.safe N.optimal hi ht hd hh)
  exact ⟨_,he,purchase he (.inl hp)⟩

include hm
theorem moved_cover (b : Bool) (c : V → Bool) :
    IsCover (triangles G) (A.purchases (C.reconfigured E) b c) := by
  cases b
  · exact N.protected_tails hb hm K (A.covers false c) _
  exact N.moved_heads K M hi A H c

theorem moved_mean (b : Bool) :
    (coveringNumber G : ℝ) ≤ (𝔼 c, ((K.initial (C.reconfigured E) b A.pairs c).card : ℝ)) +
      (𝔼 c, A.count b c) := by
  rw [← expect_add_distrib]
  have hle (c) : (coveringNumber G : ℝ) ≤ A.outlay (C.reconfigured E) b c :=
    le_trans (Nat.cast_le.mpr (N.moved_cover hb hm K M hi A H b c).tau_le) (A.outlay_bound _ _ _)
  simpa only [Fintype.expect_const,ColorPlan.Corrections.outlay] using
    (expect_le_expect (s := univ) (fun c _ => hle c))

theorem moved_inequality (Y : Repairs G (B ∪ O)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      58 * C.release.card + 44 * (inputless G O B).card + 36 * C.specialSingles.card +
      36 * E.card + 44 * ((Y.omitEdges.card : ℝ) - Y.buy.card) ≤
    392 * (packingNumber G : ℝ) + 44 * (supplement G (B ∪ O)).card +
      A.weight - 86 * singleCount (B ∪ O) := by
  have hd := (Nat.cast_le (α := ℝ)).mpr (Y.six N.optimal)
  have hp : (B ∪ O).card ≤ packingNumber G :=
    N.optimal.feasible.card_le_nu (triangles_triple G)
  have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.sub_add_cancel hp)
  have hs := congrArg (Nat.cast : ℕ → ℝ) (singleCount_add (B ∪ O))
  have hh := N.heads_initial hb K (E := C.reconfigured E) (M.all_sub N.optimal hi) A.pairs
  rw [ColorPlan.reconfigured,card_union_of_disjoint (M.separate N.optimal),
    C.chooseAll.count_bases N.optimal hi] at hh
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hd he hs hh
  have hl := N.moved_mean hb hm K M hi A H
  rw [deficit_eq N.optimal]
  change 160 * (coveringNumber G : ℝ) + 128 * ((packingNumber G - (B ∪ O).card : ℕ) : ℝ)
    + _ + _ + _ + _ + _ ≤ _
  unfold ColorPlan.Corrections.weight
  unfold ColorPlan.reconfigured at hl
  linarith only [hd,he,hs,hl true,hl false,hh,
    N.tails_initial hb K (bases C.chooseAll.selected ∪ E) A.pairs]

end NormalBlocks
end
end Tuza
