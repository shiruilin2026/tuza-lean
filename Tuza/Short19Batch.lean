import Tuza.Short19D

/-! # Paying both kinds of clients out of one §20 ledger -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T U W : Edges V} {e f r k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


namespace RegularIndex
variable (X : C.RegularIndex) (P : X.Plans) (K : C.BlockKit)
    {Z D : Finset (Edges V)} (A : ∀ i : Z, C.Z19Site i.val) (B : ∀ i : D, C.D19Site i.val)

include h hi A B in
theorem settle_DZ19 [Nonempty V] (L : C.KLabels X.shortMembers) :
    X.LocalPageTeam P K (X.mainGroup ∪ (Z ∪ D)) (X.selectedRule L)
      (169/2 * X.fanMembers.card +
        (86 * C.scarceSites.card + 14 * C.release.card + 86 * X.shortMembers.card) +
        (82 * Z.card + 151/2 * D.card))
      19 (X.fanMembers.card + (packingNumber G + 2 * X.shortMembers.card) +
        (Z.card + (D.card : ℝ))) := by
  let R : (Z × Bool) ⊕ D → C.Short19Request :=
    Sum.elim (fun j => (A j.1).requests h j.2) (fun i => (B i).request)
  let u (i : Z) : C.MarkTally := fun b σ c => ((A i).long b σ c).card
  have hu : C.MarkBound (MarkBuy.pack (fun i => (A i).long)) (fun b σ c => ∑ i, u i b σ c)
      19 Z.card := by
    simpa [u] using MarkBound.pack (fun i => (A i).local_long)
  have hb : C.tallyWeight (fun b σ c => ∑ i, u i b σ c) ≤ 58 * Z.card := by
    rw [C.tally_sum u]
    simp [u,fun i => (A i).long_price h,mul_comm]
  choose Y hl hp ht using (fun i => (B i).payment h K)
  let v (i : D) : C.MarkTally := fun b σ c => (Y i b σ c).card
  have hv : C.MarkBound (MarkBuy.pack Y) (fun b σ c => ∑ i, v i b σ c) 19 D.card := by
    simpa [v] using MarkBound.pack hl
  have hc : C.tallyWeight (fun b σ c => ∑ i, v i b σ c) ≤ 127/2 * D.card := by
    rw [C.tally_sum v]
    simpa [v,mul_comm] using sum_le_sum (s := univ) (fun i _ => hp i)
  have hh := (C.tally_add (fun b σ c => ∑ i, u i b σ c)
    (fun b σ c => ∑ i, v i b σ c)).le.trans (add_le_add hb hc)
  have he : 82 * (Z.card : ℝ) + 151/2 * D.card =
      (58 * Z.card + 127/2 * D.card) + 12 * Fintype.card ((Z × Bool) ⊕ D) := by
    simp; ring
  rw [he]
  refine X.settle19 h hi P K R L (hu.union hv) hh ?_
  intro b σ c S hs T e k I _ hn hd
  rcases mem_union.mp hs with hs|hs
  · let i : Z := ⟨S,hs⟩
    have hm : (A i).long b σ c ⊆ MarkBuy.pack (fun i => (A i).long) b σ c :=
      subset_biUnion_of_mem (fun i => (A i).long b σ c) (mem_univ i)
    obtain ⟨j,hj⟩ := (A i).short_only h I hn (hd.mono_right (hm.trans subset_union_left))
    exact ⟨.inl (i,j),hj⟩
  let i : D := ⟨S,hs⟩
  have hm : Y i b σ c ⊆ MarkBuy.pack Y b σ c :=
    subset_biUnion_of_mem (fun i => Y i b σ c) (mem_univ i)
  exact ⟨.inr i,ht i b σ c _ _ _ I hn (hd.mono_right (hm.trans subset_union_right))⟩

end RegularIndex

end
end Tuza.ColorPlan

