import Tuza.ScarceMenu

/-! # The complete family of §20 sites and a local account for its corrections -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t u v : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


def scarceSites (C : ColorPlan G F) :=
  (triangles G).filter fun S => C.Weak S ∧
    ∀ f ∈ S, ∀ g ∈ S, f ≠ g → C.basicTriangles f = ∅ ∨ C.basicTriangles g = ∅

structure ScarceTable (C : ColorPlan G F) where
  first : C.scarceSites → Sym2 V
  second : C.scarceSites → Sym2 V
  last : C.scarceSites → Sym2 V
  rate : C.scarceSites → ScarceRate
  face : ∀ i, C.Scarce i.val (first i) (second i) (last i)
  row : ∀ i, C.PriceRow i.val (first i) (second i) (last i) (rate i)

include h in
theorem scarceTable (C : ColorPlan G F) (hi : C.DistinctInputs) : Nonempty C.ScarceTable := by
  have H (i : C.scarceSites) : ∃ f g m a, C.Scarce i.val f g m ∧ C.PriceRow i.val f g m a := by
    obtain ⟨S,hs⟩ := i
    obtain ⟨ht,hw,hB⟩ := mem_filter.mp hs
    obtain ⟨x,y,z,rfl,D⟩ := hw.ordered h
    have hd := tri_distinct ht
    have hn : s(x,y) ≠ s(y,z) := by rw [ne_eq,Sym2.eq_iff]; grind only
    have hl : C.basicSize s(x,y) = 0 := by
      rcases hB _ (by simp [book_sides]) _ (by simp [book_sides]) hn with he|he
      · exact card_eq_zero.mpr he
      exact Nat.eq_zero_of_le_zero (D.long.trans (card_eq_zero.mpr he).le)
    exact D.price_row h hi hl
  choose f g m a A E using H
  exact ⟨f,g,m,a,A,E⟩

namespace WeakBatch
variable {K : C.BlockKit} (A : WeakBatch K) (R : C.Register) (π : Order V)

include h

theorem union_card (c : V → Bool) :
    (A.heads π c ∪ R.edges true c).card = (A.heads π c).card + (R.edges true c).card := by
  apply card_union_of_disjoint
  refine disjoint_left.mpr fun e he he' => ?_
  obtain ⟨n,_,hp⟩ := mem_biUnion.mp he
  obtain ⟨i,hi,hf⟩ := mem_biUnion.mp (R.subset true c he')
  obtain ⟨hi,hc⟩ := mem_filter.mp hi
  have eq := h.feasible.owner (A.single _ n.property)
    (mem_sdiff.mp (mem_filter.mp (C.ordinary hi)).1).1
    (show e ∈ support {n.val} by simpa using (A.rule n).sub π c hp) (fixed_subset _ hf)
  rw [← eq] at hc
  simp at hc

theorem heads_with_register :
    Cut.IntegerBill 19 (packingNumber G)
      (fun x => ((A.heads π (Cut.color x) ∪ R.edges true (Cut.color x)).card : ℝ)) := by
  have hc : A.sites.card + C.release.card ≤ packingNumber G := by
    have hsub : allSingles A.sites ∪ C.release ⊆ F := by
      intro i hi
      rcases mem_union.mp hi with hh|hh
      · obtain ⟨_,ht,rfl⟩ := mem_image.mp hh
        exact A.single _ ht
      exact (mem_sdiff.mp (mem_filter.mp (C.ordinary hh)).1).1
    have hd : Disjoint (allSingles A.sites) C.release := by
      refine disjoint_left.mpr fun i hi hj => ?_
      obtain ⟨_,_,rfl⟩ := mem_image.mp hi
      have := (mem_filter.mp (C.ordinary hj)).2
      simp at this
    have h₁ := (card_le_card hsub).trans (h.feasible.card_le_nu (triangles_triple G))
    rwa [card_union_of_disjoint hd,allSingles,card_image_of_injective _ singleton_injective] at h₁
  have hh := Cut.IntegerBill.sum_cards univ (fun i => (A.rule i).heads π)
    (fun i _ => (show Cut.Reads 9 ((A.rule i).heads π) from (A.rule i).bits π).map Finset.card)
  have hj := hh.add (R.heads_integer h.feasible)
  simp only [card_univ,Fintype.card_coe] at hj
  simp only [A.union_card h R π,A.heads_card h π,Nat.cast_add,Nat.cast_sum]
  exact hj.relax le_rfl (by exact_mod_cast hc)

end WeakBatch

namespace ScarceTable
variable (Y : C.ScarceTable) {D : Finset (Finset (Sym2 V))} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (pre : Finset (Finset (Sym2 V)))
    (I : C.RegularIndex) (P : I.Plans)
    (hd : ∀ T ∈ D, ∀ z, T ≠ I.single z)
    (Q : C.scarceSites → Finset (Sym2 V))

def obligation (i : C.scarceSites) :=
  (Y.rate i).demand C i.val (Q i) (Y.first i) (L.bids M pre I P i.val (Y.first i) (Y.second i))

def funding (i : C.scarceSites) :=
  (ScarceRate.incoming (Q i).card (Y.rate i) : ℝ) -
    (if (Y.rate i).sends (Q i).card then L.remittance h M pre I P i.val (Y.first i) else 0)

include h hi hd

/-- Deploy a single joint register on all scarce sites. All outside
requests are met on heads, as are the additional duties in the table.
On tails every nondispensable incidence is protected. -/
theorem deploy (K : C.BlockKit) (hQ : ∀ i, Q i ⊆ C.basicKeys (Y.first i)) :
    ∃ (H : Purchase V) (T : C.TailRule),
      (∀ π, Cut.IntegerBill 19 (packingNumber G) (fun x => ((H π (Cut.color x)).card : ℝ))) ∧
      (∀ i : C.scarceSites, ∀ π σ c W e k, C.Incidence i.val W e k →
        (e = Y.first i → C.BasicKey e k → Y.obligation L M pre I P Q i π W k) →
        ¬ K.secured true σ c W → ¬ Disjoint W (H π c)) ∧
      (∀ i : C.scarceSites, ∀ σ c W e k, C.Incidence i.val W e k →
        ¬ C.Dispensable i.val W → ¬ K.secured false σ c W → ¬ Disjoint W (T c σ)) ∧
      ((72 * (𝔼 π, 𝔼 c, ((H π c).card : ℚ)) + 44 * (𝔼 c, 𝔼 σ, ((T c σ).card : ℚ)) : ℚ) : ℝ)
        ≤ 86 * C.scarceSites.card + 14 * C.release.card + ∑ i, Y.funding h L M pre I P Q i := by
  choose q H hq using fun i => L.offer h hi M pre I P hd (Y.face i) (Y.row i) K (hQ i)
  let A : WeakBatch K := ⟨C.scarceSites,fun _ hs => (mem_filter.mp hs).2.1.1,Y.first,
    Y.obligation L M pre I P Q,q,fun i => Classical.choice (H i).rule⟩
  obtain ⟨R,hL,hb⟩ := A.stand_alone h
  refine ⟨fun π c => A.heads π c ∪ R.edges true c,A.tails,
    fun π => A.heads_with_register h R π,?_,?_,?_⟩
  · intro i π σ c W e k J hu hn
    exact A.head_hit π c σ R hL h.feasible i J hu hn
  · intro i σ c W e k J hu hn
    exact A.tail_hit c σ i J hu hn
  have he : ((72 * (𝔼 π, 𝔼 c, ((A.heads π c ∪ R.edges true c).card : ℚ)) +
      44 * (𝔼 c, 𝔼 σ, ((A.tails c σ).card : ℚ)))) ≤ A.outlay + R.outlay := by
    simp only [WeakBatch.outlay,Register.outlay,A.union_card h R,Nat.cast_add,expect_add_distrib,
      Fintype.expect_const]
    have hn : 0 ≤ (𝔼 c, ((R.edges false c).card : ℚ)) := expect_nonneg fun _ _ => by positivity
    linarith only [hn]
  have hf : (∑ i, (q i : ℝ)) ≤
      86 * C.scarceSites.card + ∑ i, Y.funding h L M pre I P Q i := by
    have hr := sum_le_sum (s := univ) fun i _ => (show (q i : ℝ) ≤
      86 + Y.funding h L M pre I P Q i by unfold funding; linarith only [hq i])
    simpa only [sum_add_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,
      mul_comm _ (86 : ℝ)] using hr
  have hh := (Rat.cast_le (K := ℝ)).mpr (he.trans hb)
  change (((_ : ℚ) : ℝ)) ≤ ((∑ i, q i) + 14 * (C.release.card : ℚ) : ℚ) at hh
  refine le_trans hh ?_
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_sum]
  linarith only [hf]

end ScarceTable


end
end Tuza.ColorPlan

