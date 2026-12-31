import Tuza.ReceiptRegion

/-! # Retaining a strict saving on every triangle component -/
namespace Tuza
open Finset Components
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {J : PageGroup (Sym2 V)}


theorem wide_region_strict (hp : 0 < packingNumber G) :
    320 * coveringNumber G + 256 * deficit (triangles G) + 1 ≤
      784 * packingNumber G + 31 * nu (anchorRegion G) + 29 * nu (wideRegion G) := by
  have hn : (triangles G).Nonempty := by
    by_contra hh
    have h0 : IsCover (triangles G) ∅ := fun t h => False.elim (hh ⟨t,h⟩)
    have hc : coveringNumber G ≤ 0 := h0.tau_le
    exact hp.not_ge ((elementary_bounds G).1.trans hc)
  obtain ⟨T,ht⟩ := hn
  obtain ⟨v,_⟩ := (mem_triangles G).mp ht
  let _ : Nonempty V := ⟨v⟩
  obtain ⟨F,h⟩ := exists_optimal (triangles G)
  obtain ⟨O,B,N,_⟩ := h.normalized inferInstance
  have hs := N.wide_bills.with_excess N.optimal
  rw [←max_add_add_left] at hs
  have hpos : 0 < 459/50 * eta 21 * Real.sqrt (packingNumber G) := by
    unfold eta
    positivity
  have hlt : 320 * (coveringNumber G : ℝ) + 256 * (deficit (triangles G) : ℝ) <
      784 * (packingNumber G : ℝ) + 31 * nu (anchorRegion G) + 29 * nu (wideRegion G) := by
    linarith only [(max_le_iff.mp hs).1,hpos]
  exact Nat.succ_le_of_lt (by exact_mod_cast hlt)

theorem component_wide_sub (hj : J ∈ parts (triangles G)) :
    wideRegion (graphOf J) ⊆ wideRegion G := by
  have d := decomposition (triangles G)
  have hs : triangles (graphOf J) ⊆ triangles G := by rw [d.recover hj]; exact d.subset hj
  intro S hS
  obtain ⟨ha,hw⟩ := mem_filter.mp hS
  refine mem_filter.mpr ⟨component_anchor_sub hj ha,hw.trans_le (card_le_card ?_)⟩
  intro v hv
  obtain ⟨hu,T,ht,he,hf⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hu,T,hs ht,he,hf⟩

theorem wide_packing_sum (G : SimpleGraph V) :
    ∑ J ∈ parts (triangles G), nu (wideRegion (graphOf J)) ≤ nu (wideRegion G) := by
  let R := fun I : PageGroup (Sym2 V) => wideRegion (graphOf I)
  have d := decomposition (triangles G)
  have sub (I) (hi : I ∈ parts (triangles G)) : R I ⊆ I := by
    unfold R wideRegion anchorRegion
    rw [d.recover hi]
    exact (filter_subset _ _).trans (filter_subset _ _)
  have aux (D : GroupFamily (Sym2 V)) (hd : D ⊆ parts (triangles G)) :
      nu (D.biUnion R) = ∑ I ∈ D, nu (R I) := by
    induction D using Finset.induction_on with
    | empty =>
      rw [biUnion_empty,sum_empty]
      obtain ⟨P,hp,hc⟩ := exists_packing (∅ : PageGroup (Sym2 V))
      rw [←hc,subset_empty.mp hp.1,card_empty]
    | @insert I D hi ih =>
      obtain ⟨hic,hd'⟩ := insert_subset_iff.mp hd
      have hdis : Disjoint (support (R I)) (support (D.biUnion R)) := by
        refine disjoint_left.mpr fun e he he' => ?_
        obtain ⟨u,hu,heu⟩ := mem_biUnion.mp he
        obtain ⟨t,ht,het⟩ := mem_biUnion.mp he'
        obtain ⟨J,hj,ht⟩ := mem_biUnion.mp ht
        exact disjoint_left.mp (d.disjoint hic (hd' hj) (fun hh => hi (hh.symm ▸ hj)))
          (subset_support (sub I hic hu) heu) (subset_support (sub J (hd' hj) ht) het)
      have htri : TripleSystem (R I) := fun t ht => d.triple (triangles_triple G) hic _ (sub I hic ht)
      rw [biUnion_insert,nu_union htri hdis,ih hd',sum_insert hi]
  rw [←aux _ (Subset.refl _)]
  obtain ⟨P,hP,hc⟩ := exists_packing ((parts (triangles G)).biUnion R)
  have ha : IsPacking (wideRegion G) P :=
    ⟨hP.1.trans (biUnion_subset.mpr fun _ hj => component_wide_sub hj),hP.2⟩
  exact hc.ge.trans ha.card_le


theorem wide_region_components (G : SimpleGraph V) :
    320 * coveringNumber G + 256 * deficit (triangles G) + kappa G ≤
      784 * packingNumber G + 31 * nu (anchorRegion G) + 29 * nu (wideRegion G) := by
  have d := decomposition (triangles G)
  have hs (I) (hi : I ∈ parts (triangles G)) :
      320 * tau I + 256 * deficit I + 1 ≤ 784 * nu I + 31 * nu (anchorRegion (graphOf I)) + 29 * nu (wideRegion (graphOf I)) := by
    obtain ⟨t,ht⟩ := d.nonempty I hi
    have hp : IsPacking I {t} := by simp [IsPacking,ht]
    have hn : 0 < packingNumber (graphOf I) := by
      rw [packingNumber,d.recover hi]
      exact (show 1 ≤ nu I by simpa using hp.card_le)
    simpa only [coveringNumber,packingNumber,d.recover hi] using wide_region_strict hn
  have ht := sum_le_sum hs
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul,mul_one] at ht
  rw [coveringNumber,packingNumber,kappa,d.tau_sum (triangles_triple G),
    d.nu_sum (triangles_triple G),d.deficit_sum (triangles_triple G)]
  exact ht.trans (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (anchor_packing_sum G)))
    (Nat.mul_le_mul_left _ (wide_packing_sum G)))

theorem wide_component_criterion (h : 31 * nu (anchorRegion G) + 29 * nu (wideRegion G) ≤
    256 * deficit (triangles G) + kappa G + 15) : Bound49 G := by
  have := wide_region_components G
  unfold Bound49
  omega

theorem Critical49.strict_wide_count (h : Critical49 G) :
    17 + 256 * deficit (triangles G) ≤ 31 * nu (anchorRegion G) + 29 * nu (wideRegion G) := by
  have := h.bad
  have := wide_region_strict (G := G) (by have := h.large.1; omega)
  omega

end
end Tuza

