import Tuza.WeightParts

/-! # A strict, graph-only weighted estimate for all finite simple graphs -/
namespace Tuza
open Finset Components
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {J : PageGroup (Sym2 V)}


theorem weight_strict (hp : 0 < packingNumber G) :
    320 * coveringNumber G + 256 * deficit (triangles G) + 1 ≤
      784 * packingNumber G + packingWeight G := by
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
  have hs := N.packing_bills.with_excess N.optimal
  rw [←max_add_add_left] at hs
  have hpos : 0 < 459/50 * eta 21 * Real.sqrt (packingNumber G) := by
    unfold eta
    positivity
  have hlt : 320 * (coveringNumber G : ℝ) + 256 * (deficit (triangles G) : ℝ) <
      784 * (packingNumber G : ℝ) + packingWeight G := by
    linarith only [(max_le_iff.mp hs).1,hpos]
  exact Nat.succ_le_of_lt (by exact_mod_cast hlt)

theorem weight_components (G : SimpleGraph V) :
    320 * coveringNumber G + 256 * deficit (triangles G) + kappa G ≤
      784 * packingNumber G + packingWeight G := by
  have d := decomposition (triangles G)
  have hs (I) (hi : I ∈ parts (triangles G)) :
      320 * tau I + 256 * deficit I + 1 ≤ 784 * nu I + packingWeight (graphOf I) := by
    obtain ⟨t,ht⟩ := d.nonempty I hi
    have hp : IsPacking I {t} := by simp [IsPacking,ht]
    have hn : 0 < packingNumber (graphOf I) := by
      rw [packingNumber,d.recover hi]
      exact (show 1 ≤ nu I by simpa using hp.card_le)
    simpa only [coveringNumber,packingNumber,d.recover hi] using weight_strict hn
  have ht := sum_le_sum hs
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul,mul_one] at ht
  rw [coveringNumber,packingNumber,kappa,d.tau_sum (triangles_triple G),
    d.nu_sum (triangles_triple G),d.deficit_sum (triangles_triple G)]
  exact ht.trans (Nat.add_le_add le_rfl (packingWeight_sum G))

theorem weight_criterion (h : packingWeight G ≤
    256 * deficit (triangles G) + kappa G + 15) : Bound49 G := by
  have := weight_components G
  unfold Bound49
  omega


theorem weight_deficit_criterion (h : packingWeight G ≤ kappa G + 15) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  have := weight_components G
  omega

theorem weight_obstruction (h : ¬ Bound49 G) :
    256 * deficit (triangles G) + kappa G + 16 ≤ packingWeight G := by
  have := weight_components G
  unfold Bound49 at h
  omega

end
end Tuza

