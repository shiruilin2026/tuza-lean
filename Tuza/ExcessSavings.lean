import Tuza.FullLocalGain

/-! # The analytic corrections with a signed error in the comparison -/
namespace Tuza
open Finset Components
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {J : PageGroup (Sym2 V)}


variable {F B O : GroupFamily (Sym2 V)} {z : ℝ}

theorem PaperBills.with_excess (h : IsOptimal (triangles G) F) (H : PaperBills G F z) :
    20 * (coveringNumber G : ℝ) + 16 * (deficit (triangles G) : ℝ) +
      max (459/50 * eta 21 * Real.sqrt (packingNumber G))
        (27/25 * spreadConstant 21 11 * supportRadius G F) ≤ 49 * (packingNumber G : ℝ) + z/8 := by
  obtain ⟨D,U,hl,_,ht⟩ := H
  have hroot : (coveringNumber G : ℝ) + 51/50 * (eta 21 * Real.sqrt (packingNumber G)) ≤
      meanBill (a := 0) (U true) :=
    le_expect univ_nonempty fun i _ => (hl i).full_local_root h
  have hgain : (coveringNumber G : ℝ) + 27/25 * (Spread.rate 21 11 * supportRadius G F) ≤ meanBill (a := 0) (U true) :=
    le_expect univ_nonempty fun i _ => (hl i).full_local_spread h
  have hd : (coveringNumber G : ℝ) ≤ D.bill := D.lower
  have hy : (coveringNumber G : ℝ) ≤ meanBill (a := 0) (U false) := meanBill_lower _
  rw [←max_add_add_left]
  refine max_le (by linarith only [hroot,hd,hy,ht]) ?_
  unfold spreadConstant
  linarith only [hgain,hd,hy,ht]

/-- A positive excess can be absorbed in the square-root estimate. -/
theorem PaperBills.absorb_root (h : IsOptimal (triangles G) F) (H : PaperBills G F z)
    (hz : z ≤ 36/25 * eta 21 * Real.sqrt (packingNumber G)) :
    20 * (coveringNumber G : ℝ) ≤ 49 * (packingNumber G : ℝ) -
      16 * (deficit (triangles G) : ℝ) - 9 * eta 21 * Real.sqrt (packingNumber G) := by
  have hb := H.with_excess h
  rw [←max_add_add_left] at hb
  linarith only [(max_le_iff.mp hb).1,hz]

theorem PaperBills.absorb (h : IsOptimal (triangles G) F) (H : PaperBills G F z)
    (hz : z ≤ 36/25 * bonus G F 21 11) :
    20 * (coveringNumber G : ℝ) + 16 * (deficit (triangles G) : ℝ) +
      max (9 * eta 21 * Real.sqrt (packingNumber G))
        (spreadConstant 21 11 * supportRadius G F) ≤ 49 * (packingNumber G : ℝ) := by
  obtain ⟨D,U,hl,_,ht⟩ := H
  have hg : (coveringNumber G : ℝ) + 51/50 * bonus G F 21 11 ≤ meanBill (a := 0) (U true) :=
    le_expect univ_nonempty fun i _ => (hl i).full_local_gain h
  have hb : 9 * bonus G F 21 11 = max (9 * eta 21 * Real.sqrt (packingNumber G))
      (spreadConstant 21 11 * supportRadius G F) := by
    unfold bonus spreadConstant
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 9),← mul_assoc,← mul_assoc]
  rw [← hb]
  have hd : (coveringNumber G : ℝ) ≤ D.bill := D.lower
  have hy : (coveringNumber G : ℝ) ≤ meanBill (a := 0) (U false) := meanBill_lower _
  linarith only [ht,hg,hd,hy,hz]

theorem NormalBlocks.anchor_region_savings [Nonempty V] (N : NormalBlocks G O B) :
    20 * (coveringNumber G : ℝ) + 16 * (deficit (triangles G) : ℝ) +
      max (459/50 * eta 21 * Real.sqrt (packingNumber G))
        (27/25 * spreadConstant 21 11 * supportRadius G (B ∪ O)) ≤
          49 * (packingNumber G : ℝ) + 15/4 * nu (anchorRegion G) := by
  linarith only [N.region_bills.with_excess N.optimal]

theorem sparse_anchor_root (ha : 30 * (nu (anchorRegion G) : ℝ) ≤
    36/25 * eta 21 * Real.sqrt (packingNumber G)) :
    20 * (coveringNumber G : ℝ) ≤ 49 * (packingNumber G : ℝ) -
      16 * (deficit (triangles G) : ℝ) - 9 * eta 21 * Real.sqrt (packingNumber G) := by
  by_cases hn : (triangles G).Nonempty
  · obtain ⟨T,ht⟩ := hn
    obtain ⟨v,_⟩ := (mem_triangles G).mp ht
    let _ : Nonempty V := ⟨v⟩
    obtain ⟨F,h⟩ := exists_optimal (triangles G)
    obtain ⟨O,B,N,_⟩ := h.normalized inferInstance
    exact N.region_bills.absorb_root N.optimal ha
  apply no_anchor_root
  rintro _ _ ⟨_,_,_,_,_,T,ht,_⟩
  exact hn ⟨T,ht⟩

end
end Tuza
