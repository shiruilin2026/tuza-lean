import Tuza.DirectComparison

/-! # Triangle packing and covering

The graph statements here have no payment, coloring or certificate
hypotheses. The construction in §22 uses 21 bits per summand.
Including the fixed purchases gives a bound of 30ν summands in §23. -/

namespace Tuza
open Finset Components ColorPlan.RegularIndex.Direct22.Groups
open scoped BigOperators Classical
noncomputable section
universe u
variable {V : Type u} [DecidableEq V] [Fintype V] (G : SimpleGraph V)

namespace Manuscript

private theorem vertices (hn : 0 < packingNumber G) : Nonempty V := by
  obtain ⟨P,hP,he⟩ := exists_packing (triangles G)
  obtain ⟨T,ht⟩ := card_pos.mp (show 0 < P.card by rw [he]; exact hn)
  obtain ⟨x,_⟩ := (mem_triangles G).mp (hP.1 ht)
  exact ⟨x⟩

/-- The orders can be chosen on any normalized optimum. -/
theorem normalized {O B : GroupFamily (Sym2 V)} (N : NormalBlocks G O B)
    (hn : 0 < packingNumber G) :
    ∃ (C : ColorPlan G (B ∪ O)) (X : C.RegularIndex),
      C.B = B ∧ C.marks = B.biUnion (blockSet G) \ supplement G O ∧
      C.release.card = (supplement G O).card ∧ C.DistinctInputs ∧
      DraftResults G (B ∪ O) 21 30 (NormalBlocks.retained22 O B X) := by
  have hv := vertices G hn
  obtain ⟨S⟩ := N.sources
  obtain ⟨C,hb,hm,hs⟩ := N.coloring_for S hv
  have hr := (congrArg card hs).trans (card_image_of_injOn S.inj)
  have hi := C.distinct_of_sources N.optimal.feasible S hs
  obtain ⟨K⟩ := C.blockKit N.optimal.feasible
  obtain ⟨X⟩ := C.regularIndex N.optimal.feasible
  obtain ⟨P⟩ := X.plan_exists
  obtain ⟨A,D,U,H⟩ := rows N hn hb hm hr hi K X P
  exact ⟨C,X,hb,hm,hr,hi,N.optimal,H.combine N,N.retained22_nonneg hr X⟩

theorem positive (hn : 0 < packingNumber G) :
    ∃ O B, NormalBlocks G O B := by
  obtain ⟨F,hF⟩ := exists_optimal (triangles G)
  obtain ⟨O,B,N,_⟩ := hF.normalized (vertices G hn)
  exact ⟨O,B,N⟩

/-- Lemma 23.1, with the surplus of the two comparisons retained. -/
theorem lemma23_1 : ∃ F z, IsOptimal (triangles G) F ∧ 0 ≤ z ∧
    LocalBills23 G F 21 30 z := by
  by_cases hn : 0 < packingNumber G
  · obtain ⟨O,B,N⟩ := positive G hn
    obtain ⟨C,X,_,_,_,_,H⟩ := normalized G N hn
    exact ⟨_,_,H.optimal,H.retained,H.bills⟩
  obtain ⟨F,hF⟩ := exists_optimal (triangles G)
  have hz := DraftResults.zero hF (show packingNumber G = 0 by omega) 21 30
  exact ⟨F,0,hF,le_rfl,hz.bills⟩

theorem results : ∃ F z, DraftResults G F 21 30 z := by
  obtain ⟨F,z,H,hn,Hb⟩ := lemma23_1 G
  exact ⟨_,_,H,Hb,hn⟩

/-- Theorem 1.1, including the empty graph. -/
theorem theorem1_1 : (coveringNumber G : ℝ) ≤ 49/20 * packingNumber G := by
  obtain ⟨_,_,H⟩ := results G
  exact H.theorem11

/-- Theorem 23.3 with the same positive constant for every graph. -/
theorem theorem23_3 :
    20 * (coveringNumber G : ℝ) ≤ 49 * (packingNumber G : ℝ) -
      16 * (deficit (triangles G) : ℝ) - 9 * eta 21 * Real.sqrt (packingNumber G) := by
  obtain ⟨_,_,H⟩ := results G
  exact H.root

theorem constants : 0 < 9 * eta 21 ∧ 0 < spreadConstant 21 30 :=
  ⟨(draft23_constants 21 30).1,(draft23_constants 21 30).2.1⟩

/-- Each component containing a triangle earns a unit by integrality. -/
theorem components : 20 * coveringNumber G + 16 * deficit (triangles G) + kappa G ≤
    49 * packingNumber G := by
  apply Draft23.components
  intro J _
  obtain ⟨_,_,H⟩ := results (graphOf J)
  exact ⟨_,_,_,_,H⟩

/-- Corollary 23.5 for any normalized family, with its own r. -/
theorem corollary23_5 {O B : GroupFamily (Sym2 V)} (N : NormalBlocks G O B)
    (hn : 0 < packingNumber G) :
    20 * (coveringNumber G : ℝ) ≤ 49 * (packingNumber G : ℝ) -
      16 * (deficit (triangles G) : ℝ) - spreadConstant 21 30 * supportRadius G (B ∪ O) := by
  obtain ⟨_,_,_,_,_,_,H⟩ := normalized G N hn
  exact H.spread

theorem maximum_degree [DecidableRel G.Adj] :
    (coveringNumber G : ℝ) ≤
      (49 / 20 - spreadConstant 21 30 / (80 * G.maxDegree)) * packingNumber G := by
  obtain ⟨_,_,H⟩ := results G
  exact H.degree

/-- Uniform numerical constants, including the last display in §23. -/
theorem all_graphs :
    ∃ c c₁ : ℝ, 0 < c ∧ 0 < c₁ ∧ c = 9 * eta 21 ∧
      c₁ = spreadConstant 21 30 ∧
      ∀ (W : Type u) [DecidableEq W] [Fintype W] (G : SimpleGraph W),
        Bound49 G ∧
        (coveringNumber G : ℝ) ≤ 49/20 * packingNumber G ∧
        20 * coveringNumber G + 16 * deficit (triangles G) + kappa G ≤ 49 * packingNumber G ∧
        20 * (coveringNumber G : ℝ) ≤ 49 * (packingNumber G : ℝ) -
          16 * (deficit (triangles G) : ℝ) - c * Real.sqrt (packingNumber G) ∧
        (∀ [DecidableRel G.Adj], (coveringNumber G : ℝ) ≤
          (49 / 20 - c₁ / (80 * G.maxDegree)) * packingNumber G) ∧
        (0 < packingNumber G → ∃ O B, NormalBlocks G O B ∧
          ∃ (C : ColorPlan G (B ∪ O)) (X : C.RegularIndex),
          C.B = B ∧ C.marks = B.biUnion (blockSet G) \ supplement G O ∧
          C.release.card = (supplement G O).card ∧ C.DistinctInputs ∧
          20 * (coveringNumber G : ℝ) ≤ 49 * (packingNumber G : ℝ) -
            16 * (deficit (triangles G) : ℝ) - c₁ * supportRadius G (B ∪ O) ∧
          20 * (coveringNumber G : ℝ) ≤ 49 * (packingNumber G : ℝ) -
            16 * (deficit (triangles G) : ℝ) -
            11/2 * ((C.release.card : ℝ) + (inputless G O B).card - (supplement G (B ∪ O)).card) -
            (X.sites.card : ℝ)/32 -
            max (c * Real.sqrt (packingNumber G)) (c₁ * supportRadius G (B ∪ O))) := by
  refine ⟨_,_,constants.1,constants.2,rfl,rfl,?_⟩
  intro W _ _ H
  obtain ⟨_,_,hH⟩ := results H
  refine ⟨hH.main,theorem1_1 H,components H,theorem23_3 H,maximum_degree H,?_⟩
  intro hn
  obtain ⟨O,B,N⟩ := positive H hn
  obtain ⟨C,X,hb,hm,hr,hi,HX⟩ := normalized H N hn
  exact ⟨O,B,N,C,X,hb,hm,hr,hi,HX.spread,draft23_display X HX⟩

end Manuscript

/-- Integer form of the triangle packing and covering bound. -/
theorem tuza49 : 20 * coveringNumber G ≤ 49 * packingNumber G := by
  obtain ⟨_,_,H⟩ := Manuscript.results G
  exact H.main

end
end Tuza
