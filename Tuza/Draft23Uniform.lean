import Tuza.Draft23Graph

/-! # Strict savings per triangle component and uniform constants

The optimal score, secondary group minimum, and deficit split over
the triangle components. Their integer saving uses only positivity
of the square-root term on each nonempty component. The other two
savings have the same constants on all graphs when d and L are fixed.
-/
namespace Tuza
open Finset Components Sym2
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {O B F : GroupFamily (Sym2 V)} {d : ℕ} {L z : ℝ}
namespace Draft23

/-- The term bounds can vary between the components. -/
theorem components (G : SimpleGraph V)
    (H : ∀ J ∈ parts (triangles G), ∃ F d L z, DraftResults (graphOf J) F d L z) :
    20 * coveringNumber G + 16 * deficit (triangles G) + kappa G ≤
      49 * packingNumber G := by
  obtain ⟨F,hF⟩ := exists_optimal (triangles G)
  rw [deficit_eq hF]
  refine component_saving hF ?_
  intro J hj
  obtain ⟨_,_,_,_,h⟩ := H J hj
  obtain ⟨t,ht⟩ := (decomposition (triangles G)).nonempty J hj
  have hp : IsPacking J {t} := by simp [IsPacking,ht]
  have hn : 0 < packingNumber (graphOf J) := by
    rw [packingNumber,component_triangles hj]
    exact (show 1 ≤ nu J by simpa using hp.card_le)
  simpa only [coveringNumber,packingNumber,component_triangles hj] using h.strict hn

universe u

/-- The conclusions use the same bounds for the local
correction count. They are uniform over arbitrary finite vertex types. -/
theorem uniform {d : ℕ} {L : ℝ}
    (build : ∀ (W : Type u) [DecidableEq W] [Fintype W] (G : SimpleGraph W),
      0 < packingNumber G → Draft23Build G d L) :
    ∃ c c₁ : ℝ, 0 < c ∧ 0 < c₁ ∧ c = 9 * eta (max 2 d) ∧
      c₁ = spreadConstant (max 2 d) (6+L) ∧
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
  obtain ⟨hc,hc₁,_⟩ := draft23_constants (max 2 d) (6+L)
  refine ⟨_,_,hc,hc₁,rfl,rfl,?_⟩
  intro W _ _ G
  obtain ⟨_,_,H⟩ := Draft23Build.results (build W G)
  refine ⟨H.main,H.theorem11,components G ?_,H.root,H.degree,?_⟩
  · intro J _
    obtain ⟨F,z,R⟩ := Draft23Build.results (build W (graphOf J))
    exact ⟨F,_,_,z,R⟩
  intro hn
  obtain ⟨O,B,N,C,X,hb,hm,hr,hi,R⟩ := Draft23Build.positive (build W G hn) hn
  exact ⟨O,B,N,C,X,hb,hm,hr,hi,R.spread,draft23_display X R⟩

end Draft23
end
end Tuza
