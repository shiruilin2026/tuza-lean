import Tuza.Late21Estimate

/-! # The remaining graph cases after the two-recipient G installation -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T U W : Edges V} {e f r k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

namespace RegularIndex
variable (X : C.RegularIndex) {i : Fin (singleCount F)}

include h hi in
theorem reduce21 (hu : i ∈ X.residual21) :
    C.ShortObstacle (X.entry i) ∨
    (∃ e f g r t, C.TripleOne (X.entry i) e f g r t ∧ C.BaseKey f t ∧ (C.baseTriangles e).Nonempty ∧
      ∃ T p, T ∉ C.scarceSites ∧ (C.PriorityJoin (X.entry i) T f p r ∨ C.PriorityJoin (X.entry i) T g p r)) ∨
    (∃ e f g r t, C.ShortDuo (X.entry i) e f g r t) ∨
    (∃ e f g k p d t, C.ThirdGrowth (X.entry i) e f g k ∧ C.SideBase (X.entry i) e g p d t ∧
      t ∉ extended G F ∧ C.fullTriangles g = {{g,p,t}}) ∨
    (∃ u v x, X.entry i = tri u v x ∧ C.MultipleLengths u v x ∧ C.fullTriangles s(u,v) = ∅) ∨
    ∃ e f g k p, C.ThirdGrowth (X.entry i) e f g k ∧ C.fullTriangles g = ∅ ∧
      (C.baseTriangles f).card ≤ 1 ∧ C.Primary f p k ∧
      (C.OrdinarySpoke p ∨ ∃ U, C.PriorityJoin (X.entry i) U f p k ∧
       (U ∉ C.scarceSites ∨ ∃ q d t, C.SideBase (X.entry i) e f q d t ∧ t ∉ extended G F ∧
         C.PrimeRule (X.entry i) {f,p,k} {f,q,t} e f f)) := by
  obtain ⟨h19,hn⟩ := X.mem_residual21.mp hu
  refine (X.reduce19 h hi h19).imp_right fun ha => ha.imp_left ?_
  rintro ⟨e,f,g,r,t,A,J,hx⟩
  exact ⟨e,f,g,r,t,A,J,hx,(A.destinations h J hx).resolve_left hn⟩

end RegularIndex

end
end Tuza.ColorPlan


namespace Tuza.NormalBlocks
open Finset Components
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {O B : GroupFamily (Sym2 V)} (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
    (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
    (hi : C.DistinctInputs) (X : C.RegularIndex)
    (hr : C.release.card = (supplement G O).card)
include N hb hm hi hr


/-- A sufficient test using only integer counts of the remaining sites. -/
theorem count_criterion21 (hs :
    120 * X.residual21.card ≤ X.sites.card + 24 * X.moveSites.card + 6 * X.fanMembers.card +
      16 * X.zSites19.card + 42 * X.dSites19.card + 18 * X.gSites21.card) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  refine N.criterion21 hb hm hi X hr ?_
  have hs' := (Nat.cast_le (α := ℝ)).mpr hs
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hs'
  have hpos : 0 ≤ bonus G (B ∪ O) 21 11 :=
    le_trans (mul_nonneg (eta_pos _).le (Real.sqrt_nonneg _)) (le_max_left _ _)
  rw [X.cardD19,X.cardZ19,X.cardG21]
  linarith only [hs',hpos,X.gap21_bounds.2.2]

theorem no_residual21 (hs : X.residual21 = ∅) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  apply N.count_criterion21 hb hm hi X hr
  simp [hs]

end
end Tuza.NormalBlocks

