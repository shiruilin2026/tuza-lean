import Tuza.LocalRegister

/-! # Joining local teams while preserving every outside ticket -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T : Edges V}
  {e f r : Sym2 V} (X : C.RegularIndex) {p q n m : ℝ} {d a : ℕ}
  {i j : Fin (singleCount F)} {U W : Finset (Fin (singleCount F))}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (P : X.Plans) (K : C.BlockKit) {D E : Finset (Edges V)} {L M : GroupLaw V}

def LocalCare (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : GroupLaw V) (Z : Claim V) (p : ℝ) (d : ℕ) (n : ℝ) : Prop :=
  ∃ (A : C.MarkBuy) (Q : X.Orders) (u : C.MarkTally),
    C.MarkBound A u d n ∧ C.tallyWeight u + X.totalOrders P Q ≤ p ∧
      Honors K A Z ∧ X.TeamRoute K D L A Q

def LocalCarePages (P : X.Plans) (K : C.BlockKit) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) (Z : Claim V) (p : ℝ) (d : ℕ) (n : ℝ) : Prop :=
  ∃ q : JointDraw V → ℝ, (𝔼 w, q w) ≤ p ∧ ∀ w, X.LocalCare K P D (L w) Z (q w) d n

variable {Z : Claim V}

include h

theorem join_care_local (H : X.LocalTeam K P D L p d n)
    (B : X.LocalCare K P E M Z q a m)
    (cross : ∀ S U e f r, C.PriorityJoin S U e f r → L S e f r → M U f e r → False) :
    X.LocalCare K P (D ∪ E) (fun S e f r => L S e f r ∨ M S e f r) Z
      (p + q) (max d a) (n + m) := by
  obtain ⟨A, Q, α, ha, hA, hD⟩ := H
  obtain ⟨B, R, β, hb, hB, hC, hE⟩ := B
  let W := fun j : Bool => if j then Q else R
  refine ⟨_, X.combineOrders W, _, ha.union hb, ?_,
    fun b σ c T hZ hu ha => hC b σ c T hZ hu (ha.mono_right subset_union_right), ?_⟩
  · rw [C.tally_add]
    unfold W
    linarith only [hA, hB, X.paired_price P Q R]
  intro b σ c S hs T e k I hdisp hn hd
  have ha := hd.mono_right subset_union_left
  have hb := hd.mono_right subset_union_right
  rcases mem_union.mp hs with hs|hs
  · obtain ⟨rfl, U, f, r, J, rfl, hL, hu, hn', hq⟩ := hD b σ c S hs T e k I hdisp hn ha
    refine ⟨rfl, U, f, r, J, rfl, .inl hL, ?_, hn',
      fun z hz w => X.combineOrders_sub W true w z f true (hq z hz w)⟩
    intro hU
    obtain ⟨_, V', g, t, J', he, hM, _⟩ := hE true σ c U ((mem_union.mp hU).resolve_left hu) _
      f r (partner J h.feasible) hn' hn hb
    obtain ⟨rfl, rfl⟩ := reverse_edges J J' he h
    exact cross _ _ _ _ _ J hL hM
  obtain ⟨rfl, U, f, r, J, rfl, hM, hu, hn', hq⟩ := hE b σ c S hs T e k I hdisp hn hb
  refine ⟨rfl, U, f, r, J, rfl, .inr hM, ?_, hn',
    fun z hz w => X.combineOrders_sub W false w z f true (hq z hz w)⟩
  intro hU
  obtain ⟨_, V', g, t, J', he, hL, _⟩ := hD true σ c U ((mem_union.mp hU).resolve_right hu) _
    f r (partner J h.feasible) hn' hn ha
  obtain ⟨rfl, rfl⟩ := reverse_edges J J' he h
  exact cross _ _ _ _ _ J.flip hL hM

end
end Tuza.ColorPlan.RegularIndex

