import Tuza.LocalHeadGroup
import Tuza.KeptGroup

/-! # Joining block-dependent payments and heads delegations -/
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

def TeamRoute (K : C.BlockKit) (D : Finset (Edges V)) (L : GroupLaw V)
    (A : C.MarkBuy) (Q : X.Orders) : Prop :=
  ∀ b σ c, ∀ S ∈ D, ∀ T e k, C.Incidence S T e k →
    ¬ C.Dispensable S T → ¬ K.secured b σ c T →
    Disjoint T (A b σ c) → b = true ∧
    ∃ U g t, C.PriorityJoin S U e g t ∧ T = {e, g, t} ∧ L S e g t ∧ U ∉ D ∧
      ¬C.Dispensable U T ∧ ∀ z, U = X.single z → ∀ w, e ∈ (Q w z g).active true

def LocalTeam (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : GroupLaw V) (p : ℝ) (d : ℕ) (n : ℝ) : Prop :=
  ∃ (A : C.MarkBuy) (Q : X.Orders) (u : C.MarkTally),
    C.MarkBound A u d n ∧ C.tallyWeight u + X.totalOrders P Q ≤ p ∧ X.TeamRoute K D L A Q

namespace LocalTeam
variable {X P K}

theorem plain (H : X.LocalTeam K P D L p d n) : X.Team K P D L p := by
  obtain ⟨A, Q, u, hu, hp, H⟩ := H
  exact ⟨A, Q, (add_le_add (C.tally_bound _ _ hu) le_rfl).trans hp, H⟩

theorem relax (H : X.LocalTeam K P D L p d n) (hp : p ≤ q) (hd : d ≤ a) (hn : n ≤ m) :
    X.LocalTeam K P D L q a m := by
  obtain ⟨A, Q, u, hu, hq, H⟩ := H
  exact ⟨A, Q, u, hu.relax hd hn, hq.trans hp, H⟩

end LocalTeam

theorem head_team_local (H : X.LocalHeadGroup K P D L p d n) :
    X.LocalTeam K P D L p d n := by
  obtain ⟨A, Q, u, hu, hp, ha⟩ := H
  exact ⟨A, Q, u, hu, hp, fun b σ c S hs T e k I _ => ha b σ c S hs T e k I⟩

include h

theorem union_team_local (H : X.LocalTeam K P D L p d n)
    (B : X.LocalTeam K P E M q a m)
    (cross : ∀ S U e f r, C.PriorityJoin S U e f r → L S e f r → M U f e r → False) :
    X.LocalTeam K P (D ∪ E) (fun S e f r => L S e f r ∨ M S e f r)
      (p + q) (max d a) (n + m) := by
  obtain ⟨A, Q, α, ha, hA, hD⟩ := H
  obtain ⟨B, R, β, hb, hB, hE⟩ := B
  let W := fun j : Bool => if j then Q else R
  refine ⟨_, X.combineOrders W, _, ha.union hb, ?_, ?_⟩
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
