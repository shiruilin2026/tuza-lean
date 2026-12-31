import Tuza.Extend19Boundary

/-! # Necessary size of the exterior obstruction

In quarter units the worst-case transfer deficit for a selected
hard site is seven. The residual uses the existing local fallback
charges. No discount on the other clients is lost.
-/
namespace Tuza
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F B O J : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {e f r : Sym2 V} {T E P : Edges V} {c : V → Bool}


open Components
namespace NormalBlocks
variable (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
   (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
   (K : C.BlockKit) {σ : C.B → Fin 3}
include N hb

variable (X : C.RegularIndex) (hi : C.DistinctInputs)
    (hr : C.release.card = (supplement G O).card)
include hm hi hr



variable [Nonempty V]


variable (all : Bool)



theorem exterior_balance19 :
    640 * coveringNumber G + 512 * deficit (triangles G) + jointCreditGZD19 O B X +
      4 * (X.extOutside19 X.paidGZD19 all).card ≤
    1568 * packingNumber G + X.unitsAfter21 (X.paidExt19 all) +
      7 * (X.extHard19 X.paidGZD19 all).card := by
  have hh := N.exterior19_count hb hm X hi hr all
  rw [ext_credit_eq19,debtExt19] at hh
  have := X.ext_hard_count19 all
  omega

theorem exterior_required19 (h : ¬ Bound49 G) :
    32 + 512 * deficit (triangles G) + jointCreditGZD19 O B X +
      4 * (X.extOutside19 X.paidGZD19 all).card ≤
    X.unitsAfter21 (X.paidExt19 all) + 7 * (X.extHard19 X.paidGZD19 all).card := by
  have := N.exterior_balance19 hb hm X hi hr all
  unfold Bound49 at h
  omega

theorem exterior_witness19 (h : ¬ Bound49 G) :
    (∃ i ∈ X.openClaims (X.paidExt19 true), X.ExteriorObstacle19 i) ∨
    (5 ≤ (X.extHard19 X.paidGZD19 true).card ∧
      32 + 512 * deficit (triangles G) + jointCreditGZD19 O B X +
        4 * (X.extOutside19 X.paidGZD19 true).card ≤
      7 * (X.extHard19 X.paidGZD19 true).card) := by
  by_cases hx : (X.openClaims (X.paidExt19 true)).Nonempty
  · obtain ⟨i,hu⟩ := hx
    exact .inl ⟨i,hu,X.exterior_obstacle19 N.optimal hi hu⟩
  have hz : X.unitsAfter21 (X.paidExt19 true) = 0 := by
    simp [ColorPlan.RegularIndex.unitsAfter21,not_nonempty_iff_eq_empty.mp hx]
  have := N.exterior_required19 hb hm X hi hr true h
  right
  omega

theorem exterior_small19 (hex : X.openClaims (X.paidExt19 true) = ∅)
    (hn : (X.extHard19 X.paidGZD19 true).card ≤ 4) : Bound49 G := by
  by_contra h
  rcases N.exterior_witness19 hb hm X hi hr h with ⟨i,hu,_⟩|hh
  · exact notMem_empty i (hex ▸ hu)
  omega

theorem exterior_absorbed19
    (hp : X.unitsAfter21 (X.paidExt19 all) + 7 * (X.extHard19 X.paidGZD19 all).card ≤
      jointCreditGZD19 O B X + 4 * (X.extOutside19 X.paidGZD19 all).card) :
    PaperBills G (B ∪ O) 0 := by
  apply N.exterior19_funded hb hm X hi hr all
  rw [ext_credit_eq19,debtExt19]
  have := X.ext_hard_count19 all
  omega

end NormalBlocks
end
end Tuza

