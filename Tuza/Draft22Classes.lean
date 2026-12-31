import Tuza.Draft22Rows
import Tuza.Draft22Prime

/-! # §§17, 21, 22. A class test using only lists and adjacency

All witnesses of costs, tickets and permission gates in the conclusion
are constructed from the lists. The conditions used here are sufficient
and do not exhaust the cases of the paper. -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (K : C.BlockKit) (P : X.Plans)

namespace Draft14
open Tuza.Requests
open Tuza.Credits (Permission bit)
variable (D : Finset (Fin (singleCount F))) {i j : Fin (singleCount F)}
    {T R W Z : Edges V} {e f r k : Sym2 V}

variable (L : C.KLabels X.shortMembers)


inductive Listed (X : C.RegularIndex) (i : Fin (singleCount F)) : Prop where
  | duo : i ∈ Draft21.sites X → Listed X i
  | original {e f g r t : Sym2 V} : C.TripleOne (X.entry i) e f g r t →
      C.fullTriangles f = C.basicTriangles f → C.fullTriangles g = C.basicTriangles g →
      C.baseTriangles e = ∅ → Listed X i
  | different {e f g r p d t : Sym2 V} : C.ThirdGrowth (X.entry i) e f g r →
      C.SideBase (X.entry i) e g p d t → t ∉ extended G F → t ≠ r →
      ¬ExteriorThird22 C (X.entry i) e f g → Listed X i

include h hi in
theorem listed_row (H : Listed X i) : Nonempty (DraftRow K (X.entry i)) := by
  cases H with
  | duo hm => exact duo22 X h hi K hm
  | original A hf hg hb => exact original22 h K A hf hg hb
  | different A H ho hn hx => exact (different22 h hi K A H ho hn).resolve_right hx

def isolatedLists :=
  (∀ i ∈ late X, Listed X i) ∧
  (∀ i ∈ late X, ∀ T e k, C.Incidence (X.entry i) T e k → OpenTriad G F T →
    ¬ X.Near X.mainGroup i T)

include h hi in
theorem listed [Nonempty V] (H : isolatedLists X) :
    ∃ B : X.Balanced K P, Cut.IntegerBill 21 (12 * packingNumber G)
      (fun x => B.rule.count true (Cut.color x)) := by
  obtain ⟨L⟩ := labels X
  let A : X.DraftFamily K (late X) :=
    ⟨fun i => Classical.choice (listed_row X h hi K (H.1 i i.property))⟩
  apply paid21 X h hi K P L A
  intro i T ht hn
  obtain ⟨e,k,I⟩ := A.incidence h hi ht
  obtain ⟨_,_,p,r,J,rfl,_⟩ := ((A.row i).duties T ht).side
  exact (H.2 i i.property _ _ _ I ⟨r,by simp,J.outer⟩ hn).elim

def primeLists :=
  X.mainGroup = ∅ ∧ ∃ D' : ∀ j : late X, Draft19.Client C (X.entry j),
    partners X D' ∧ noLongM X D'

include h hi in
theorem lists [Nonempty V] (H : isolatedLists X ∨ primeLists X) :
    ∃ B : X.Balanced K P, Cut.IntegerBill 21 (12 * packingNumber G)
      (fun x => B.rule.count true (Cut.color x)) := by
  rcases H with H|⟨he,D',hs,hp⟩
  · exact listed X h hi K P H
  obtain ⟨B,hB⟩ := prime_clients X h hi K P D' he hs hp
  exact ⟨B,hB.relax le_rfl (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))⟩

theorem empty_lists (H : late X = ∅) : isolatedLists X := by
  simp [isolatedLists,H]

end Draft14
end
end Tuza.ColorPlan.RegularIndex
