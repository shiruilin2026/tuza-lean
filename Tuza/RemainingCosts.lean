import Tuza.Extend19Boundary
import Tuza.NetCounts

/-! # The remaining sites in the joint comparison -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (Z : C.KLabels X.shortMembers)
    (E : Finset (Edges V))




def expensive := (X.unresolved E).filter fun i => 62 < X.bestUnits21 i

theorem open_cost_split :
    X.directUnitsSum E ≤ 4 * (X.simpleSites E).card + 62 * (X.unresolved E).card +
      58 * (X.expensive E).card := by
  rw [X.direct_split,add_assoc]
  apply Nat.add_le_add_left
  have hb : (∑ i ∈ X.unresolved E, (62 + if 62 < X.bestUnits21 i then 58 else 0)) =
      62 * (X.unresolved E).card + 58 * (X.expensive E).card := by
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
      mul_comm _ 62,mul_comm _ 58]
    rfl
  rw [← hb]
  refine sum_le_sum fun i _ => ?_
  have hc : X.bestUnits21 i ≤ 120 :=
    (min_le_right _ _).trans ((X.edge_le i).trans (X.fallback_cap i))
  split <;> omega

theorem expensive_structure (hu : i ∈ X.expensive E) :
    IsAnchor G (X.entry i) ∧ 18 < C.cutWidth21 (X.entry i) ∧
    9 < (C.activeContacts21 (X.entry i)).card ∧ 21 < (contactVertices G (X.entry i)).card ∧
    ¬X.ShortPaymentPair i :=
  X.best_failure21 (mem_filter.mp hu).2

include h hi in
theorem other_structure (hu : i ∈ X.unresolved E)
    (hn : ¬IsAnchor G (X.entry i)) :
    AcrossAnchor G (X.entry i) ∧ X.ShortPaymentPair i := by
  have hs := (mem_sdiff.mp hu).1
  have hc := X.claim_costly_sub (mem_sdiff.mp hs).1
  have hno : ¬ X.Plain87 i := fun hh => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨hs,hh⟩)
  refine ⟨X.detached_neighbor h hi hn hc,?_⟩
  rcases X.detached_short h hi hn (X.costly_pages_sub hc) with H|⟨_,_,_,_,_,A,hg,B,_⟩
  · rcases H with ⟨T,U,A,_⟩|⟨_,A,_⟩|⟨T,U,_,_,_,_,A,_⟩
    · exact ⟨T,U,A.rules⟩
    · exact False.elim (hno (.inl ⟨_,A⟩))
    refine ⟨T,U,_,_,A.edge,A.short,?_⟩
    intro W g k J
    rcases A.paid J with ht|hu|he
    · exact .inr (.inl ht)
    · exact .inr (.inr hu)
    exact .inl he
  exact False.elim (hno (.inr ⟨_,_,_,_,_,A,hg,
    eq_empty_of_forall_notMem (fun _ H => not_self_base h hn A.single A.second H),B⟩))

variable [Nonempty V]
include h hi in
theorem remaining_obstacle (hu : i ∈ X.unresolved (X.paidFour21 true)) :
    X.ExteriorObstacle19 i ∧ ¬X.Plain87 i ∧
      (IsAnchor G (X.entry i) ∨ (AcrossAnchor G (X.entry i) ∧ X.ShortPaymentPair i)) ∧
      ∀ e f g r t, C.TripleOne (X.entry i) e f g r t → ¬ C.BaseKey f t := by
  obtain ⟨ho,hn⟩ := mem_sdiff.mp hu
  exact ⟨X.exterior_obstacle19 h hi (X.four_open21 _ ho).1,
    fun hh => hn (mem_filter.mpr ⟨ho,hh⟩),
    or_iff_not_imp_left.mpr (X.other_structure h hi _ hu),
    fun _ _ _ _ _ A => X.unresolved_no_triple h hi _ hu A⟩

end
end Tuza.ColorPlan.RegularIndex

