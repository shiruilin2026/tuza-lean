import Tuza.Draft21Link
import Tuza.Draft20Remaining
import Tuza.Draft23Uniform

/-! # §§21–23. Direct payment for the two-singleton rows

When no payment is still owed at the priority team, the actual §21
lists suffice. In particular no hypothesis on the values of the costs,
or on the final balance, is needed in this case. -/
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


include h hi in
theorem payments21 (A : X.DraftFamily K (late X)) (ha : teamReady X K L A) :
    Payments X K P L (opposite21 X K A h hi) 21 3 := by
  obtain ⟨N,hN,Q,Y,u,hl,hp,hc⟩ := (A.ordinary h hi).bills h hi P (late_outside X)
  refine ⟨N,hN,fun _ => Y,fun _ => u,fun _ _ => Q,?_,?_,?_⟩
  · intro _ s
    have hn := card_le_univ (late X)
    rw [Fintype.card_fin] at hn
    have he : (late X).card ≤ packingNumber G := hn.trans
      ((show singleCount F ≤ F.card from Nat.sub_le _ _).trans
        (h.feasible.card_le_nu (triangles_triple G)))
    exact (hl s).relax le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) (by norm_num))
  · intro w s b σ c j hj T e k I hd hn hy
    rcases hc ⟨j,hj⟩ b σ c s T e k I (due_key X L _ I hd) hn hy with
      hq|hr|⟨rfl,ht,hg,hr⟩
    · exact .inl hq
    · exact .inr hr
    exact (hg (assigned21 X h hi K L A ha I hd ht hr)).elim
  simpa only [fees,expect_add_distrib,Fintype.expect_const] using hp

include h hi in
theorem paid21 [Nonempty V] (A : X.DraftFamily K (late X)) (ha : teamReady X K L A) :
    ∃ B : X.Balanced K P, Cut.IntegerBill 21 (12 * packingNumber G)
      (fun x => B.rule.count true (Cut.color x)) := by
  have ht := direct X h hi K P L (opposite21 X K A h hi) (long21 X h hi K A)
    (payments21 X h hi K P L A ha)
  norm_num at ht
  exact ht

include h hi in
theorem no_late [Nonempty V] (hl : late X = ∅) :
    ∃ B : X.Balanced K P, Cut.IntegerBill 19 (9 * packingNumber G)
      (fun x => B.rule.count true (Cut.color x)) := by
  obtain ⟨L⟩ := labels X
  have hp : Payments X K P L (fun i T => splitRule (X.splitSide i) T) 0 0 := by
    refine ⟨fun i => TicketSite.nil C (X.entry_single i),?_,fun _ _ _ _ _ => ∅,
      fun _ _ _ _ _ => 0,fun _ _ => X.noRequests,?_,?_,?_⟩
    · intro i hi
      simp [hl] at hi
    · intro w s
      refine ⟨by simp,fun _ => ?_⟩
      rw [zero_mul]
      exact Cut.IntegerBill.zero _ _
    · intro w s b σ c i hi
      simp [hl] at hi
    simp [fees,hl,tallyWeight,X.no_orders]
  have ht := direct X h hi K P L _ (enough X _) hp
  norm_num at ht
  exact ht

/-- For this class only the pattern of contacts is assumed. No purchase
functions, orders, cost bounds or numerical slack are supplied. -/
def internalPairs :=
  late X ⊆ Draft21.sites X ∧
    ∀ i ∈ late X, ∀ T e k, C.Incidence (X.entry i) T e k → OpenTriad G F T →
      ¬ X.Near X.mainGroup i T

include h hi in
theorem covered_pairs [Nonempty V] (H : internalPairs X) :
    ∃ B : X.Balanced K P, Cut.IntegerBill 21 (12 * packingNumber G)
      (fun x => B.rule.count true (Cut.color x)) := by
  obtain ⟨L⟩ := labels X
  obtain ⟨D⟩ := Draft21.make h hi X K
  let A : X.DraftFamily K (late X) := ⟨fun i => D.row ⟨i,H.1 i.property⟩⟩
  apply paid21 X h hi K P L A
  intro i T ht hn
  obtain ⟨e,k,I⟩ := A.incidence h hi ht
  obtain ⟨_,_,p,r,J,rfl,_⟩ := ((A.row i).duties T ht).side
  exact (H.2 i i.property _ _ _ I ⟨r,by simp,J.outer⟩ hn).elim

end Draft14
end
end Tuza.ColorPlan.RegularIndex
