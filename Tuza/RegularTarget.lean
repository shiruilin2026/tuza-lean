import Tuza.IndividualOrder

/-! # Routing a designation to the unique regular end of its triangle -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (P : X.Plans) {z : X.sites} (hf : IsFeasible (triangles G) F)

/-- The recipient and the two blue edges are determined by the site and triangle. -/
def Target (i : Fin (singleCount F)) (T : Edges V) (z : X.sites) (e f r : Sym2 V) : Prop :=
  C.CommonContact (X.single z) (X.entry i) e f r ∧ T = {e,f,r}

def ToRegular (i : Fin (singleCount F)) (T : Edges V) : Prop :=
  ∃ z e f r, X.Target i T z e f r

def fulfills (i : Fin (singleCount F)) (T : Edges V) (Q : X.Orders) (b : Bool) : Prop :=
  ∀ z e f r, X.Target i T z e f r → ∀ w, f ∈ (Q w z e).active b

def designationFee (i : Fin (singleCount F)) (T : Edges V) (full : Bool) : ℚ :=
  if X.ToRegular i T then (if full then 9 else 4) else 0

theorem no_orders : X.totalOrders P X.noRequests = 0 := by
  simp [totalOrders,X.no_incoming]

include h hi

theorem targets_unique {z' : X.sites} {e' f' r' : Sym2 V}
    (A : X.Target i T z e f r) (B : X.Target i T z' e' f' r') :
    z = z' ∧ e = e' ∧ f = f' ∧ r = r' := by
  have hi' : ¬Disjoint T (X.entry i) :=
    not_disjoint_iff.mpr ⟨_,by rw [A.2]; simp,A.1.right⟩
  have hz : ¬Disjoint T (X.entry z.val) :=
    not_disjoint_iff.mpr ⟨_,by rw [A.2]; simp,A.1.left⟩
  have hz' : ¬Disjoint T (X.entry z'.val) :=
    not_disjoint_iff.mpr ⟨_,by rw [B.2]; simp,B.1.left⟩
  obtain ⟨d,k,H⟩ := at_single h.feasible (A.2.symm ▸ A.1.triad) (A.2.symm ▸ A.1.contact h.feasible)
    (X.entry_single i) hi'
  have hn : z.val ≠ i := fun he => A.1.ne (congrArg X.entry he)
  have hm : z'.val ≠ i := fun he => B.1.ne (congrArg X.entry he)
  have hh : z = z' := Subtype.ext (X.other_unique h H hz hn hz' hm)
  subst z'
  obtain ⟨_,L⟩ := (X.site z).exists_regular h hi
  exact ⟨rfl,A.1.unique h L B.1⟩

theorem designation_order (i : Fin (singleCount F)) (T : Edges V) (full : Bool) :
    ∃ Q : X.Orders, X.totalOrders P Q ≤ X.designationFee i T full ∧
      ∀ b, full = true ∨ b = true → X.fulfills i T Q b := by
  by_cases hw : X.ToRegular i T
  case neg =>
    refine ⟨X.noRequests,by simp [X.no_orders,designationFee,hw],?_⟩
    exact fun _ _ z e f r J => False.elim (hw ⟨z,e,f,r,J⟩)
  obtain ⟨z,e,f,r,A⟩ := id hw
  refine ⟨X.oneOrder h.feasible z (X.entry i) f full,?_,?_⟩
  · rw [X.one_total h hi P A.1 full,designationFee,ite_eq_left hw]
    have hp := (P.p_bounds z).2
    cases full <;> norm_num <;> linarith
  intro b hb z' e' f' r' B w
  obtain ⟨rfl,rfl,rfl,rfl⟩ := X.targets_unique h hi A B
  exact X.one_active h.feasible A.1 full w hb

end
end Tuza.ColorPlan.RegularIndex
