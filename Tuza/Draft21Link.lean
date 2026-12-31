import Tuza.Draft22Direct
import Tuza.Draft21Bills
import Tuza.Draft21M

/-! # §§14, 20–21. Settling short pairs with no outstanding team request

The long M rule uses the actual opposite heads event. The contact
draw can therefore be biased, and need not be an independent fair
choice. Regular charges and all internal short-pair gates are paid. -/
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


theorem late_outside : late X ⊆ X.outsideSites :=
  fun _ hm => X.further_outside (mem_filter.mp (late_out X hm)).1

theorem apart (hm : i ∈ early X) : i ∉ late X :=
  fun hh => (mem_sdiff.mp (mem_sdiff.mp hh).1).2 (mem_sdiff.mp hm).1

theorem due_key (U : Supply F) {w s b}
    (I : C.Incidence (X.entry i) T e k) (hh : due X L U w s i T b) :
    ¬C.Dispensable (X.entry i) T ∨ k ∉ extended G F := by
  rcases hh with (⟨_,_,hd⟩|⟨ho,_⟩)|⟨hd,_⟩
  · exact .inl hd
  · exact .inr (DraftFamily.outer_key I ho)
  exact .inl hd

variable (A : X.DraftFamily K (late X))

/-- The two specific obligations at the main team left after regular,
ordinary, and internal pair requests have been settled. -/
def teamReady : Prop :=
  ∀ i : late X, ∀ T ∈ (A.row i).requests,
    X.Near X.mainGroup i T → ¬X.FacingDisp i T ∧
      ∀ w, ¬X.Delegates X.mainGroup (X.allRule L w) i T

def opposite21 (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs) :=
  (A.ordinary h hi).supply (fun i T => splitRule (X.splitSide i) T)

include h hi in
theorem long21 : Sufficient X (early X) (opposite21 X K A h hi) := by
  apply (A.ordinary h hi).sufficient _ (enough X (early X))
  intro m hm i T ht e H hb
  exact A.M_amount h hi ht (apart X hm) H hb

include h hi in
theorem assigned21 (ha : teamReady X K L A) {i : late X} {w s}
    (I : C.Incidence (X.entry i) T e k)
    (hd : due X L (opposite21 X K A h hi) w s i T true)
    (ht : A.Boundary i T) (hr : ¬X.ToRegular i T) :
    (A.ordinary h hi).gate i T true s := by
  obtain ⟨hq,j,hj,d,p,r,J,rfl⟩ := ht
  have hn : j ≠ i.val := (ne_of_mem_of_not_mem i.property hj).symm
  have hm := X.incident_meets (partner J h.feasible)
  have ho : j ∈ X.outsideSites := mem_sdiff.mpr ⟨mem_univ _,fun hz =>
    hr ⟨⟨j,hz⟩,p,d,r,(J.common h.feasible).swap,insert_comm _ _ _⟩⟩
  rcases hd with (⟨_,hb,_⟩|⟨_,m,hme,hne,hx,ht⟩)|⟨_,hx⟩
  · exact ((ha i _ hq (X.delegate_near h _ _ hb)).2 w hb).elim
  · have heq := X.other_unique h I hm hn hx hne
    subst m
    have out : ¬X.Near X.mainGroup j {d,p,r} := by
      rintro ⟨l,hl,hl',hmt⟩
      have he := X.other_unique h (partner J h.feasible) hmt hl (X.incident_meets I) hn.symm
      exact (mem_sdiff.mp i.property).2 ((in_team X).mpr (he ▸ hl'))
    have hu := (ht.resolve_left (by decide)).2.1
    rw [supply,ite_eq_right out,opposite21,(A.ordinary h hi).supply_eq h hi hq
      (apart X hme) hm] at hu
    exact hu
  apply False.elim
  refine hx ⟨j,ho,hj,hn,?_,p,r,partner J h.feasible⟩
  intro hm' hh
  exact (ha i _ hq ⟨j,hn,(in_team X).mp hm',hm⟩).1 ⟨j,ho,hn,hm,hh⟩

end Draft14
end
end Tuza.ColorPlan.RegularIndex
