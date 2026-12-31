import Tuza.SharedEstimate

/-! # Sharing an activated contact by a prearranged commitment at either endpoint -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable {d p q l m a : Sym2 V}

abbrev Contract (C : ColorPlan G F) :=
  Fin (singleCount F) → JointDraw V → Draw (ContactIndex V) → Bool → (V → Bool) → Edges V → Prop

variable (M : Contract C)


def Sponsored (w : JointDraw V) (s : Draw (ContactIndex V)) (b : Bool) (c : V → Bool) (T : Edges V) :=
  ∃ i ∈ X.outsiders D, M i w s b c T

def ContractDraw (i : Fin (singleCount F)) (w : JointDraw V)
    (R : C.TicketSite (X.entry i)) (Q : X.Orders) (A : Draw (ContactIndex V) → C.MarkBuy) : Prop :=
  (∀ b σ c s T, M i w s b c T → ¬K.secured b σ c T → ¬Disjoint T (A s b σ c)) ∧
  ∀ b σ c s T e k, C.Incidence (X.entry i) T e k →
    ¬C.Dispensable (X.entry i) T → ¬K.secured b σ c T → Disjoint T (A s b σ c) →
    X.Sponsored D M w s b c T ∨ C.BasicClaim b T ∨ R.Due T b c ∨
      (X.fulfills i T Q b ∧ (¬X.ToRegular i T → X.AdjacentSite i T X.outsideSites ∧
        if X.Near D i T then b = false ∨ ¬ X.Delegates D (L w) i T else X.grants i T b s))

def ContractClaim (i : Fin (singleCount F)) (p : ℝ) : Prop :=
  ∃ (R : C.TicketSite (X.entry i)) (Q : JointDraw V → X.Orders)
    (A : JointDraw V → Draw (ContactIndex V) → C.MarkBuy),
    (𝔼 w, X.ClaimCost P Q A w) + R.fee ≤ p ∧
      (∀ w, X.ContractDraw K D L M i w R (Q w) (A w)) ∧
      (∀ j, (R.request j).role ≠ .both ∧ (R.request j).paired = false)

theorem contract_free {p : ℝ} (H : X.MarkClaim K P D L i p)
    (hM : ∀ w s b c T, ¬ M i w s b c T) : X.ContractClaim K P D L M i p := by
  obtain ⟨R,Q,A,hq,hA,hR⟩ := H
  exact ⟨R,Q,A,hq,fun w => ⟨fun b _ c s T hh => False.elim (hM w s b c T hh),
    fun b σ c s T e k I hd hn hh => .inr (hA w b σ c s T e k I hd hn hh)⟩,hR⟩

theorem contracts_joint (q : Fin (singleCount F) → ℝ)
    (H : ∀ i ∈ X.outsiders D, X.ContractClaim K P D L M i (q i)) :
    X.JointClaims P K D L (∑ i ∈ X.outsiders D, q i) := by
  let : ∀ i, Nonempty (C.TicketSite (X.entry i)) :=
    fun i => ⟨TicketSite.nil C (X.entry_single i)⟩
  let : Nonempty X.Orders := ⟨X.noRequests⟩
  unfold ContractClaim at H
  choose! R Q A hp ha hf using H
  refine ⟨R,Q,A,hf,?_,?_⟩
  · rw [← sum_add_distrib]
    exact sum_le_sum hp
  intro i hi w b σ c s T e k I hd hn hh
  have away (j) (hj : j ∈ X.outsiders D) : Disjoint T (A j w s b σ c) :=
    hh.mono_right (subset_biUnion_of_mem
      (fun j : X.outsiders D => A j w s b σ c) (mem_univ ⟨j,hj⟩))
  rcases (ha i hi w).2 b σ c s T e k I hd hn (away i hi) with ⟨j,hj,hj'⟩|hgood
  · exact False.elim ((ha j hj w).1 b σ c s T hj' hn (away j hj))
  exact hgood

end
end Tuza.ColorPlan.RegularIndex

