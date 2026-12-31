import Tuza.FineShort
import Tuza.MultipleIndependentProvider

/-! # Additional heads permissions from scarce sites and Y sites -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut

def FreeHead {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} (C : ColorPlan G F) (T : Edges V) : Prop :=
  ∃ S f, {S} ∈ F ∧ f ∈ S ∧ (S ∈ C.scarceSites ∨ C.AtY S f) ∧ T ∈ C.basicTriangles f

end Tuza.ColorPlan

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





def PrimePaid (i : Fin (singleCount F)) (z : ℝ) :=
  ∃ (R : C.TicketSite (X.entry i)) (Q : JointDraw V → X.Orders)
    (A : JointDraw V → Draw (ContactIndex V) → C.MarkBuy),
    (𝔼 w, X.ClaimCost P Q A w) + R.netFee ≤ z ∧
      (∀ w b σ c s T e k, C.Incidence (X.entry i) T e k →
        ¬C.Dispensable (X.entry i) T → ¬K.secured b σ c T → Disjoint T (A w s b σ c) →
        (b = true ∧ (X.offSite T ∨ C.FreeHead T)) ∨ C.BasicClaim b T ∨ R.Due T b c ∨
          (X.fulfills i T (Q w) b ∧ (¬X.ToRegular i T → X.AdjacentSite i T X.outsideSites ∧
            if X.Near D i T then b = false ∨ ¬X.Delegates D (L w) i T else X.grants i T b s))) ∧
      (∀ j, (R.request j).role ≠ .both ∧ (R.request j).paired = false)


def PrimePrices (i : Fin (singleCount F)) (a b d c : ℝ) :=
  ∀ K P (Z : C.KLabels X.shortMembers) (N : ShortGrouping X.shortMembers Z.red Z.spoke),
    X.NetClaim K P X.paidSitesAll (X.reserveSelected Z N) (fun _ _ _ _ _ _ => False) i a ∧
    X.HeadPaid K P X.paidSitesAll (X.reserveSelected Z N) true i b ∧
    X.PrimePaid K P X.paidSitesAll (X.reserveSelected Z N) i d ∧
    X.Assisted K P X.paidSitesAll (X.reserveSelected Z N) (releasedEdges C) i c


theorem prime_paid_of_head {z : ℝ} (H : X.HeadPaid K P D L true i z) :
    X.PrimePaid K P D L i z := by
  obtain ⟨R,Q,A,hq,hA,hR⟩ := H
  refine ⟨R,Q,A,hq,?_,hR⟩
  intro w b σ c s T e k I hd hn ha
  exact (hA w b σ c s T e k I hd hn ha).imp_left (fun h => ⟨h.2.1,.inl h.2.2⟩)

theorem prime_of_heads {a b c : ℝ} (H : X.HeadPrices i a b c) :
    X.PrimePrices i a b b c := by
  intro K P Z N
  obtain ⟨ha,hb,hc⟩ := H K P Z N
  exact ⟨ha,hb,X.prime_paid_of_head K P _ _ hb,hc⟩

include h in
theorem free_of_block (hb : X.DuoBlocks i T) : C.FreeHead T := by
  obtain ⟨S,_,f,e,r,J,rfl,hb⟩ := hb
  exact ⟨S,f,J.left,J.first,hb.elim Or.inr (fun h => .inl h.1),
    C.mem_basicTriangles.mpr ⟨J.contact,e,C.single_nonbase h.feasible J.right J.second,_,J.outer,rfl⟩⟩

end
end Tuza.ColorPlan.RegularIndex
