import Tuza.LocalReceiptCount
import Tuza.Late21Estimate

/-! # Admitting a joint family of mixed-base and short requests -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests
open Tuza.Credits (Permission)
variable (P : X.Plans)
open Credits (bit)
open Credits.Priority (key wins_pair)
variable (K : C.BlockKit) {D : Finset (Edges V)} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (Y : C.ScarceTable)
    {π : Order V} {ρ : PageDraw V} {w : JointDraw V}


variable (U' : Finset (Fin (singleCount F))) (R' : ∀ i, C.TicketSite (X.entry i))

variable {J : Type*} [Fintype J] (R19 : J → C.Short19Request)
variable {Z' : Finset (Edges V)} {m a : ℝ}

include h hi

theorem receipt_late_clients [Nonempty V] (L : C.KLabels X.shortMembers)
    (HF : X.Flat U' R') (ho : ∀ i ∈ U', X.entry i ∉ C.scarceSites)
    (he : Disjoint X.paidSitesAll Z')
    {B : C.MarkBuy} {u : C.MarkTally} (hu : C.MarkBound B u 19 m)
    (hm : m ≤ 2 * Z'.card) (hb : C.tallyWeight u ≤ a)
    (hs : ∀ b σ c, ∀ S ∈ Z', ∀ T e k, C.Incidence S T e k → ¬ C.Dispensable S T →
      ¬ K.secured b σ c T → Disjoint T (B b σ c) → withReceipts R19 (X.claimList U' R') b c T) :
    X.LocalCarePages P K (X.paidSitesAll ∪ Z') (X.selectedRule L)
      (X.claimList U' R')
      (X.mainPrice + (a + 12 * Fintype.card J) + ∑ i ∈ U', ((R' i).fee : ℝ))
      19 (packingNumber G + 2 * (X.paidSitesAll ∪ Z').card) := by
  obtain ⟨cost,hcost,ha⟩ := X.receipt_all h hi P K U' R' R19 L HF ho
  refine ⟨fun w => cost w + a, ?_, fun w => ?_⟩
  · rw [expect_add_distrib, Fintype.expect_const]
    linarith only [hcost]
  obtain ⟨D,Q,v,hv,hd,hr,ht⟩ := ha w
  refine ⟨_,Q,_,(hv.union hu).relax le_rfl ?_,?_,?_,?_⟩
  · rw [card_union_of_disjoint he,Nat.cast_add]
    linarith only [hm]
  · rw [C.tally_add]
    linarith only [hd,hb]
  · intro b σ c T hz hn hx
    exact hr b σ c T (.inl hz) hn (hx.mono_right subset_union_left)
  intro b σ c S hS T e k I hnd hn hx
  have hd' := hx.mono_right subset_union_left
  have hb' := hx.mono_right subset_union_right
  have hmiss (U) (hU : U ∈ Z') (g t) (J : C.Incidence U T g t)
      (hne : ¬ C.Dispensable U T) : False := by
    exact hr b σ c T (hs b σ c U hU T g t J hne hn hb') hn hd'
  rcases mem_union.mp hS with hS|hS
  · obtain ⟨hc,U,g,t,J,he,hw,hout,hu',ho⟩ := ht b σ c S hS T e k I hnd hn hd'
    refine ⟨hc,U,g,t,J,he,hw,fun hU => ?_,hu',ho⟩
    exact hmiss U ((mem_union.mp hU).resolve_left hout) g t (he.symm ▸ partner J h.feasible) hu'
  exact False.elim (hmiss S hS e k I hnd)

end
end Tuza.ColorPlan.RegularIndex

