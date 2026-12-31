import Tuza.Unified19Pair
import Tuza.Short19Y

/-! # All three recipient classes and the ordinary external tickets on the same draw -/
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

variable {I J : Type*} [Fintype I] [Fintype J]
    (Yreq : I → C.KRequest19 X.fanMembers) (Kreq : J → C.KRequest19 X.shortMembers)
    (hy : ∀ i, (Yreq i).dest.val ∈ X.fanMembers)

def withAll19 (H : Claim V) : Claim V :=
  fun b c T => H b c T ∨ (∃ i, (Yreq i).contact = T) ∨ ∃ j, (Kreq j).contact = T

include h hi hy

theorem unified_main [Nonempty V] (HF : X.Flat U' R')
    (ho : ∀ i ∈ U', X.entry i ∉ C.scarceSites) (L : C.KLabels X.shortMembers) :
    X.LocalCarePages P K X.mainGroup (X.allRule L)
      (X.withAll19 Yreq Kreq (X.claimList U' R'))
      (169/2 * X.fanMembers.card + 9 * Fintype.card I +
        (86 * C.scarceSites.card + 14 * C.release.card + 86 * X.shortMembers.card +
          (12 * Fintype.card J - KRequest19.refund Kreq) + ∑ i ∈ U', ((R' i).fee : ℝ)))
      19 (X.fanMembers.card + (packingNumber G + 2 * X.shortMembers.card)) := by
  obtain ⟨y,hy,hfan⟩ := X.fan_receipts19 h hi P K Yreq hy
  obtain ⟨k,hk,hbook⟩ := X.unified_pair h hi P K L U' R' Kreq HF ho X.short_external
  refine ⟨fun w => y w + k w,?_,fun w => ?_⟩
  · rw [expect_add_distrib]
    exact add_le_add hy hk
  have cross : ∀ S U e f r, C.PriorityJoin S U e f r →
      fanLaw C S e f r → X.combinedRule L w U f e r → False := by
    rintro S T e f r J B (⟨_,hp,_⟩|⟨_,hk,_⟩)
    · exact main_cross J B (.inl hp) h hi
    exact main_cross J B (.inr hk) h hi
  obtain ⟨A,Q,α,ha,hA,hY,hD⟩ := hfan w
  obtain ⟨B,R,β,hb,hB,hK,hE⟩ := hbook w
  let W := fun j : Bool => if j then Q else R
  refine ⟨_, X.combineOrders W, _, ha.union hb, ?_, ?_, ?_⟩
  · rw [C.tally_add]
    unfold W
    linarith only [hA, hB, X.paired_price P Q R]
  · intro b σ c T hT hn hd
    rcases hT with hT|⟨i,rfl⟩|hT
    · exact hK b σ c T (.inl hT) hn (hd.mono_right subset_union_right)
    · exact hY b σ c i hn (hd.mono_right subset_union_left)
    exact hK b σ c T (.inr hT) hn (hd.mono_right subset_union_right)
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

theorem unified_all [Nonempty V] (L : C.KLabels X.shortMembers)
    (HF : X.Flat U' R') (ho : ∀ i ∈ U', X.entry i ∉ C.scarceSites) :
    X.LocalCarePages P K X.paidSitesAll (X.selectedRule L)
      (X.withAll19 Yreq Kreq (X.claimList U' R'))
      (X.mainPrice + (9 * Fintype.card I + 12 * Fintype.card J - KRequest19.refund Kreq) + ∑ i ∈ U', ((R' i).fee : ℝ))
      19 (packingNumber G + 2 * X.paidSitesAll.card) := by
  obtain ⟨q,hq,hA⟩ := X.unified_main h hi P K U' R' Yreq Kreq hy HF ho L
  refine ⟨fun w => 86 * X.independentSites.card + q w,?_,?_⟩
  · rw [expect_add_distrib,Fintype.expect_const]
    unfold mainPrice
    linarith only [hq]
  intro w
  have H : X.LocalCare K P X.mainGroup (X.selectedRule L w)
      (X.withAll19 Yreq Kreq (X.claimList U' R')) (q w)
      19 (X.fanMembers.card + (packingNumber G + 2 * X.shortMembers.card)) := by
    obtain ⟨A,Q,u,hl,hp,hc,hR⟩ := hA w
    refine ⟨A,Q,u,hl,hp,hc,?_⟩
    intro b σ c S hs T e k I hd hn ha
    obtain ⟨hb,U,f,r,J,he,hL,hu,hnd,hq⟩ := hR b σ c S hs T e k I hd hn ha
    exact ⟨hb,U,f,r,J,he,⟨hs,hL⟩,hu,hnd,hq⟩
  have H' := X.join_care_local h P K (X.independent_team_local h hi P K) H
    (fun _ _ _ _ _ _ h => h.elim)
  simp only [false_or] at H'
  rw [union_comm] at H'
  obtain ⟨A,Q,u,hl,hp,hc,hr⟩ := H'
  refine ⟨A,Q,u,hl.relax (by decide) ?_,hp,hc,hr⟩
  rw [X.all_card,Nat.cast_add]
  linarith only [X.main_team_terms,Nat.cast_nonneg (α := ℝ) X.independentSites.card]

variable {Z' : Finset (Edges V)} {m a : ℝ}


theorem unified_clients [Nonempty V] (L : C.KLabels X.shortMembers)
    (HF : X.Flat U' R') (ho : ∀ i ∈ U', X.entry i ∉ C.scarceSites)
    (he : Disjoint X.paidSitesAll Z')
    {B : C.MarkBuy} {u : C.MarkTally} (hu : C.MarkBound B u 19 m)
    (hm : m ≤ 2 * Z'.card) (hb : C.tallyWeight u ≤ a)
    (hs : ∀ b σ c, ∀ S ∈ Z', ∀ T e k, C.Incidence S T e k → ¬ C.Dispensable S T →
      ¬ K.secured b σ c T → Disjoint T (B b σ c) → X.withAll19 Yreq Kreq (X.claimList U' R') b c T) :
    X.LocalCarePages P K (X.paidSitesAll ∪ Z') (X.selectedRule L)
      (X.claimList U' R')
      (X.mainPrice + (a + (9 * Fintype.card I + 12 * Fintype.card J - KRequest19.refund Kreq)) + ∑ i ∈ U', ((R' i).fee : ℝ))
      19 (packingNumber G + 2 * (X.paidSitesAll ∪ Z').card) := by
  obtain ⟨cost,hcost,ha⟩ := X.unified_all h hi P K U' R' Yreq Kreq hy L HF ho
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


