import Tuza.PrimeRebateBatch

/-! # Joint service with full basic protection at scarce sites -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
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

include h hi

theorem rebate_pair (H : X.Flat U' R') (ho : ∀ i ∈ U', X.entry i ∉ C.scarceSites) :
    X.CarePages P K (C.scarceSites ∪ D) (X.reservePair L M) (X.rebateList U' R')
      (116 * C.scarceSites.card + 14 * C.release.card + 36 * X.primeFans.card + 86 * D.card +
        ∑ i ∈ U', ((R' i).fineFee : ℝ)) := by
  obtain ⟨Y⟩ := scarceTable h C hi
  obtain ⟨A,hp,hA,hh⟩ := X.rebate_batch h hi K Y U' R' H ho
  obtain ⟨B,U,hcost,hB⟩ := L.pool_settles h hi M ∅ K X P
  let a (π : Order V) := (markBill (C := C) (A π) : ℝ)
  let b (ρ : PageDraw V) := (markBill (C := C) (B ρ) : ℝ) + X.totalOrders P (U ρ)
  refine ⟨fun w => a w.1 + b w.2,?_,?_⟩
  · rw [expect_add_distrib,mean_first a,mean_second b]
    have he : (∑ T ∈ D, L.budget ∅ T) = 86 * D.card := by simp [KLabels.budget,mul_comm]
    rw [he] at hcost
    unfold a b
    linarith only [hp,hcost]
  rintro ⟨π,ρ⟩
  refine ⟨fun coin σ c => A π coin σ c ∪ B ρ coin σ c,U ρ,?_,
    fun b σ c T hZ hu ha => hA π b σ c T hZ hu (ha.mono_right subset_union_left),?_⟩
  · have hm := (Rat.cast_le (K := ℝ)).mpr (MarkBuy.union_bound (C := C) (A π) (B ρ))
    rw [Rat.cast_add] at hm
    change _ ≤ a π + b ρ
    unfold a b
    linarith only [hm]
  intro coin σ c S hs T e k I hd' hn hdis
  have ha := hdis.mono_right subset_union_left
  have hb := hdis.mono_right subset_union_right
  rcases mem_union.mp hs with hs|hs
  · exact False.elim (hh π coin σ c ⟨S,hs⟩ T e k I hd' hn ha)
  obtain ⟨hr,hq⟩ := hB ρ coin σ c S hs T e k I hn hb
  obtain ⟨hel,he,hcoin,⟨m,j,E,hj⟩,hnot,V',f,r,J,hT⟩ := id hr
  subst T coin e
  have hx : shortLaw C S (L.long S) f r := ⟨_,_,_,_,_,E,hnot⟩
  have hnd := short_required h hi J hx
  refine ⟨rfl,V',f,r,J,rfl,.inr ⟨⟨hs,hx,j,E.book,E.spoke,hj⟩,hel,rfl,hnot⟩,?_,hnd,?_⟩
  · intro hu
    rcases mem_union.mp hu with hu|hu
    · exact hh π true σ c ⟨V',hu⟩ _ _ _ (partner J h.feasible) hnd hn ha
    have hu' := (hB ρ true σ c V' hu _ _ _ (partner J h.feasible) hn hb).1
    exact L.no_conflict h M _ hr hu' J
  intro z hz
  subst V'
  exact hq z f r J rfl

theorem rebate_main [Nonempty V] (HF : X.Flat U' R') (ho : ∀ i ∈ U', X.entry i ∉ C.scarceSites) (L : C.KLabels X.shortMembers)
    (N : ShortGrouping X.shortMembers L.red L.spoke) :
    X.CarePages P K X.mainGroup (X.reserveGroup L N) (X.rebateList U' R')
      (169/2 * X.fanMembers.card +
        (116 * C.scarceSites.card + 14 * C.release.card + 36 * X.primeFans.card + 86 * X.shortMembers.card + ∑ i ∈ U', ((R' i).fineFee : ℝ))) := by
  obtain ⟨long,H⟩ := X.choose_Y
  have A := X.head_team P K (X.fan_group h hi P K long
    (D := X.fanMembers) (fun S hs => H S (mem_sdiff.mp hs).1))
  obtain ⟨q,hq,hA⟩ := X.rebate_pair h hi P K L N U' R' HF ho
  refine ⟨fun w => 169/2 * X.fanMembers.card + q w,?_,?_⟩
  · rw [expect_add_distrib,Fintype.expect_const]
    exact add_le_add le_rfl hq
  intro w
  refine X.join_care h P K A (hA w) ?_
  rintro S T e f r J B (⟨⟨⟨⟨_,hp,_⟩,_⟩,_⟩,_⟩|⟨⟨_,hk,_⟩,_⟩)
  · exact main_cross J B (.inl hp) h hi
  exact main_cross J B (.inr hk) h hi

theorem rebate_net [Nonempty V] (L : C.KLabels X.shortMembers)
    (N : ShortGrouping X.shortMembers L.red L.spoke)
    (HF : X.Flat (X.outsiders X.paidSitesAll) R') :
    X.CarePages P K X.paidSitesAll (X.reserveSelected L N)
      (X.rebateList (X.outsiders X.paidSitesAll) R')
      (X.mainPrice + 30 * C.scarceSites.card + 36 * X.primeFans.card - 37/2 * (X.givers \ X.outsiders X.paidSitesAll).card + ∑ i ∈ X.outsiders X.paidSitesAll, ((R' i).fineFee : ℝ)) := by
  obtain ⟨q,hq,hA⟩ := X.rebate_main h hi P K (X.outsiders X.paidSitesAll) R' HF X.outside_scarce L N
  refine ⟨fun w => 86 * X.independentSites.card - 37/2 * (X.givers \ X.outsiders X.paidSitesAll).card + q w,?_,?_⟩
  · rw [expect_add_distrib,Fintype.expect_const]
    unfold mainPrice
    linarith only [hq]
  intro w
  have H : X.CareTeam K P X.mainGroup (X.reserveSelected L N w)
      (X.rebateList (X.outsiders X.paidSitesAll) R') (q w) := by
    obtain ⟨A,Q,hp,hc,hR⟩ := hA w
    refine ⟨A,Q,hp,hc,?_⟩
    intro b σ c S hs T e k I hd hn ha
    obtain ⟨hb,U,f,r,J,he,hL,hu,hnd,hq⟩ := hR b σ c S hs T e k I hd hn ha
    exact ⟨hb,U,f,r,J,he,⟨hs,hL⟩,hu,hnd,hq⟩
  have H' := X.join_care h P K (X.independent_team_givers h hi P K) H
    (fun _ _ _ _ _ _ h => h.elim)
  simp only [false_or] at H'
  rw [union_comm] at H'
  exact H'

end
end Tuza.ColorPlan.RegularIndex
