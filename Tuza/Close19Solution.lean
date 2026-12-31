import Tuza.Close19Account

/-! # Installing net-fee accounts in the direct outside-site solution -/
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


section
variable (E : Finset (Edges V)) (he : E ⊆ X.pendingOutside19.image X.entry)
include he
variable (R' : ∀ i, C.TicketSite (X.entry i))
theorem plug_priced19 (Y : ∀ j : E, C.TicketSite j.val)
    (hY : ∀ i j, ((Y i).request j).role ≠ .both ∧ ((Y i).request j).paired = false)
    (HF : X.Flat (X.outsiders (X.totalAfter21 E)) R') :
    ∃ Q : ∀ i, C.TicketSite (X.entry i),
      X.Flat (X.outsiders X.total19) Q ∧
      (∑ i ∈ X.outsiders X.total19, ((Q i).after19 : ℝ)) =
        (∑ i ∈ X.outsiders (X.totalAfter21 E), ((R' i).after19 : ℝ)) +
          ((∑ j : E, (Y j).after19 : ℚ) : ℝ) ∧
      (∀ b c T, X.claimList (X.outsiders (X.totalAfter21 E)) R' b c T →
        X.claimList (X.outsiders X.total19) Q b c T) ∧
      ∀ b c T (j : E), (Y j).Due T b c → X.claimList (X.outsiders X.total19) Q b c T := by
  let Q (i) := if hx : X.entry i ∈ E then Y ⟨X.entry i,hx⟩ else R' i
  have outside := X.available19
  rw [X.otherAfter21] at HF ⊢
  refine ⟨Q,?_,?_,?_,?_⟩
  · intro i hu
    unfold Q
    by_cases hx : X.entry i ∈ E
    · rw [dite_eq_left hx]
      exact hY ⟨_,hx⟩
    rw [dite_eq_right hx]
    exact HF i (mem_filter.mpr ⟨hu,hx⟩)
  · have ht := sum_filter_add_sum_filter_not (X.outsiders X.total19)
      (fun i => X.entry i ∈ E) (fun i => ((Q i).after19 : ℝ))
    rw [← ht,add_comm,Rat.cast_sum]
    refine congrArg₂ (· + ·) (sum_congr rfl ?_) ?_
    · intro i hu
      simp only [Q,dite_eq_right (mem_filter.mp hu).2]
    refine sum_bij (fun i hi => (⟨X.entry i,(mem_filter.mp hi).2⟩ : E))
      (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro i _ j _ h
      exact X.entry.injective (congrArg Subtype.val h)
    · rintro ⟨S,hS⟩ _
      obtain ⟨i,hu,rfl⟩ := mem_image.mp (he hS)
      exact ⟨i,mem_filter.mpr ⟨outside hu,hS⟩,rfl⟩
    intro i hu
    simp only [Q,dite_eq_left (mem_filter.mp hu).2]
  · rintro b c T (hh|⟨i,hu,hd⟩)
    · exact .inl hh
    refine .inr ⟨i,(mem_filter.mp hu).1,?_⟩
    simpa only [Q,dite_eq_right (mem_filter.mp hu).2] using hd
  rintro b c T ⟨S,hS⟩ hd
  obtain ⟨i,hu,rfl⟩ := mem_image.mp (he hS)
  refine .inr ⟨i,outside hu,?_⟩
  simpa only [Q,dite_eq_left hS] using hd


end
variable (U' : Finset (Fin (singleCount F))) (R' : ∀ i, C.TicketSite (X.entry i))

variable {I J : Type*} [Fintype I] [Fintype J]
    (Yreq : I → C.KRequest19 X.fanMembers) (Kreq : J → C.KRequest19 X.shortMembers)
    (hy : ∀ i, (Yreq i).dest.val ∈ X.fanMembers)

section
variable (E : Finset (Edges V)) (he : E ⊆ X.pendingOutside19.image X.entry)
variable (Y0 : C.ScarceTable) (hY : Y0.normalized)
variable {U0 : Finset (Edges V)} {q n δ : ℝ}
    (A0 : LatePair.Billed19 C E U0 q n)
    (hs : ∀ T ∈ U0, (∃ i, (Yreq i).contact = T) ∨ ∃ j, (Kreq j).contact = T)
    (hn : n ≤ 2 * E.card)
    (hq : q + 9 * Fintype.card I + 12 * Fintype.card J - KRequest19.fullRefund Y0 Kreq + δ ≤ 86 * E.card)

include h hi hy hY he A0 hs hn hq

theorem priced19_mixed [Nonempty V] (L : C.KLabels X.shortMembers)
    (HF : X.Flat (X.outsiders (X.totalAfter21 E)) R') :
    X.LocalCarePages P K (X.totalAfter21 E) (X.selectedRule L)
      (X.claimList (X.outsiders (X.totalAfter21 E)) R')
      (X.mainPrice + (86 * E.card - δ + 82 * X.zGroup19.card + 151/2 * X.dGroup19.card) +
        ∑ i ∈ X.outsiders (X.totalAfter21 E), ((R' i).fee : ℝ))
      19 (packingNumber G + 2 * (X.totalAfter21 E).card) := by
  obtain ⟨P₀,B₀,u₀,hP,hB,hc₀,ha⟩ := A0
  obtain ⟨Q,hQ,hfee,hlift,hnew⟩ := X.plug_priced19 E he R' P₀ hP HF
  have ho : ∀ i ∈ X.outsiders X.total19, X.entry i ∉ C.scarceSites := by
    rw [X.otherSites19]
    exact fun i hu => X.outside_scarce i (mem_sdiff.mp hu).1
  have hraw : (∑ i ∈ X.outsiders (X.totalAfter21 E), ((R' i).after19 : ℝ)) ≤
      ∑ i ∈ X.outsiders (X.totalAfter21 E), ((R' i).fee : ℝ) :=
    sum_le_sum fun i _ => Rat.cast_le.mpr (R' i).after19_le
  let Z := X.zGroup19
  let D := X.dGroup19
  let A := X.zChoice19
  let B := X.dChoice19
  let R' : (Z × Bool) ⊕ D → C.Short19Request :=
    Sum.elim (fun j => (A j.1).requests h j.2) (fun i => (B i).request)
  let u (i : Z) : C.MarkTally := fun b σ c => ((A i).long b σ c).card
  have hu : C.MarkBound (MarkBuy.pack (fun i => (A i).long)) (fun b σ c => ∑ i, u i b σ c)
      19 Z.card := by
    simpa [u] using MarkBound.pack (fun i => (A i).local_long)
  have hb : C.tallyWeight (fun b σ c => ∑ i, u i b σ c) ≤ 58 * Z.card := by
    rw [C.tally_sum u]
    simp [u,fun i => (A i).long_price h,mul_comm]
  choose Y hl hp ht using (fun i => (B i).payment h K)
  let v (i : D) : C.MarkTally := fun b σ c => (Y i b σ c).card
  have hv : C.MarkBound (MarkBuy.pack Y) (fun b σ c => ∑ i, v i b σ c) 19 D.card := by
    simpa [v] using MarkBound.pack hl
  have hc : C.tallyWeight (fun b σ c => ∑ i, v i b σ c) ≤ 127/2 * D.card := by
    rw [C.tally_sum v]
    simpa [v,mul_comm] using sum_le_sum (s := univ) (fun i _ => hp i)
  have hh := (C.tally_add (fun b σ c => ∑ i, u i b σ c)
    (fun b σ c => ∑ i, v i b σ c)).le.trans (add_le_add hb hc)
  let more := fun j => (R' j).atPair X.shortMembers
  let M := Sum.elim Kreq more
  have hrefund : KRequest19.fullRefund Y0 Kreq ≤ KRequest19.fullRefund Y0 M :=
    KRequest19.fullRefund_left Y0 Kreq more
  have hM : ∀ T ∈ U0, (∃ i, (Yreq i).contact = T) ∨ ∃ j, (M j).contact = T := by
    intro T hT
    rcases hs T hT with hy|⟨j,hj⟩
    · exact .inl hy
    exact .inr ⟨.inl j,hj⟩
  have aux : ∀ b σ c, ∀ S ∈ Z ∪ D, ∀ T e k, C.Incidence S T e k → ¬ C.Dispensable S T →
      ¬ K.secured b σ c T →
      Disjoint T (MarkBuy.pack (C := C) (fun i => (A i).long) b σ c ∪
        MarkBuy.pack (C := C) Y b σ c) → ∃ j, (M j).contact = T := by
    intro b σ c S hs T e k I _ hn hd
    rcases mem_union.mp hs with hs|hs
    · let i : Z := ⟨S,hs⟩
      have hm : (A i).long b σ c ⊆ MarkBuy.pack (fun i => (A i).long) b σ c :=
        subset_biUnion_of_mem (fun i => (A i).long b σ c) (mem_univ i)
      obtain ⟨j,hj⟩ := (A i).short_only h I hn (hd.mono_right (hm.trans subset_union_left))
      exact ⟨.inr (.inl (i,j)),hj⟩
    let i : D := ⟨S,hs⟩
    have hm : Y i b σ c ⊆ MarkBuy.pack Y b σ c :=
      subset_biUnion_of_mem (fun i => Y i b σ c) (mem_univ i)
    exact ⟨.inr (.inr i),ht i b σ c _ _ _ I hn (hd.mono_right (hm.trans subset_union_right))⟩
  have hsep := X.wideOutside19 E he
  have hdis : Disjoint X.paidSitesAll (E ∪ (Z ∪ D)) :=
    disjoint_union_right.mpr ⟨hsep.mono_left subset_union_left,X.outside19⟩
  have hm : n + (Z.card + (D.card : ℝ)) ≤ 2 * (E ∪ (Z ∪ D)).card := by
    have hd : Disjoint E (Z ∪ D) := hsep.symm.mono_right subset_union_right
    rw [card_union_of_disjoint hd,card_union_of_disjoint X.separate19]
    simp only [Nat.cast_add,Z,D]
    linarith only [hn,Nat.cast_nonneg (α := ℝ) X.zGroup19.card,
      Nat.cast_nonneg (α := ℝ) X.dGroup19.card]
  have hprice := (C.tally_add u₀ _).le.trans (add_le_add le_rfl hh)
  have H := X.priced19_clients h hi P K Y0 (X.outsiders X.total19) Q Yreq M hy hY L hQ ho hdis
    (hB.union (hu.union hv)) hm hprice
  have hmiss : ∀ b σ c, ∀ S ∈ E ∪ (Z ∪ D), ∀ T e k, C.Incidence S T e k →
      ¬C.Dispensable S T → ¬ K.secured b σ c T →
      Disjoint T (B₀ b σ c ∪ (MarkBuy.pack (C := C) (fun i => (A i).long) b σ c ∪
        MarkBuy.pack (C := C) Y b σ c)) →
      X.withAll19 Yreq M (X.claimList (X.outsiders X.total19) Q) b c T := by
    intro b σ c S hS T e k I hd hnc hdis
    rcases mem_union.mp hS with hS|hS
    · rcases ha K b σ c ⟨S,hS⟩ T e k I hnc (hdis.mono_right subset_union_left) with ht|ht
      · exact .inl (hnew _ _ _ _ ht)
      exact .inr (hM T ht)
    exact .inr (.inr (aux b σ c S hS T e k I hd hnc (hdis.mono_right subset_union_right)))
  obtain ⟨z,hz,hA⟩ := H hmiss
  refine ⟨z,?_,fun w => ?_⟩
  · rw [hfee] at hz
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,
      Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Z,D] at hz
    linarith only [hz,hq,hc₀,hrefund,hraw]
  obtain ⟨V',Q',u',hu',hp',hc',ha'⟩ := hA w
  exact ⟨V',Q',u',hu',hp',fun b σ c T hT => hc' b σ c T (hlift _ _ _ hT),ha'⟩

end
end
end Tuza.ColorPlan.RegularIndex

namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable [Nonempty V] {E : Finset (Edges V)} (he : X.lateClients ⊆ E) 
variable {I J : Type*} [Fintype I] [Fintype J] {δ : ℝ}

variable {Y0 : C.ScarceTable}
include h hi he in
theorem Priced19.direct_solution (A : X.Priced19 Y0 E δ I J) (hY : Y0.normalized)
    (hd : E ⊆ X.pendingOutside19.image X.entry) (P : X.Plans) (K : C.BlockKit) :
    ∃ (B : C.Corrections K) (R : Repairs G F), B.Buys X.moveReds ∧
      Cut.IntegerBill 21 (5 * packingNumber G) (fun x => B.count true (Cut.color x)) ∧
      B.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 +
        3/2 * X.fanMembers.card + 4 * X.zSites19.card + 21/2 * X.dSites19.card +
        δ + 10 * (X.discounted E).card + 5/4 * (X.fifthSites21 E).card ≤
       86 * (singleCount F : ℝ) + (X.directAfter E + 14 * C.release.card +
         30 * X.moveSites.card) + 44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  obtain ⟨Y,L',U,q,n,hy,ha,hs,hn,hq⟩ := A
  obtain ⟨M⟩ := X.choose_K
  let L : C.KLabels X.shortMembers :=
    ⟨M.red, M.spoke, M.short, M.long, fun S hs => M.valid S (mem_sdiff.mp hs).1⟩
  have ho : X.outsiders (X.totalAfter21 E) ⊆ X.outsiders X.paidSitesAll := by
    rw [X.wide_unselected E hd]
    exact sdiff_subset
  have H := X.collect_local_claims P K (X.totalAfter21 E) (X.selectedRule L)
    (q := X.directCharge E)
    (fun i hu => X.claim_expand h P K L (X.direct_prices h hi K P L E he (ho hu)))
  obtain ⟨A,R,hA,hl,hp⟩ := X.shared_solution_local h hi P K (X.totalAfter21 E)
    (X.selectedRule L) (q := X.directCharge E) (X.wideSub19 E hd)
    (fun R' HF => X.priced19_mixed h hi P K R' Y L' hy E hd Y0 hY ha hs hn hq L HF) H
  refine ⟨A,R,hA,hl,?_⟩
  unfold mainPrice at hp
  rw [X.wideCard19 E hd,X.totalCard19,X.all_card,X.main_card,
    X.cardZ19,X.cardD19] at hp
  simp only [Nat.cast_add] at hp
  linarith only [hp,X.direct_balance h hi E he,X.fifth_balance21 E,X.reduced_balance21 he,X.wide_shortfall19 h hi E hd]



end
end Tuza.ColorPlan.RegularIndex


