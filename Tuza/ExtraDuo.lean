import Tuza.DuoCheapCases
import Tuza.FlexPrices

/-! # Sharper estimates when both basic lists have size one -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n b' l' s' : Sym2 V}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
variable {α x y z w u v : V}


namespace RegularIndex
open Tuza.Requests
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans)
  (L : C.KLabels X.shortMembers) (N : ShortGrouping X.shortMembers L.red L.spoke)

section Local
variable (D : Finset (Edges V)) (Y : JointDraw V → GroupLaw V)

include h

include hi in
/-- Use the actual cost of the shared-red plan instead of the rounded
price of the permission offered by the generic plan. -/
theorem extra_different (A : C.ShortDuo (X.entry i) e f g r s)
    (H : C.BaseKey g r) (hn : ¬C.IndependentList (X.entry i)) :
    X.MarkClaim K P D Y i (361/4) := by
  rcases A.oriented_cases h hi K H with ⟨J,_⟩ | ⟨k,Q,hf,he,_⟩ | ⟨he,hg,hsp|pr⟩
  · have hd := A.no_same h H
    have he := (A.both_third h hi hd H J).1
    have hf := (A.swap.both_third h hi hd.symm J H).1
    exact X.duo_changed_direct h K P D Y A (A.two_ends h hi K H J).home_at
      (A.third_lists h hd).2.2 (m := 1) (by rw [he,A.count_first])
      (no_exterior_full h A.single A.right hf) (by decide +kernel)
  · have hf' : C.exteriorBases f = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun T hT => notMem_empty _ (hf ▸ (mem_exteriorBases.mp hT).1)
    exact X.duo_changed_direct h K P D Y A (A.block_tail h hi K H Q)
      (A.unique_third h hi H Q).2 he hf' (by decide +kernel)
  · obtain ⟨T,B⟩ := hsp
    exact False.elim (hn (.spoke A H he B))
  obtain ⟨T,p,W,_⟩ := pr
  have P' : C.Primary e p r :=
    ⟨W.triad,C.single_nonbase h.feasible W.second W.right,A.first.basic.1⟩
  obtain ⟨Z,hl,hz,hc⟩ := A.swap.duo_head h.feasible
  have hcost : 72 * (𝔼 c, ((Z c).card : ℚ)) ≤ 27 := by
    have hh := duo_rate (Nat.add_le_add_left (A.prime_limit h hi H) 1)
    have hb : 72 * rate (1+1) = 27 := by decide +kernel
    exact hz.trans ((mul_le_mul_of_nonneg_left hh (by norm_num)).trans hb.le)
  have hm : K.DuoPlan (X.entry i) (halfRequest {e,p,r}) (55/4) := by
    refine BlockKit.DuoPlan.lights h.feasible A.single (A.prime_tail h H K he hg).home_at
      (A.gap_lights h hg) Z hl hcost ?_ (by decide +kernel)
    intro σ c R a k I _ hu hh
    have ha := I.2.2.1
    rw [A.different_face h, mem_insert, mem_insert, mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact .inr ⟨rfl,P'.singleton A.count_first (he ▸ I.full)⟩
    · exact False.elim (hc K σ c R k I hu hh)
    exact .inl (A.duo_gap h.feasible I hu)
  exact X.duo_finish_at K P D Y hm (X.duo_any_full h K P D Y P'.basic A.left) (by norm_num)

/-- When both opposite sites pay on heads, the only heads charge left
is the pair of exterior tickets. -/
theorem extra_both (A : C.ShortDuo (X.entry i) e f g r s) (hg : C.fullTriangles g = ∅)
    (hc : (C.exteriorBases e).card + (C.exteriorBases f).card ≤ 2)
    (he : ¬C.HasBasicSpoke e) (hf : ¬C.HasBasicSpoke f)
    (B : C.Primary e p r) (J : C.Primary f q s)
    (hp : X.offSite {e,p,r} ∨ C.FreeHead {e,p,r})
    (hq : X.offSite {f,q,s} ∨ C.FreeHead {f,q,s}) : X.PrimePaid K P D Y i 57 := by
  let U := C.exteriorBases e ∪ C.exteriorBases f
  have hU : ∀ T ∈ U, C.LightEligible (X.entry i) T := by
    intro T ht
    rcases mem_union.mp ht with h₁|h₂
    · exact ⟨e,A.left,h₁,he⟩
    exact ⟨f,A.right,h₂,hf⟩
  obtain ⟨R,hR,hr,_,hd⟩ := TicketSite.light_receipt h.feasible A.single hU
  obtain ⟨W,hw,hW⟩ := (A.empty_tail h K hg).home_at
  let Z : C.MarkBuy := fun b σ c => if b then ∅ else W c σ
  refine ⟨R,fun _ => X.noRequests,fun _ _ => Z,?_,?_,hr.safe⟩
  · have hv : (U.card : ℚ) ≤ 2 := by exact_mod_cast (card_union_le _ _).trans hc
    have hh := hr.net_cap
    rw [hR] at hh
    have hz : markBill (C := C) Z + R.netFee ≤ 57 := by
      simp [markBill,Z]
      linarith only [hv,hh,hW]
    simpa only [ClaimCost,Fintype.expect_const,X.no_orders,zero_add,Rat.cast_add,Rat.cast_ofNat]
      using (Rat.cast_le (K := ℝ)).mpr hz
  intro w b σ c s T d k I hD hu ha
  cases b
  · exact (hw c σ T d k I hD hu ha).elim
  have ht := I.2.2.1
  rw [A.different_face h,mem_insert,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · rcases A.duo_old h.feasible I hu B with rfl|hh
    · exact .inl ⟨rfl,hp⟩
    exact .inr (.inr (.inl (hd K σ c T (mem_union_left _ hh) hu)))
  · rcases A.swap.duo_old h.feasible I hu J with rfl|hh
    · exact .inl ⟨rfl,hq⟩
    exact .inr (.inr (.inl (hd K σ c T (mem_union_right _ hh) hu)))
  exact False.elim (notMem_empty _ (hg ▸ I.full))

theorem extra_spoke (A : C.ShortDuo (X.entry i) e f g r s) (hg : C.fullTriangles g = ∅)
    (he : (C.exteriorBases e).card = 1) (hf : (C.exteriorBases f).card = 1)
    (H : C.HasBasicSpoke f) :
    X.FineSweep K P D Y (fun _ _ _ _ _ _ => False) i (2907/32) := by
  obtain ⟨T,H⟩ := H
  obtain ⟨p,B,_⟩ := named_old A.single A.right H A.second
  obtain ⟨R,hr,hfee,hd⟩ := conditional_site h.feasible A.single (A.lean_users h B)
  obtain ⟨Z,hZ,hp⟩ := A.lean_rebate h hf he H B
  obtain ⟨W,hw,hW⟩ := (A.empty_tail h K hg).home_at
  let V' : C.MarkBuy := fun b σ c => if b then Z c else W c σ
  refine ⟨R,fun _ _ => X.noRequests,fun _ _ _ => V',?_,?_,hr.safe⟩
  · have hh := R.fine_heads hr (by rw [hfee,hf]; norm_num)
    rw [hfee,hf] at hh
    norm_num at hh
    have hz : markBill (C := C) V' + R.fineFee ≤ 2907/32 := by
      simp only [markBill,V',Bool.false_eq_true,↓reduceIte,Fintype.expect_const]
      linarith only [hp,hh,hW]
    simpa only [ClaimCost,Fintype.expect_const,X.no_orders,zero_add,Rat.cast_add,Rat.cast_div,
      Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hz
  intro v w
  refine ⟨fun _ _ _ _ _ h => h.elim,?_⟩
  intro b σ c _ T d k I hD hu ha
  cases b
  · exact (hw c σ T d k I hD hu ha).elim
  change Disjoint T (Z c) at ha
  have ht := I.2.2.1
  rw [A.different_face h,mem_insert,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · exact False.elim (outer_paid h K I (hZ c).1 hu ha)
  · have hn : ¬act d p c := fun hh => outer_paid h K I ((hZ c).2 hh) hu ha
    rcases A.swap.duo_old h.feasible I hu B.primary with rfl|hh
    · exact False.elim (hn (BlockKit.unpaid_act hu I.2.2.2.1 B.primary.trial.blue))
    exact .inr (.inr (.inl (hd K σ c T hh hu hn)))
  exact False.elim (notMem_empty _ (hg ▸ I.full))

end Local

include h hi

theorem extra_remaining (A : C.ShortDuo (X.entry i) e f g r s)
    (hn : ¬C.IndependentList (X.entry i)) (hd : ¬C.DuoExpensive (X.entry i))
    (hout : i ∈ X.outsiders X.paidSitesAll) (hx : i ∉ X.matchedSites)
    (hnot : ¬ (C.fullTriangles g = ∅ ∧ (C.exteriorBases e).card = 1 ∧
      (C.exteriorBases f).card = 1)) :
    X.NetClaim K P X.paidSitesAll (X.reserveSelected L N) (fun _ _ _ _ _ _ => False) i (365/4) := by
  by_cases hg : C.fullTriangles g = ∅
  case neg =>
    have hh := nonempty_iff_ne_empty.mpr hg
    refine X.contract_net K P _ _ _ (X.contract_free K P _ _ _ ?_ (fun _ _ _ _ _ => id))
    by_cases hr : r = s
    · subst s
      exact X.duo_claim_mono K P _ _ (X.duo_common_complete h hi K P _ _ A hh hn) (by norm_num)
    rcases A.different_cases h hr hh with H|H
    · exact X.duo_claim_mono K P _ _ (X.extra_different h hi K P _ _ A H hn) (by norm_num)
    exact X.duo_claim_mono K P _ _ (X.extra_different h hi K P _ _ A.swap H hn) (by norm_num)
  by_cases hc : (C.exteriorBases e).card + (C.exteriorBases f).card ≤ 2
  case neg =>
    apply X.reserve_net_sub K P _ _ L N (X.reserve_selected L N)
    refine X.contract_net K P _ _ _ (X.contract_free K P _ _ _
      (X.duo_claim_mono K P _ _ ?_ (show (365:ℝ)/4 ≤ 365/4 by norm_num)) (fun _ _ _ _ _ => id))
    rcases le_total (C.exteriorBases f).card (C.exteriorBases e).card with ho|ho
    · exact X.lean_rich h hi K P L A hg ho (by omega) hd
    exact X.lean_rich h hi K P L A.swap hg ho (by omega) hd
  by_cases he : C.HasBasicSpoke e → (C.exteriorBases e).card = 0
  case neg =>
    push Not at he
    apply X.reserve_net_sub K P _ _ L N (X.reserve_selected L N)
    have hh : (C.exteriorBases f).card = 0 := by
      by_contra h'
      exact hnot ⟨hg,by omega,by omega⟩
    exact X.duo_lean_mono K P _ (X.lean_spoke_alone h K P _ _ _ A.swap hg hh (by omega) he.1
      (fun _ _ _ _ _ => id)) (by norm_num)
  by_cases hf : C.HasBasicSpoke f → (C.exteriorBases f).card = 0
  case neg =>
    push Not at hf
    apply X.reserve_net_sub K P _ _ L N (X.reserve_selected L N)
    have hh : (C.exteriorBases e).card = 0 := by
      by_contra h'
      exact hnot ⟨hg,by omega,by omega⟩
    exact X.duo_lean_mono K P _ (X.lean_spoke_alone h K P _ _ _ A hg hh (by omega) hf.1
      (fun _ _ _ _ _ => id)) (by norm_num)
  by_cases ht : (C.exteriorBases e).card + (C.exteriorBases f).card ≤ 1
  · obtain ⟨_,B⟩ := A.first.basic.primary
    obtain ⟨_,H⟩ := A.second.basic.primary
    exact X.duo_lean_mono K P _ (X.duo_net_receipts h K P _ _ _ A hg ht he hf
      (fun _ _ _ _ _ => id) B H (X.join_bill K P _ _ (X.duo_any_full h K P _ _ B.basic A.left)
        (X.duo_any_full h K P _ _ H.basic A.right))) (by norm_num)
  by_cases he' : (C.exteriorBases e).card = 1
  · exact False.elim (hnot ⟨hg,he',by omega⟩)
  refine X.contract_net K P _ _ _ (X.contract_free K P _ _ _
    (X.duo_claim_mono K P _ _ ?_ (show (169:ℝ)/2 ≤ 365/4 by norm_num)) (fun _ _ _ _ _ => id))
  by_cases h2 : (C.exteriorBases e).card = 2
  · exact X.duo_cheap_concentrated h hi L N hout A hx h2 K P hg (by omega)
  exact X.duo_cheap_concentrated h hi L N hout A.swap hx (by omega) K P hg (by omega)

theorem extra_duo (hu : i ∈ X.claimPending) (A : C.ShortDuo (X.entry i) e f g r s)
    (hd : ¬ C.DuoExpensive (X.entry i)) (hx : i ∉ X.matchedSites) :
    X.HeadPrices i (365/4) (365/4) 80 ∨
    X.FlexPrices i (2907/32) (367/4) (367/4) 80 ∨
    X.PrimePrices i 93 93 57 80 := by
  have hn := (X.pending_facts (X.page_pending_sub (X.claim_pending_sub hu))).2.2.1
  have HH := X.equal_heads (X.reserve_of_duo h hi A hn hd)
  have light (H : ∀ K P (L : C.KLabels X.shortMembers)
      (N : ShortGrouping X.shortMembers L.red L.spoke),
      X.NetClaim K P X.paidSitesAll (X.reserveSelected L N)
        (fun _ _ _ _ _ _ => False) i (365/4)) : X.HeadPrices i (365/4) (365/4) 80 :=
    fun K P Z N => ⟨H K P Z N,X.paid_net K P _ _ true (H K P Z N),(HH K P Z N).2.2⟩
  by_cases hh : C.fullTriangles g = ∅ ∧ (C.exteriorBases e).card = 1 ∧
      (C.exteriorBases f).card = 1
  case neg =>
    exact .inl (light (fun K P Z N =>
      X.extra_remaining h hi K P Z N A hn hd (X.supply_out hu) hx hh))
  obtain ⟨hg,he,hf⟩ := hh
  have spoke {e f r s} (A : C.ShortDuo (X.entry i) e f g r s)
      (he : (C.exteriorBases e).card = 1) (hf : (C.exteriorBases f).card = 1)
      (H : C.HasBasicSpoke f) : X.FlexPrices i (2907/32) (367/4) (367/4) 80 := by
    intro K P Z N
    have hb := X.paid_net K P X.paidSitesAll (X.reserveSelected Z N) true
      (X.lean_spoke_shared h K P _ _ (fun _ _ _ _ _ _ => False) A hg he hf H
        (fun _ _ _ _ _ => id))
    exact ⟨.inr (X.extra_spoke h K P _ _ A hg he hf H),hb,
      X.prime_paid_of_head K P _ _ hb,(HH K P Z N).2.2⟩
  by_cases he' : C.HasBasicSpoke e
  · exact .inr (.inl (spoke A.swap hf he he'))
  by_cases hf' : C.HasBasicSpoke f
  · exact .inr (.inl (spoke A he hf hf'))
  by_cases hr : C.ExteriorOption f r
  · refine .inl (light (fun K P Z N => X.duo_lean_mono K P _ ?_ (show (91:ℝ) ≤ 365/4 by norm_num)))
    exact X.duo_shared_single h K P _ _ _ A.swap hg hf he hr he' (fun _ _ _ _ _ => id)
  by_cases hs : C.ExteriorOption e s
  · refine .inl (light (fun K P Z N => X.duo_lean_mono K P _ ?_ (show (91:ℝ) ≤ 365/4 by norm_num)))
    exact X.duo_shared_single h K P _ _ _ A hg he hf hs hf' (fun _ _ _ _ _ => id)
  obtain ⟨p,B⟩ := A.first.basic.primary
  obtain ⟨q,J⟩ := A.second.basic.primary
  have hp := (spoke_or_partner h A.single A.left B.basic).resolve_left (fun H => he' ⟨_,H⟩)
  have hq := (spoke_or_partner h A.single A.right J.basic).resolve_left (fun H => hf' ⟨_,H⟩)
  have hc : (C.exteriorBases e).card + (C.exteriorBases f).card ≤ 2 := by omega
  have low {e f r s p q} (A : C.ShortDuo (X.entry i) e f g r s)
      (B : C.Primary e p r) (J : C.Primary f q s)
      (hc : (C.exteriorBases e).card + (C.exteriorBases f).card ≤ 2)
      (he' : ¬C.HasBasicSpoke e) (hf' : ¬C.HasBasicSpoke f)
      (hp : SinglePartner F (X.entry i) {e,p,r}) (hq : X.duoCharge i {e,p,r} ≤ 9) :
      X.HeadPrices i (365/4) (365/4) 80 := by
    apply light
    intro K P Z N
    apply X.reserve_net_sub K P _ _ Z N (X.reserve_selected Z N)
    exact X.duo_lean_mono K P _ (X.duo_net_receipts h K P _ _ _ A hg hc
      (fun H => (he' H).elim) (fun H => (hf' H).elim) (fun _ _ _ _ _ => id) B J
      (X.join_bill K P _ _ (X.duo_charged h hi Z K P B.basic A.left hp)
        (X.duo_any_full h K P _ _ J.basic A.right))) (by
          have hq' := (Rat.cast_le (K:=ℝ)).mpr hq
          push_cast at hq' ⊢
          linarith only [hq'])
  by_cases h₁ : X.duoCharge i {e,p,r} ≤ 9
  · exact .inl (low A B J hc he' hf' hp h₁)
  by_cases h₂ : X.duoCharge i {f,q,s} ≤ 9
  · exact .inl (low A.swap J B (by omega) hf' he' hq h₂)
  obtain ⟨l,hl⟩ := sole_exterior A.single A.left he
  obtain ⟨k,hk⟩ := sole_exterior A.single A.right hf
  have hu := X.duo_target h hi B A.left hp A.right A.ef.symm hl hk
    (fun h => hr (h ▸ hk)) (lt_of_not_ge h₁)
  have hv := X.duo_target h hi J A.right hq A.left A.ef hk hl
    (fun h => hs (h ▸ hl)) (lt_of_not_ge h₂)
  right; right
  intro K P Z N
  obtain ⟨a,b,c⟩ := HH K P Z N
  exact ⟨a,b,X.extra_both h K P _ _ A hg hc he' hf' B J
    (hu.imp_right And.right) (hv.imp_right And.right),c⟩

end RegularIndex
end
end Tuza.ColorPlan
