import Tuza.MultipleReserveTail

/-! # Three simultaneous prices when the long exterior list is empty -/
namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {o u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open FullCut
variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
  {U : Bool → Edges V → Prop} {P Q : ℚ} {N M : ℕ}


namespace RegularIndex
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) {i : Fin (singleCount F)} {E : Finset (Edges V)}

open MultipleLengths
variable (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅)

include he A h hinj hg


theorem reserve_spoke (B : C.Primary s(u,x) p r) (hb : C.OrdinarySpoke p)
    (hy : (C.exteriorBases s(u,x)).card ≤ 2) :
    X.MarkPageBill K P D L i (385/4) := by
  have hs := A.spoke_users h B hb
  rw [←he] at hs
  obtain ⟨R,hr,hfee,hd⟩ := conditional_site h.feasible (X.entry_single i) hs
  let Z : (V → Bool) → Edges V := fun c => if act s(u,x) p c then {s(u,x)} else ∅
  have hz : 72 * (𝔼 c, ((Z c).card : ℚ)) = 18 := by
    have hh (c) : ((Z c).card : ℚ) = bit (act s(u,x) p c) := by
      by_cases hx : act s(u,x) p c <;> simp [Z,hx]
    simp_rw [hh]
    change 72 * mass (act s(u,x) p) = _
    rw [Tuza.Requests.activation B.triangle]; norm_num
  obtain ⟨Y,_,hq,hY⟩ := duo_purchase h.feasible A.single (A.arms h).1 (C.basic_sub_full _)
  rw [A.two,show 72 * rate 2 = 27 by decide +kernel] at hq
  obtain ⟨M,hM,hm⟩ := A.home h hinj hg K
  refine X.finish_bill K P D L R hr.safe (fun b σ c => if b then Y c ∪ Z c else M c σ)
    (X.empty_bill K P D L i) ?_ ?_
  · rintro (_|_) σ c T e k I hD hn hdis
    · rw [he] at I hD
      exact False.elim (hM c σ T e k I hD hn hdis)
    rw [he] at I
    change Disjoint T (Y c ∪ Z c) at hdis
    have hx := (I.at_outer h.feasible hn).1
    rcases where_paid hg I with rfl|rfl
    · have hi : ¬act s(u,x) p c := fun H => disjoint_left.mp hdis I.demand_mem
        (mem_union_right _ (by simp [Z,H]))
      rcases hx with hx|hx
      · obtain rfl := B.singleton A.short (I.basic hx)
        exact False.elim (hi (BlockKit.unpaid_act hn I.2.2.2.1 B.trial.blue))
      exact .inl (hd K σ c T (I.option hx) hn hi)
    have ht := I.basic (hx.resolve_right fun H =>
      notMem_empty _ ((A.spoke_no_outer h hinj B hb) ▸ mem_exteriorOptions.mpr H))
    exact (hY K σ c T ht hn (hdis.mono_right subset_union_left)).elim
  have hh : (𝔼 c, ((Y c ∪ Z c).card : ℚ)) ≤
      (𝔼 c, ((Y c).card : ℚ)) + (𝔼 c, ((Z c).card : ℚ)) := by
    rw [←expect_add_distrib]
    exact expect_le_expect fun c _ => by exact_mod_cast card_union_le _ _
  have hy' : ((C.exteriorBases s(u,x)).card : ℚ) ≤ 2 := by exact_mod_cast hy
  simp only [markBill,Bool.false_eq_true,↓reduceIte,Fintype.expect_const,add_zero]
  have hh' : 72 * (𝔼 c, ((Y c ∪ Z c).card : ℚ)) + 44 * (𝔼 c, 𝔼 σ, ((M c σ).card : ℚ))
      + R.fee ≤ 385/4 := by
    rw [hfee]
    linarith only [hh,hq,hz,hy',hm,tail_cap C s(v,x) s(u,x)]
  simpa using (Rat.cast_le (K := ℝ)).mpr hh'

theorem reserve_clear (hb : (C.baseTriangles s(u,x)).card = 2)
    (hx : (C.exteriorBases s(v,x)).card = 0)
    (hs : C.OnlySingles (tri u v x) s(u,x))
    (hc : X.AllowedHeads i (C.basicTriangles s(u,x))) :
    X.ThreePrices i 97 97 67 := by
  apply X.shared_three _ (fun K P _ => X.reserve_short_sharing h hinj K P _ _ he A hg hs hc)
  intro K P Z
  apply X.claim_mark
  have hh : X.PartialBill K P X.paidSitesAll (X.selectedRule Z) i
      (fun _ U => U ∈ C.basicTriangles s(u,x)) 18 := by
    obtain ⟨T,ht⟩ := card_eq_one.mp A.short
    have hm : T ∈ C.basicTriangles s(u,x) := by rw [ht]; simp
    simp only [ht,mem_singleton]
    exact X.both_single h hinj K P _ _ hm (by rw [he]; exact (A.arms h).2.1)
      (by rw [he]; exact hs _ hm) (hc _ hm)
  simpa only [show (79:ℝ)+18=97 by norm_num] using X.reserve_bill h K P _ _ he A hg hb hx hs hh

theorem reserve_zero_cases (hx : (C.exteriorBases s(v,x)).card = 0) :
    X.ThreePrices i 97 97 67 ∨ X.ThreePrices i (385/4) (385/4) 78 ∨
    (C.baseTriangles s(u,x)).card = 2 ∧ (C.exteriorBases s(u,x)).card = 2 ∧
      (∀ T ∈ C.basicTriangles s(u,x), X.dispDuty T) ∧
      (∀ T ∈ C.basicTriangles s(v,x), X.DuoBlocks i T) := by
  have H (J : ∀ K P (Z : C.KLabels X.shortMembers),
      X.MarkPageBill K P X.paidSitesAll (X.selectedRule Z) i (385/4)) :
      X.ThreePrices i (385/4) (385/4) 78 :=
    X.shared_three (fun K P Z => X.claim_mark K P _ _ (J K P Z))
      (fun K P _ => X.multiple_bases h K P _ _ he A hg)
  by_cases hy : (C.exteriorBases s(u,x)).card ≤ 1
  · right; left
    apply H; intro K P Z
    obtain ⟨R,Q,Y,hq,hY,hR⟩ := X.reserve_small h hinj K P X.paidSitesAll (X.selectedRule Z) he A hg hx hy
    exact ⟨R,Q,Y,hq.trans (by norm_num),hY,hR⟩
  by_cases hb : 3 ≤ (C.baseTriangles s(u,x)).card
  · right; left
    apply H; intro K P Z
    obtain ⟨R,Q,Y,hq,hY,hR⟩ := X.reserve_few h hinj K P X.paidSitesAll (X.selectedRule Z) he A hg
      hx (by omega) (A.few hb).2
    exact ⟨R,Q,Y,hq.trans (by norm_num),hY,hR⟩
  have hb' : (C.baseTriangles s(u,x)).card = 2 := by have := A.bases; omega
  have hy' : (C.exteriorBases s(u,x)).card = 2 := by have := (A.counts h hinj).2; omega
  rcases A.short_kind h with hs|⟨p,r,B,hp⟩
  case inr => exact .inr (.inl (H (fun K P _ => X.reserve_spoke h hinj K P _ _ he A hg B hp hy'.le)))
  by_cases hc : X.AllowedHeads i (C.basicTriangles s(u,x))
  · exact .inl (X.reserve_clear h hinj he A hg hb' hx hs hc)
  right
  by_cases ho : ∀ T ∈ C.basicTriangles s(v,x), X.DuoBlocks i T
  · exact .inr ⟨hb',hy',X.reserve_duty h A hc,ho⟩
  push Not at ho
  left; apply H; intro K P Z
  obtain ⟨R,Q,Y,hq,hY,hR⟩ := X.reserve_open h hinj K P he A hg hx hy'.ge hy'.le Z ho
  exact ⟨R,Q,Y,hq.trans (by norm_num),hY,hR⟩

theorem reserve_zero_price (hx : (C.exteriorBases s(v,x)).card = 0) :
    X.ThreePrices i (399/4) 97 78 := by
  intro K P Z
  refine ⟨X.multiple_ordinary h hinj K P Z he A hg,?_,
    X.shared_partial K P _ _ (X.multiple_bases h K P _ _ he A hg) le_rfl⟩
  rcases X.reserve_zero_cases h hinj he A hg hx with H|H|⟨hb,hy,hd,_⟩
  · exact (H K P Z).2.1
  · exact X.tail_mark K P _ _ (H K P Z).1 (by norm_num)
  obtain ⟨Y,hY,hy⟩ := reserve_heads h A hx hy.le
  simpa only [show ((117/2+77/2 : ℚ) : ℝ) = 97 by norm_num] using
    X.reserve_disposed h K P X.paidSitesAll (X.selectedRule Z) he A hg hb hd hY hy

end RegularIndex
end
end Tuza.ColorPlan
