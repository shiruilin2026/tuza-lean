import Tuza.Draft21TeamJoin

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


variable (A : X.DraftFamily K (late X))

open DraftFamily

include h hi in
theorem paid_rows (ha : clearScarce X K A) :
    ∃ (B : JointDraw V → Coin V → C.MarkBuy) (z : JointDraw V → Coin V → C.MarkTally)
      (M : X.Orders),
      (∀ w s, C.MarkBound (B w s) (z w s) 21 (6 * packingNumber G)) ∧
      (∀ w s E, Honors K E (allClaims X K A) →
        serves X K L (opposite21 X K A h hi) A.tickets w s
          (fun b σ c => E b σ c ∪ B w s b σ c) M) ∧
      (𝔼 w, 𝔼 s, (C.tallyWeight (z w s) + X.totalOrders P M)) +
        fees X A.tickets + reserveY X K L A ≤ 86 * (late X).card := by
  obtain ⟨D,hd⟩ := TicketSheet.make h.feasible A.note (A.note_inj h)
  have H : A.Registered D := by
    refine ⟨fun a => ⟨a,by rw [hd]⟩,?_⟩
    intro i j hj
    rw [hd] at hj
    exact ((A.simple j).1 hj).elim
  obtain ⟨Q,Y,u,hs,hp,hq⟩ := (defer X K A h hi).regular h hi P (late_outside X) H D.plain
  obtain ⟨Z,v,hl,hv,hc⟩ := pagePool X h hi K L A
  refine ⟨fun w s b σ c => Y s b σ c ∪ Z w s b σ c,
    fun w s b σ c => u s b σ c + v w s b σ c,Q,?_,?_,?_⟩
  · intro w s
    have hn := card_le_univ (late X)
    rw [Fintype.card_fin] at hn
    have he : (late X).card ≤ packingNumber G := hn.trans
      ((show singleCount F ≤ F.card from Nat.sub_le _ _).trans
        (h.feasible.card_le_nu (triangles_triple G)))
    exact ((hs.localCount s).union (hl w s)).relax le_rfl
      (by linarith only [show ((late X).card : ℝ) ≤ packingNumber G by exact_mod_cast he])
  · intro w s E hE b σ c j hj T e k I hdu hn hm
    let i : late X := ⟨j,hj⟩
    obtain ⟨hE',hB⟩ := disjoint_union_right.mp hm
    obtain ⟨hy,hz⟩ := disjoint_union_right.mp hB
    rcases hs.protected_hits i b σ c s T e k I (due_key X L _ I hdu) hn with
      hhit|⟨a,he,hr⟩|⟨rfl,hb,hg⟩
    · cases b
      · exact (hhit hy).elim
      obtain ⟨x,hx,hy',_⟩ := hhit
      exact (disjoint_left.mp hy hx hy').elim
    · rw [hd] at he hr
      exact .inl (A.claim he hr)
    by_cases ht : X.ToRegular i T
    · exact .inr ⟨ht,hq i T hb.1⟩
    have hh : ¬(defer X K A h hi).gate i T true s := by simpa [Permissions.route,ht] using hg
    rcases dispatcher X h hi K L A ha I hdu hb ht hh with hw|hw
    · exact (hc i T hb.1 w s σ c hw hn hz).elim
    exact (hE true σ c T (.inr ⟨rfl,i,hb.1,hw⟩) hn hE').elim
  rw [fees,A.tickets_total]
  simp only [tally_add,expect_add_distrib,Fintype.expect_const]
  linarith only [hp,hv]

include h hi in
theorem paid21YK [Nonempty V] (ha : clearScarce X K A) :
    ∃ B : X.Balanced K P,
      Cut.IntegerBill 21 (15 * packingNumber G) (fun x => B.rule.count true (Cut.color x)) := by
  obtain ⟨L⟩ := labels X
  let U := opposite21 X K A h hi
  obtain ⟨B,z,M,hz,hB,hb⟩ := paid_rows X h hi K P L A ha
  obtain ⟨Q,Y,u,hu,hy,hd⟩ := average X h hi P (early X) (supply X L U)
    (supply_ok X h L U (long21 X h hi K A))
    (fun _ ht => early_sub X ht) (fun _ ht => (mem_filter.mp (mem_sdiff.mp ht).1).2)
  obtain ⟨E,v,hv,hc,he⟩ := retained X h hi K
  obtain ⟨q,hq,hq'⟩ := paid_team X h hi K P L A
  have hav :
      (𝔼 w, (((𝔼 s, C.tallyWeight (u w s)) + X.totalOrders P (Q w)) +
       q w + (𝔼 s, (C.tallyWeight (z w s) + X.totalOrders P M)))) ≤
      86 * (early X).card + 86 * (team X).card + 86 * (late X).card + 14 * C.release.card := by
    rw [expect_add_distrib,expect_add_distrib]
    linarith only [hy,hq,hb]
  obtain ⟨w,_,hw⟩ := exists_le_of_expect_le univ_nonempty hav
  obtain ⟨D,R,a,hl,ht,hp,hr⟩ := hq' w
  have hm :
      (𝔼 s, (C.tallyWeight (u w s) + (C.tallyWeight (z w s) + X.totalOrders P M))) ≤
      86 * (early X).card + 86 * (team X).card + 86 * (late X).card + 14 * C.release.card -
        X.totalOrders P (Q w) - q w := by
    rw [expect_add_distrib]
    linarith only [hw]
  obtain ⟨s,_,hs⟩ := exists_le_of_expect_le univ_nonempty hm
  have hp' : Honors K D (X.claimList (late X) A.tickets) :=
    fun b σ c T hh => hp b σ c T (.inl hh)
  have hh := all_routes X h hi K L U A.tickets he (hd w) hr hp' (hB w s D hp)
  have hdup (R S T : Edges V) : R ∪ S ∪ (S ∪ T) = R ∪ S ∪ T := by
    ext e
    simp only [mem_union]
    tauto
  simp only [hdup] at hh
  have hn :
      ((X.further \ X.unsettled).card : ℝ) + (early X).card + 3 * packingNumber G +
        6 * packingNumber G ≤ 10 * packingNumber G := by
    linarith only [first_terms X h]
  have hv' := (((hv.union (hu w s)).union hl).union (hz w s)).relax le_rfl hn
  have ht' := finish X h hi K P hh hv' (by
    rw [tally_add,tally_add,tally_add]
    linarith only [hs,hc,ht,sum_budget X h hi,merge_cost X P (Q w) R,
      merge_cost X P (merge X (Q w) R) M])
  norm_num at ht'
  exact ht'

end Draft14
end
end Tuza.ColorPlan.RegularIndex

