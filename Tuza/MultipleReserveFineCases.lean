import Tuza.MultipleReserveFineShort
import Tuza.MultipleReserveFineShared

/-! # The mixed price for two demands with several short bases -/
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


theorem reserve_zero_fine (hout : i ∈ X.outsiders X.paidSitesAll)
    (hx : (C.exteriorBases s(v,x)).card = 0) :
    X.HeadPrices i (733/8) (733/8) 67 ∨ X.HeadPrices i (751/8) (333/4) 67 ∨
      X.HeadPrices i (183/2) (183/2) 78 ∨ i ∈ X.matchedSites ∧
        (X.HeadPrices i 97 97 67 ∨ X.HeadPrices i (399/4) 90 67 ∨ X.HeadPrices i (385/4) (385/4) 78) := by
  by_cases hs : (C.exteriorBases s(u,x)).card ≤ 1 ∧ C.OnlySingles (tri u v x) s(u,x)
  · by_cases hb : 3 ≤ (C.baseTriangles s(u,x)).card
    · left
      intro K P Z N
      have H := X.claim_mark K P _ _ (X.fine_shared_bill h hinj K P X.paidSitesAll
        (X.reserveSelected Z N) he A hg hx hs.1 hb)
      exact ⟨X.direct_net K P _ _ _ H (fun _ _ _ _ _ => id),X.paid_mark K P _ _ true H le_rfl,
        X.reserve_assisted h hinj K P _ _ he A hg hs.2⟩
    have hb' : (C.baseTriangles s(u,x)).card = 2 := by have := A.bases; omega
    obtain ⟨W,hW⟩ := card_eq_one.mp A.short
    have hw : W ∈ C.basicTriangles s(u,x) := by rw [hW]; simp
    have hy : ((C.exteriorBases s(u,x)).card : ℚ) ≤ 1 := by exact_mod_cast hs.1
    by_cases hp : X.promised i W
    · right; left
      intro K P Z N
      have H := X.claim_mark K P _ _ (X.reserve_small h hinj K P X.paidSitesAll
        (X.reserveSelected Z N) he A hg hx hs.1)
      have J := X.fine_short_paid h hinj K P X.paidSitesAll (X.reserveSelected Z N) he A hg
        (q := 333/4) true hb' hx hs.2 hw (.inl rfl) (by rw [ite_eq_left hp]; linarith only [hy])
      exact ⟨X.direct_net K P _ _ _ H (fun _ _ _ _ _ => id),by simpa using J,
        X.reserve_assisted h hinj K P _ _ he A hg hs.2⟩
    left
    intro K P Z N
    have J := X.fine_short_paid h hinj K P X.paidSitesAll (X.reserveSelected Z N) he A hg
      (q := 733/8) false hb' hx hs.2 hw (.inr hp) (by rw [ite_eq_right hp]; linarith only [hy])
    have H := X.paid_free K P _ _ J (fun _ _ _ _ _ _ => False) (fun _ _ _ _ _ => id)
    exact ⟨by simpa using H,by simpa using X.paid_net K P _ _ true H,
      X.reserve_assisted h hinj K P _ _ he A hg hs.2⟩
  right; right
  by_cases hn : i ∈ X.matchedSites
  case neg =>
    left
    intro K P Z N
    have H := X.claim_mark K P _ _ (X.reserve_lower h hinj K P he A hg hx hs hn hout Z N)
    exact ⟨X.direct_net K P _ _ _ H (fun _ _ _ _ _ => id),X.paid_mark K P _ _ true H le_rfl,
      X.assist_shared K P _ _ (X.shared_partial K P _ _
        (X.multiple_bases h K P _ _ he A hg) le_rfl)⟩
  rcases A.short_kind h with hsg|⟨p,r,B,hp⟩
  case inr =>
    right
    refine ⟨hn,.inr (.inr ?_)⟩
    apply X.equal_heads
    apply X.reserve_of_supply
    apply X.assist_three
    refine X.shared_three ?_ (fun K P _ => X.multiple_bases h K P _ _ he A hg)
    intro K P Z
    apply X.claim_mark
    by_cases hy : (C.exteriorBases s(u,x)).card ≤ 2
    · exact X.reserve_spoke h hinj K P _ _ he A hg B hp hy
    have hb : 3 ≤ (C.baseTriangles s(u,x)).card := by have := (A.counts h hinj).2; omega
    obtain ⟨R,Q,Y,hq,hY,hR⟩ := X.reserve_few h hinj K P X.paidSitesAll (X.selectedRule Z)
      he A hg hx (by omega) (A.few hb).2
    exact ⟨R,Q,Y,hq.trans (by norm_num),hY,hR⟩
  have hy : 2 ≤ (C.exteriorBases s(u,x)).card := by
    by_contra hh
    exact hs ⟨by omega,hsg⟩
  by_cases hb : 3 ≤ (C.baseTriangles s(u,x)).card
  · left
    intro K P Z N
    have H := X.claim_mark K P _ _ (X.reserve_few h hinj K P X.paidSitesAll
      (X.reserveSelected Z N) he A hg hx hy (A.few hb).2)
    exact ⟨X.direct_net K P _ _ _ H (fun _ _ _ _ _ => id),X.paid_mark K P _ _ true H le_rfl,
      X.assist_shared K P _ _ (X.shared_partial K P _ _
        (X.multiple_bases h K P _ _ he A hg) le_rfl)⟩
  right
  refine ⟨hn,?_⟩
  have hb' : (C.baseTriangles s(u,x)).card = 2 := by have := A.bases; omega
  have hy' : (C.exteriorBases s(u,x)).card = 2 := by have := (A.counts h hinj).2; omega
  obtain ⟨W,hW⟩ := card_eq_one.mp A.short
  have hw : W ∈ C.basicTriangles s(u,x) := by rw [hW]; simp
  by_cases hp : X.promised i W
  · right; left
    intro K P Z N
    have H := X.reserve_net_sub K P _ _ Z N (X.reserve_selected Z N)
      (X.direct_net K P _ _ (fun _ _ _ _ _ _ => False) (X.multiple_ordinary h hinj K P Z he A hg)
        (fun _ _ _ _ _ => id))
    have J := X.fine_short_paid h hinj K P X.paidSitesAll (X.reserveSelected Z N) he A hg
      (q := 90) true hb' hx hsg hw (.inl rfl) (by rw [ite_eq_left hp,hy']; norm_num)
    exact ⟨H,by simpa using J,X.reserve_assisted h hinj K P _ _ he A hg hsg⟩
  left
  intro K P Z N
  have J := X.fine_short_paid h hinj K P X.paidSitesAll (X.reserveSelected Z N) he A hg
    (q := 97) false hb' hx hsg hw (.inr hp) (by rw [ite_eq_right hp,hy']; norm_num)
  have H := X.paid_free K P _ _ J (fun _ _ _ _ _ _ => False) (fun _ _ _ _ _ => id)
  exact ⟨by simpa using H,by simpa using X.paid_net K P _ _ true H,
    X.reserve_assisted h hinj K P _ _ he A hg hsg⟩

theorem reserve_fine (hout : i ∈ X.outsiders X.paidSitesAll)
    {α β z d : ℝ} (ha : 1/12 ≤ α) (hb : 1/4 ≤ β) (hz : 5 ≤ z) (hd : 35/4 ≤ z+d) :
    ∃ a b c, (1-α-β)*(a-86) + β*(b-86) + α*(c-86) ≤
      z + (if i ∈ X.matchedSites then d else 0) ∧ X.HeadPrices i a b c := by
  by_cases hx : (C.exteriorBases s(v,x)).card = 0
  · rcases X.reserve_zero_fine h hinj he A hg hout hx with H|H|H|⟨hm,H|H|H⟩
    · exact ⟨_,_,_,by split <;> linarith only [ha,hz,hd],H⟩
    · exact ⟨_,_,_,by split <;> linarith only [ha,hb,hz,hd],H⟩
    · exact ⟨_,_,_,by split <;> linarith only [ha,hz,hd],H⟩
    · exact ⟨_,_,_,by rw [ite_eq_left hm]; linarith only [ha,hd],H⟩
    · exact ⟨_,_,_,by rw [ite_eq_left hm]; linarith only [ha,hb,hd],H⟩
    exact ⟨_,_,_,by rw [ite_eq_left hm]; linarith only [ha,hd],H⟩
  rcases X.reserve_positive_fine h hinj he A hg hout (by omega) with H|H
  · exact ⟨_,_,_,by split <;> linarith only [ha,hz,hd],X.equal_heads H⟩
  exact ⟨_,_,_,by split <;> linarith only [ha,hz,hd],X.equal_heads H⟩

end RegularIndex
end
end Tuza.ColorPlan
