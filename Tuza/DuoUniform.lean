import Tuza.DuoTotals

/-! # Uniform cost of two singleton lists with arbitrary outside policies -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


include h hi in
theorem DuoDuty.same_large (A : C.DuoDuty S T .large) (B : C.DuoDuty S R .large) :
    T = R := by
  have ha : ¬ 9 ≤ Offer.large.price := by decide +kernel
  obtain ⟨f,hf,ht,hA⟩ := A.basic
  obtain ⟨k,hk,hr,hB⟩ := B.basic
  obtain ⟨_,e,g,r,s,D,he⟩ := (hA.resolve_left ha).resolve_right fun h => by cases h.1
  obtain ⟨_,u,v,p,q,E,hu⟩ := (hB.resolve_left ha).resolve_right fun h => by cases h.1
  have heq : e = u := by
    by_contra hn
    obtain ⟨a,ha'⟩ := card_pos.mp (show 0 < (C.exteriorBases u).card by omega)
    obtain ⟨b,H⟩ := base_triangles_nonempty ⟨_,(mem_exteriorBases.mp ha').1⟩
    have hs : C.exteriorBases e ⊆ C.baseTriangles e := fun _ hx => (mem_exteriorBases.mp hx).1
    have hh := (card_le_card hs).trans (at_most_two h hi D.single D.left E.left hn H)
    omega
  subst u
  rw [D.different_face h,mem_insert,mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl|rfl
  · exact False.elim (E.ef rfl)
  · exact card_le_one.mp D.swap.count_first.le _ ht _ hr
  exact False.elim (notMem_empty _ (D.gap ▸ hr))

namespace RegularIndex
open Tuza.Requests
open Credits (bit)
open scoped Classical
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans)
  (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

theorem duo_finish_at {U : Bool → Edges V → Prop} {q : ℚ} {p z : ℝ}
    (H : K.DuoPlan (X.entry i) U q) (B : X.PartialBill K P D L i U p)
    (hz : 86 - q + p ≤ z) : X.MarkClaim K P D L i z := by
  obtain ⟨R,A,hr,_,hq,hc⟩ := H
  refine X.claim_mark K P D L (X.finish_bill K P D L R hr.safe A B hc ?_)
  have hh := (Rat.cast_le (K := ℝ)).mpr hq
  push_cast at hh
  linarith only [hh,hz]

theorem duo_claim_mono {p q : ℝ} (A : X.MarkClaim K P D L i p) (hp : p ≤ q) :
    X.MarkClaim K P D L i q := by
  obtain ⟨R,Q,B,hq,hB,hR⟩ := A
  exact ⟨R,Q,B,hq.trans hp,hB,hR⟩

include h

theorem duo_any_full (ht : T ∈ C.basicTriangles e) (he : e ∈ X.entry i) :
    X.HeadBill K P D L i T 18 := by
  obtain ⟨ht,f,hf,r,_,rfl⟩ := C.mem_basicTriangles.mp ht
  let Y : Gate (ContactIndex V) := fun b _ => b = true
  let A : SplitPurchase V := Tuza.Requests.buy (fun b s c => Y b s ∧ act e f c) e
  refine ⟨X.noRequests,fun _ => A,?_,?_⟩
  · have hy : units Y = 72 := by
      rw [units,branches (fun b => 𝔼 s, bit (Y b s))]
      norm_num [Y]
    have hA : Tuza.Requests.bill A = 18 := by
      unfold A
      rw [bill_buy,gate_bill,hy,Tuza.Requests.activation ht]
      norm_num
    simp [hA,X.no_orders P]
  rintro _ _ _ _ _ _ _ _ _ _ hu hs ⟨rfl,rfl⟩
  have ha := BlockKit.unpaid_act hu (C.single_edge_blue h.feasible (X.entry_single i) he)
    (C.nonbase_blue hf)
  exact False.elim (disjoint_left.mp hs (by simp : e ∈ _) (mem_buy ⟨rfl,ha⟩))

include hi

theorem duo_uniform (A : C.ShortDuo (X.entry i) e f g r t)
    (hn : ¬ C.IndependentList (X.entry i)) (hr : X.ScarceOpposite i) :
    X.MarkClaim K P D L i 107 := by
  have hf {T o} (H : C.DuoDuty (X.entry i) T o) : X.HeadBill K P D L i T 18 := by
    obtain ⟨e,he,ht,_⟩ := H.basic
    exact X.duo_any_full h K P D L ht he
  cases A.outcome h hi K hn with
  | stop H =>
    exact X.duo_finish_at K P D L H (X.empty_bill K P D L i) (by norm_num)
  | @one T o B H =>
    have hv : 6 ≤ o.price := by cases o <;> decide +kernel
    have hh := (Rat.cast_le (K := ℝ)).mpr hv
    exact X.duo_finish_at K P D L H (hf B) (by push_cast at hh; linarith only [hh])
  | @two T R o B E H =>
    by_cases he : o = .large
    · subst o
      obtain rfl := B.same_large h hi E
      have hh : X.PartialBill K P D L i (bothRequests T T) 18 := by
        have hh : bothRequests T T = halfRequest T := by funext b U; simp [bothRequests]
        rw [hh]
        exact hf B
      exact X.duo_finish_at K P D L H hh (by norm_num [Offer.price,Offer.units])
    have hv : 15 ≤ 2 * o.price := by cases o <;> first | contradiction | decide +kernel
    have hh := (Rat.cast_le (K := ℝ)).mpr hv
    exact X.duo_finish_at K P D L H (X.join_bill K P D L (hf B) (hf E))
      (by push_cast at hh ⊢; linarith only [hh])
  | pattern H =>
    obtain ⟨_,_,B,hT,hR⟩ := H
    exact X.duo_claim_mono K P D L
      (X.outer_mark h K P D L (X.outer_P h hi P D L B hT hR) hr) (by norm_num)
  | prime H =>
    exact X.duo_claim_mono K P D L (X.duo_prime_claim h hi K P D L H hr) (by norm_num)

end RegularIndex
end
end Tuza.ColorPlan
