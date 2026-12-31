import Tuza.DuoCommonCover

/-! # A sharper uniform estimate from the doubled options -/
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


variable {α x y z w u v : V}
open Tuza.Requests
open scoped Classical

namespace RegularIndex
open Tuza.Requests
open Credits (bit)
open scoped Classical
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans)
  (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

include h hi

theorem duo_double_direct (A : C.ShortDuo (X.entry i) e f g r t) (hr : r ≠ t)
    (M : C.DuoDouble (X.entry i)) : X.MarkClaim K P D L i (419/4) := by
  obtain ⟨α,x,y,u,v,_,rfl,rfl,W⟩ := A.orient_doubled h hr M
  have hg := A.vacant_two h hi hr (W.has_left h.feasible) (W.swap.has_left h.feasible)
  obtain ⟨p,B⟩ := A.first.basic.primary
  obtain ⟨q,E⟩ := A.second.basic.primary
  obtain ⟨Y,hY,hy⟩ := (A.empty_tail h K hg).home_at
  let Z : C.MarkBuy := fun b σ c => if b then DoubleOption.purchase α x y u v p q c else Y c σ
  refine ⟨TicketSite.nil C A.single,fun _ => X.noRequests,fun _ _ => Z,?_,?_,
    fun j => False.elim (notMem_empty _ j.property)⟩
  · have hp : markBill (C := C) Z ≤ 419/4 := by
      simp only [Z,markBill,↓reduceIte,Bool.false_eq_true,Fintype.expect_const]
      linarith only [hy,W.cost h B E hr]
    simpa only [Fintype.expect_const,X.no_orders P,TicketSite.nil_fee,zero_add,Rat.cast_zero,
      add_zero,Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hp
  intro w b σ c s T d k I hd hn hs
  exfalso
  cases b
  · exact hY c σ T d k I hd hn hs
  change Disjoint T (DoubleOption.purchase α x y u v p q c) at hs
  have hm := I.2.2.1
  rw [A.different_face h,mem_insert,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl
  · exact W.cover h hi B q A I hn hs
  · rw [DoubleOption.purchase_swap] at hs
    exact W.swap.cover h hi E p A.swap I hn hs
  exact notMem_empty _ (hg ▸ I.full)

theorem duo_tight (A : C.ShortDuo (X.entry i) e f g r t)
    (hn : ¬ C.IndependentList (X.entry i)) :
    X.MarkClaim K P D L i (419/4) := by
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
    by_cases hd : o = .doubled
    · subst o
      by_cases hr : r = t
      · subst t
        exact X.duo_finish_at K P D L H (X.duo_common_direct h K P D L A B E)
          (by norm_num [Offer.price,Offer.units])
      obtain ⟨_,_,_,hh⟩ := B.basic
      have ha : ¬9 ≤ Offer.doubled.price := by decide +kernel
      exact X.duo_double_direct h hi K P D L A hr
        (((hh.resolve_left ha).resolve_left (fun h => by cases h.1)).2)
    have hv : 18 ≤ 2 * o.price := by cases o <;> first | contradiction | decide +kernel
    have hh := (Rat.cast_le (K := ℝ)).mpr hv
    exact X.duo_finish_at K P D L H (X.join_bill K P D L (hf B) (hf E))
      (by push_cast at hh ⊢; linarith only [hh])
  | pattern H =>
    obtain ⟨_,_,B,_⟩ := H
    obtain ⟨e,r,he,J,hJ⟩ := B.rules
    exact X.pair_and_long K P D L he J hJ (by norm_num)
  | prime H =>
    obtain ⟨T,A',R⟩ := H.light h hi K
    exact X.duo_finish_at K P D L R (hf A') (by norm_num [Offer.price,Offer.units])

end RegularIndex
end
end Tuza.ColorPlan

