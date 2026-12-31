import Tuza.Direct22Earlier

/-! ## §22. Choices away from calls and pairs, fixed before the K prepayments -/
namespace Tuza.ColorPlan.RegularIndex.Direct22
open Finset Sym2 FullCut Tuza.Requests Tickets
open Draft14 (Coin)
open MultipleRow (Head16 chance16 trigger16 billed16 heads16 total16 price16 triggered16)
open Credits (bit)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T R W : Edges V}
    {f g m a p e l r : Sym2 V} {X : C.RegularIndex}
    {i : Fin (singleCount F)} {K : C.BlockKit}
    {σ : C.B → Fin 3} {c : V → Bool} {b : Bool} {U : C.MarkBuy}


open Draft14 Draft14.Direct20 Draft19
namespace Groups
variable {L : Groups X}

open Credits.Priority (key)
open Tuza.Requests (Offer)
variable {o o' : Offer} {t d k u l' n : Sym2 V}
    {i' : Fin (singleCount F)} {w : JointDraw V} {s : Coin V}

namespace Registry

variable {R : Registry L} {P : X.Plans} {W₀ : Wire X} {v₀ : JointDraw V → Supply F}
    {long : Fin (singleCount F) → Edges V → Prop}
namespace Outside
variable (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (hc : ¬ Nonempty (Call X T)) (ho : OneEnd X T)
    (hs : L.ForEarly v₀) (hv : validLong X long)
include h hi hc ho hs

theorem short_rule (ht : L.sent T) :
    ∃ (N : Tuza.Requests.Neighbor) (Q : X.Orders), ¬needsE N ∧
      X.totalOrders P Q ≤ (L.grant (fun _ => N) T : ℝ) ∧
      ∀ (W₀ : Wire X) w s b (i : Fin (singleCount F)), i ∈ late X →
        (W₀.policy h).owed P v₀ long w s i T b → ∀ m,
        L.Sends (X.entry i) T m → ¬(m.rule N).policy.granted b (s T) →
        X.ToRegular i T ∧ X.fulfills i T Q b := by
  obtain ⟨z,hz,_⟩ := sent_source h ht
  obtain ⟨N,Q,hn,hQ,hm⟩ := send (P := P) (long := long) h hi hc hs hz (ho z hz) z.join z.eq ht
  refine ⟨N,Q,hn,by rw [grant,ite_eq_left ht]; exact hQ _,?_⟩
  intro W₀ w s b i hi' hd m hsend hg
  obtain ⟨y,rfl⟩ := hsend.ends h
  obtain rfl := single_owner h ho z hz y hi'
  exact hm _ _ _ _ m hd hg

theorem rule :
    ∃ (N : Tuza.Requests.Neighbor) (Q : X.Orders), ¬needsE N ∧
      X.totalOrders P Q ≤ (L.grant (fun _ => N) T : ℝ) ∧
      ∀ (W₀ : Wire X) w s b (i : Fin (singleCount F)), i ∈ late X →
        (W₀.policy h).owed P v₀ long w s i T b → ∀ m,
        L.Sends (X.entry i) T m → ¬(m.rule N).policy.granted b (s T) →
        X.ToRegular i T ∧ X.fulfills i T Q b := by
  by_cases ht : L.sent T
  · exact short_rule h hi hc ho hs ht
  exact ⟨.ordinary,X.noRequests,by simp [needsE],by simp [grant,ht,X.no_orders],
    fun _ _ _ _ _ _ _ _ hh => False.elim (ht ⟨_,_,hh⟩)⟩

include hv
theorem choose_move (a : L.other) :
    ∃ x : Move V, ((R.row a).port T).legal x ∧ x.fee = 0 ∧
      ∀ (W₀ : Wire X) w s, (W₀.policy h).owed P v₀ long w s (L.siteNo a) T true →
        ¬ X.ToRegular (L.siteNo a) T → ((R.row a).port T).active → x.gate w s := by
  by_cases ha : ((R.row a).port T).active
  case neg => exact ⟨blank,closed_legal _ ha,rfl,fun _ _ _ _ _ hh => (ha hh).elim⟩
  obtain ⟨z,hz⟩ := Port.ends h hi ha
  have J : C.PriorityJoin (X.entry (L.siteNo a)) (X.entry z.j) z.f z.g z.r := by
    rw [←hz]; exact z.join
  have hm : X.entry (L.siteNo a) ∈ L.other := by rw [L.siteEntry];exact a.property
  obtain ⟨x,hx,hp,hg⟩ := move (P := P) h hi hc hs hv (L.siteLate a)
    (ho z (by rw [hz];exact L.siteLate a)) J z.eq hm ha
  exact ⟨x,hx,hp,fun _ _ _ hd hr _ => hg _ _ _ hd hr⟩

end Outside
end Registry
end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
