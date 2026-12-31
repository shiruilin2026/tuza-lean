import Tuza.MultipleTransfer

/-! # A low site can pay every permitted transfer at the 9.75 rate (§16) -/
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
variable (M : Contract C)
    (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅)
    (hm : ∀ w s b c T, ¬M i w s b c T) (hs : X.ProtectedEnds D M i)
    (hp : ∀ T ∈ E, X.SponsoredHead D M T)
    (ht : ∀ T ∈ E, C.TransferAt (X.entry i) T)
include h hinj he A hg hm hs hp ht

theorem multiple_sender (hx : (C.exteriorBases s(v,x)).card ≤ 1)
    (hy : (C.exteriorBases s(u,x)).card ≤ 2) :
    X.NetClaim K P D L M i (86 - ((tollSum E s(v,x) C + tollSum E s(u,x) C : ℚ) : ℝ)) := by
  by_cases hx' : (C.exteriorBases s(v,x)).card = 0
  case neg =>
    have hE : E = ∅ := eq_empty_of_forall_notMem fun T hT =>
      hx' (A.sending_zero h hinj (he ▸ ht T hT))
    simp only [hE,tollSum,toll,notMem_empty,↓reduceIte,sum_const_zero,
      add_zero,Rat.cast_zero,sub_zero]
    exact X.multiple_prepaid_low h hinj K P D L M he A hg hm hs hy le_rfl (by omega)
  obtain ⟨T,R,Y,Z,hl,H⟩ := list_payment h A.single (A.arms h).1 A.two
  have hT := X.long_end h D M he A hs (T := T) (by rw [hl]; simp)
  have hR := X.long_end h D M he A hs (T := R) (by rw [hl]; simp)
  have h1 := X.pair_with_toll D L M hp hT hR H.distinct hl
  have h2 := tail_cap C s(v,x) s(u,x)
  have hy' : ((C.exteriorBases s(u,x)).card : ℚ) ≤ 2 := by exact_mod_cast hy
  rcases A.short_kind h with hS|⟨p,r,B,hb⟩
  · obtain ⟨W,hw⟩ := card_eq_one.mp A.short
    have hw' : W ∈ C.basicTriangles s(u,x) := by rw [hw]; simp
    have h3 := X.one_with_toll D L M hp (i := i) (T := W)
      (hs _ (by rw [he]; exact (A.arms h).2.1) _ hw' (by rw [he]; exact hS _ hw'))
    have hc : C.sideCount s(v,x) s(u,x) ≤ 2 := by
      rw [sideCount,card_exteriorOptions A.single (A.arms h).1,card_exteriorOptions A.single (A.arms h).2.1,
        hx',Nat.cast_zero,zero_add]
      exact hy'
    have hw'' : tollSum E s(u,x) C = toll E W := by rw [tollSum,hw,sum_singleton]
    have hq : X.lowCost D L M i s(v,x) s(u,x) T R W +
        (tollSum E s(v,x) C + tollSum E s(u,x) C) ≤ 86 := by
      unfold lowCost
      linarith only [h1,h2,h3,hc,hw'']
    refine X.net_raise K P D L M (X.low_net h hinj K P D L M he A hg hS hl H hw hm) ?_
    have hq' := (Rat.cast_le (K := ℝ)).mpr hq
    rw [Rat.cast_add,Rat.cast_ofNat] at hq'
    exact le_sub_iff_add_le.mpr hq'
  have h3 : tollSum E s(u,x) C = 0 := toll_absent fun W hw hW =>
    A.disputed_spoke h B hb hw (he ▸ ht W hW)
  apply X.spoke_net h hinj K P D L M he A hg B hb hl H hm
  rw [h3,add_zero]
  by_cases hy'' : 2 ≤ (C.exteriorBases s(u,x)).card
  · have h4 : tollSum E s(v,x) C = 0 := toll_absent fun W hw hW =>
      A.sending_short h hinj hy'' hw (he ▸ ht W hW)
    linarith only [h2,hy',h4,X.protected_pair D L M hT hR H.distinct]
  have hy₁ : ((C.exteriorBases s(u,x)).card : ℚ) ≤ 1 := by
    exact_mod_cast (show (C.exteriorBases s(u,x)).card ≤ 1 by omega)
  linarith only [h1,h2,hy₁]

end RegularIndex
end
end Tuza.ColorPlan
