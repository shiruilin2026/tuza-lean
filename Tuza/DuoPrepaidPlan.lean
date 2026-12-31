import Tuza.DuoBest
import Tuza.MultiplePrepaid

/-! # Using head sponsorship with either of the two old contacts -/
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


namespace RegularIndex
open Tuza.Requests
open Credits (bit)
open scoped Classical
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans)
  (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable (M : Contract C) {p' q' : ℝ} {U W' : Bool → Edges V → Prop}


theorem duo_plan_net {p : ℚ} (H : K.DuoPlan (X.entry i) U p)
    (B : X.PartialBill K P D L i W' p')
    (hu : ∀ b T, U b T → W' b T ∨ b = true ∧ X.SponsoredHead D M T)
    (hm : ∀ w s b c T, ¬M i w s b c T) (hp : 86 - p + p' ≤ q') :
    X.NetClaim K P D L M i q' := by
  obtain ⟨R,Y,hr,_,hh,hY⟩ := H
  refine ⟨R,X.fixed_charge K P D L M R.netFee R hr Y B (fun w s b c T h => (hm w s b c T h).elim)
    (fun _ _ _ _ _ _ I hd hn hs => (hY _ _ _ _ _ _ I hd hn hs).imp_right (hu _ _)) ?_⟩
  have hh' := (Rat.cast_le (K:=ℝ)).mpr hh
  have hn := (Rat.cast_le (K:=ℝ)).mpr R.net_le
  push_cast at hh'
  linarith only [hh',hp,hn]

theorem duo_off (T : Edges V) (b : Bool) (W : Edges V) (hb : halfRequest T b W) :
    X.offHead D M {T} b W ∨ b = true ∧ X.SponsoredHead D M W := by
  obtain ⟨rfl,rfl⟩ := hb
  by_cases hs : X.SponsoredHead D M W
  · exact .inr ⟨rfl,hs⟩
  exact .inl ⟨rfl,mem_singleton_self _,hs⟩

include h hi

theorem duo_net_one {p : ℚ} (B : C.DuoDuty (X.entry i) T o)
    (H : K.DuoPlan (X.entry i) (halfRequest T) p)
    (hm : ∀ w s b c T, ¬M i w s b c T) (hs : X.ProtectedEnds D M i)
    (hp : 86 - p + 9 ≤ q') : X.NetClaim K P D L M i q' := by
  obtain ⟨e,he,ht,_⟩ := B.basic
  refine X.duo_plan_net K P D L M H (X.one_due h hi K P D L M he ht B.partner)
    (X.duo_off D M T) hm ?_
  have hh := (Rat.cast_le (K:=ℝ)).mpr (X.protected_single D L M (i:=i) (T:=T)
    (hs _ he _ ht B.partner))
  push_cast at hh
  linarith only [hh,hp]

theorem duo_net_two {p : ℚ} (B : C.DuoDuty (X.entry i) T o) (E : C.DuoDuty (X.entry i) R o)
    (H : K.DuoPlan (X.entry i) (bothRequests T R) p)
    (hm : ∀ w s b c T, ¬M i w s b c T) (hs : X.ProtectedEnds D M i)
    (hp : 86 - p + 18 ≤ q') : X.NetClaim K P D L M i q' := by
  obtain ⟨e,he,ht,_⟩ := B.basic
  obtain ⟨f,hf,hr,_⟩ := E.basic
  refine X.duo_plan_net K P D L M H (X.join_bill K P D L
    (X.one_due h hi K P D L M he ht B.partner) (X.one_due h hi K P D L M hf hr E.partner)) ?_ hm ?_
  · rintro b W (hx|hx)
    · exact (X.duo_off D M T b W hx).imp_left Or.inl
    exact (X.duo_off D M R b W hx).imp_left Or.inr
  have hh := (Rat.cast_le (K:=ℝ)).mpr (X.protected_single D L M (i:=i) (T:=T)
    (hs _ he _ ht B.partner))
  have hu := (Rat.cast_le (K:=ℝ)).mpr (X.protected_single D L M (i:=i) (T:=R)
    (hs _ hf _ hr E.partner))
  push_cast at hh hu
  linarith only [hh,hu,hp]

end RegularIndex
end
end Tuza.ColorPlan
