import Tuza.MultipleNet

/-! # Cost of an individual low site with a single opposite on the short arm (§16) -/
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

def lowCost (i : Fin (singleCount F)) (f g : Sym2 V) (T R W : Edges V) : ℚ :=
  tailPrice C f g + C.sideCount f g * (13/2) + X.pairDue D L M i T R + X.oneDue D L M i W

def NoIncoming (_X : C.RegularIndex) (M : Contract C) (i : Fin (singleCount F)) : Prop :=
  ∀ w s b c T, ¬M i w s b c T

include h hinj in
theorem low_net {Y Z : Event V} (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅) (hs : C.OnlySingles (tri u v x) s(u,x))
    (hl : C.basicTriangles s(v,x) = {T,R}) (H : C.PaymentPair T R s(v,x) Y Z)
    (hw : C.basicTriangles s(u,x) = {W})
    (hm : X.NoIncoming M i) :
    X.NetClaim K P D L M i (↑(X.lowCost D L M i s(v,x) s(u,x) T R W) : ℝ) := by
  obtain ⟨hf,hj,_⟩ := A.arms h
  have H₁ := X.pair_due h hinj K P D L M (he.symm ▸ hf : s(v,x) ∈ X.entry i)
    (by rw [hl]; simp) (by rw [hl]; simp) (by rw [he]; exact A.paid_long h) H
  have ht : W ∈ C.basicTriangles s(u,x) := by rw [hw]; simp
  have H₂ := X.one_due h hinj K P D L M (he.symm ▸ hj : s(u,x) ∈ X.entry i) ht
    (by rw [he]; exact hs _ ht)
  have hc := A.light_set h hs
  rw [←he] at hc
  obtain ⟨R',hc',hr,_,hd⟩ := TicketSite.light_receipt h.feasible (X.entry_single i) hc.1
  refine ⟨R',X.fixed_home K P D L M R'.netFee he R' hr (fun _ => ∅) (A.home h hinj hg K)
    (X.join_bill K P D L H₁ H₂) ?_ ?_ ?_⟩
  · exact fun w s b c T hT => (hm w s b c T hT).elim
  · intro σ c T e k I hn hu ha
    by_cases hs : X.SponsoredHead D M T
    · exact .inr (.inr hs)
    have hh := (I.at_outer h.feasible hu).1
    rcases where_paid hg I with rfl|rfl
    · rcases hh with hh|hh
      · exact .inr (.inl (.inr ⟨rfl,hw ▸ I.basic hh,hs⟩))
      exact .inl (hd K σ c T (mem_union_right _ (I.option hh)) hu)
    rcases hh with hh|hh
    · exact .inr (.inl (.inl ⟨rfl,hl ▸ I.basic hh,hs⟩))
    exact .inl (hd K σ c T (mem_union_left _ (I.option hh)) hu)
  have hp : R'.netFee ≤ C.sideCount s(v,x) s(u,x) * (13/2) := by
    apply hr.net_cap.trans
    rw [hc']
    exact mul_le_mul_of_nonneg_right hc.2 (by norm_num)
  have hp' := (Rat.cast_le (K := ℝ)).mpr hp
  simp only [lowCost,card_empty,Nat.cast_zero,Fintype.expect_const]
  push_cast at hp' ⊢
  linarith only [hp']

end RegularIndex
end
end Tuza.ColorPlan
