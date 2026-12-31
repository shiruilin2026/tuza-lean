import Tuza.MultipleReserveJoint

/-! # Prices compatible with all priority refinements -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable (M : Contract C)
variable {v : CoinSet F} {w : JointDraw V} {s : Draw (ContactIndex V)} {z : ℝ}

open Credits (bit halfPow)
variable (L' : C.KLabels X.shortMembers) (N : ShortGrouping X.shortMembers L'.red L'.spoke)
    {a b m d p l q : Sym2 V} {j' : PageGroup (Sym2 V)} (Q : X.Orders)


theorem reserve_net_sub
    (hs : ∀ {i T w}, X.Delegates X.paidSitesAll (X.reserveSelected L' N w) i T →
      X.Delegates X.paidSitesAll (L w) i T)
    (H : X.NetClaim K P X.paidSitesAll L M i z) :
    X.NetClaim K P X.paidSitesAll (X.reserveSelected L' N) M i z := by
  obtain ⟨R,Q,A,hq,hA,hR⟩ := H
  refine ⟨R,Q,A,hq,?_,hR⟩
  intro w
  refine ⟨(hA w).1,?_⟩
  intro b σ c s T e k I hd hn hh
  rcases (hA w).2 b σ c s T e k I hd hn hh with hx|hx|hx|⟨hf,hg⟩
  · exact .inl hx
  · exact .inr (.inl hx)
  · exact .inr (.inr (.inl hx))
  refine .inr (.inr (.inr ⟨hf,fun ht => ⟨(hg ht).1,?_⟩⟩))
  have hz := (hg ht).2
  by_cases hN : X.Near X.paidSitesAll i T
  · rw [ite_eq_left hN] at hz ⊢
    exact hz.imp_right fun hm hu => hm (hs hu)
  rw [ite_eq_right hN] at hz ⊢
  exact hz


theorem reserve_assist_sub {E : Edges V}
    (hs : ∀ {i T w}, X.Delegates X.paidSitesAll (X.reserveSelected L' N w) i T →
      X.Delegates X.paidSitesAll (L w) i T)
    (H : X.Assisted K P X.paidSitesAll L E i z) :
    X.Assisted K P X.paidSitesAll (X.reserveSelected L' N) E i z := by
  obtain ⟨R,Q,A,hq,hA,hR⟩ := H
  refine ⟨R,Q,A,hq,?_,hR⟩
  intro w b σ c s T e k I hd hn hh
  rcases hA w b σ c s T e k I hd hn hh with hx|hx|hx|⟨hf,hg⟩
  · exact .inl hx
  · exact .inr (.inl hx)
  · exact .inr (.inr (.inl hx))
  refine .inr (.inr (.inr ⟨hf,fun ht => ⟨(hg ht).1,?_⟩⟩))
  have hz := (hg ht).2
  by_cases hN : X.Near X.paidSitesAll i T
  · rw [ite_eq_left hN] at hz ⊢
    exact hz.imp_right fun hm hu => hm (hs hu)
  rw [ite_eq_right hN] at hz ⊢
  exact hz


theorem reserve_selected {i T w}
    (H : X.Delegates X.paidSitesAll (X.reserveSelected L' N w) i T) :
    X.Delegates X.paidSitesAll (X.selectedRule L' w) i T :=
  X.u_sub L' N (X.d_sub L' N (X.reserve_sub L' N H))

def ReservePrices (i : Fin (singleCount F)) (a b c : ℝ) :=
  ∀ K P (Z : C.KLabels X.shortMembers) (N : ShortGrouping X.shortMembers Z.red Z.spoke),
    X.NetClaim K P X.paidSitesAll (X.reserveSelected Z N) (fun _ _ _ _ _ _ => False) i a ∧
    X.Assisted K P X.paidSitesAll (X.reserveSelected Z N) ∅ i b ∧
    X.Assisted K P X.paidSitesAll (X.reserveSelected Z N) (releasedEdges C) i c

theorem reserve_of_supply {a b c : ℝ} (H : X.SupplyPrices i a b c) :
    X.ReservePrices i a b c := by
  intro K P Z N
  obtain ⟨A,B,H⟩ := H K P Z
  exact ⟨X.reserve_net_sub K P _ _ Z N (X.reserve_selected Z N)
      (X.direct_net K P _ _ _ A (fun _ _ _ _ _ => id)),
    X.reserve_assist_sub K P _ Z N (X.reserve_selected Z N) B,
    X.reserve_assist_sub K P _ Z N (X.reserve_selected Z N) H⟩

include h hi

theorem reserve_of_positive (hout : i ∈ X.outsiders X.paidSitesAll) (hr : X.RoutedMultiple i) :
    X.ReservePrices i 94 94 58 := by
  intro K P Z N
  have hh := X.reserve_net_sub K P _ _ Z N (X.reserve_sub Z N)
    (X.routed_multiple_net h hi K P (fun _ _ _ _ _ _ => False) Z N hout hr
      (fun _ _ _ _ _ => id) le_rfl)
  refine ⟨hh,X.assist_net K P _ _ hh,?_⟩
  apply X.reserve_assist_sub K P _ Z N (X.reserve_sub Z N)
  simpa using X.routed_multiple_assisted h hi K P Z N (releasedEdges C) hout hr

end
end Tuza.ColorPlan.RegularIndex
