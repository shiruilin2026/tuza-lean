import Tuza.MultipleSpokeNet

/-! # Sites whose near or dispensable partners protect heads (§16) -/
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

def ProtectedEnds (i : Fin (singleCount F)) : Prop :=
  ∀ f ∈ X.entry i, ∀ T ∈ C.basicTriangles f, SinglePartner F (X.entry i) T →
    (X.Near D i T ∨ X.FacingDisp i T) → X.SponsoredHead D M T

def EndPaid (i : Fin (singleCount F)) (T : Edges V) :=
  (X.Near D i T ∨ X.FacingDisp i T) → X.SponsoredHead D M T

theorem protected_clear (hs : X.EndPaid D M i T) (hn : ¬ X.SponsoredHead D M T) :
    X.Cleared ∅ i T ∧ ¬ X.Near D i T :=
  ⟨fun _ _ _ _ hh => (hn (hs (.inr hh))).elim,fun hh => hn (hs (.inl hh))⟩

theorem protected_single (hs : X.EndPaid D M i T) : X.oneDue D L M i T ≤ 9 := by
  unfold oneDue
  split
  · norm_num
  rename_i hn
  obtain ⟨hc,hh⟩ := X.protected_clear D M hs hn
  rw [onePrice,ite_eq_left hc]
  exact X.head_far D L hh

theorem protected_pair (ht : X.EndPaid D M i T) (hr : X.EndPaid D M i R)
    (hn : T ≠ R) : X.pairDue D L M i T R ≤ 63/4 := by
  unfold pairDue
  split
  · rename_i hh
    rcases hh with hh|hh
    · rw [show X.oneDue D L M i T = 0 from ite_eq_left hh]
      linarith only [X.protected_single D L M hr]
    rw [show X.oneDue D L M i R = 0 from ite_eq_left hh]
    linarith only [X.protected_single D L M ht]
  rename_i hh
  obtain ⟨ht',hr'⟩ := not_or.mp hh
  obtain ⟨hct,hnt⟩ := X.protected_clear D M ht ht'
  obtain ⟨hcr,hnr⟩ := X.protected_clear D M hr hr'
  rw [pairPrice,ite_eq_left hct,ite_eq_left hcr]
  exact X.combined_far D L hn hnt hnr

theorem net_raise {p q : ℝ} (H : X.NetClaim K P D L M i p) (hp : p ≤ q) :
    X.NetClaim K P D L M i q := by
  obtain ⟨R,Q,B,hq,hB,hR⟩ := H
  exact ⟨R,Q,B,hq.trans hp,hB,hR⟩

variable (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅)
    (hm : ∀ w s b c T, ¬M i w s b c T) (hs : X.ProtectedEnds D M i)

include h hinj he A hg hm hs in
theorem multiple_prepaid_low (hy : (C.exteriorBases s(u,x)).card ≤ 2)
    {q : ℝ} (hq : 86 ≤ q)
    (hd : 2 ≤ (C.exteriorBases s(v,x)).card → 92 ≤ q) :
    X.NetClaim K P D L M i q := by
  obtain ⟨T,R,Y,Z,hl,H⟩ := list_payment h A.single (A.arms h).1 A.two
  have hh (U) (hu : U ∈ C.basicTriangles s(v,x)) : X.EndPaid D M i U :=
    hs _ (by rw [he]; exact (A.arms h).1) U hu (by rw [he]; exact A.partners h hu)
  have h1 := X.protected_pair D L M (hh T (by rw [hl]; simp)) (hh R (by rw [hl]; simp)) H.distinct
  have h2 := tail_cap C s(v,x) s(u,x)
  rcases A.short_kind h with hS|⟨p,r,B,hb⟩
  · obtain ⟨W,hw⟩ := card_eq_one.mp A.short
    have ht : W ∈ C.basicTriangles s(u,x) := by rw [hw]; simp
    have h3 := X.protected_single D L M (i := i) (T := W)
      (hs _ (by rw [he]; exact (A.arms h).2.1) _ ht (by rw [he]; exact hS _ ht))
    refine X.net_raise K P D L M (X.low_net h hinj K P D L M he A hg hS hl H hw hm) ?_
    have hx := (A.counts h hinj).1
    unfold lowCost
    rw [sideCount,card_exteriorOptions A.single (A.arms h).1,card_exteriorOptions A.single (A.arms h).2.1]
    have h1' := (Rat.cast_le (K := ℝ)).mpr h1
    have h2' := (Rat.cast_le (K := ℝ)).mpr h2
    have h3' := (Rat.cast_le (K := ℝ)).mpr h3
    push_cast at h1' h2' h3' ⊢
    have h4 : ((C.exteriorBases s(u,x)).card : ℝ) ≤ 2 := by exact_mod_cast hy
    by_cases hn : 2 ≤ (C.exteriorBases s(v,x)).card
    · have h5 : ((C.exteriorBases s(v,x)).card : ℝ) ≤ 2 := by exact_mod_cast hx.trans hy
      linarith only [h1',h2',h3',h4,h5,hd hn]
    have h5 : ((C.exteriorBases s(v,x)).card : ℝ) ≤ 1 := by
      exact_mod_cast (show (C.exteriorBases s(v,x)).card ≤ 1 by omega)
    linarith only [h1',h2',h3',h4,h5,hq]
  have hy' : ((C.exteriorBases s(u,x)).card : ℚ) ≤ 2 := by exact_mod_cast hy
  refine X.net_raise K P D L M (X.spoke_net h hinj K P D L M he A hg B hb hl H hm
    (t := 0) ?_) (by simpa using hq)
  linarith only [hy',h1,h2]

include h hinj he A hg hm hs in
theorem multiple_prepaid : X.NetClaim K P D L M i 92 := by
  by_cases hy : 3 ≤ (C.exteriorBases s(u,x)).card
  · exact X.net_raise K P D L M (X.contract_net K P D L M
      (X.contract_free K P D L M (X.claim_mark K P D L
        (X.pooled_high h hinj K P D L he A hg hy)) hm)) (by norm_num)
  exact X.multiple_prepaid_low h hinj K P D L M he A hg hm hs (by omega)
    (by norm_num) (fun _ => le_rfl)

end RegularIndex
end
end Tuza.ColorPlan
