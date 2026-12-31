import Tuza.DuoReleased
import Tuza.MultipleForcedBill
import Tuza.BaseJoint

/-! # One exterior base on the long demand and two on the short demand -/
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
variable (Z : C.KLabels X.shortMembers)

variable (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅)
include he A h hinj


include hg
theorem forced_net (M : Contract C) (hm : ∀ w s b c T, ¬M i w s b c T) (hx : (C.exteriorBases s(v,x)).card = 1)
    (hy : (C.exteriorBases s(u,x)).card = 2) (hb : (C.baseTriangles s(u,x)).card = 2) :
    X.NetClaim K P X.paidSitesAll (X.selectedRule Z) M i (197/2) := by
  obtain ⟨hf,he',_⟩ := A.arms h
  have hs : C.OnlySingles (tri u v x) s(u,x) := by
    refine (A.short_kind h).resolve_right ?_
    rintro ⟨p,r,H,hp⟩
    rw [←card_exteriorOptions A.single hf,A.spoke_no_outer h hinj H hp,card_empty] at hx
    omega
  have ht := A.light_set h hs
  rw [←he] at ht
  obtain ⟨R,hR,hr,_,hd⟩ := TicketSite.light_receipt h.feasible (X.entry_single i) ht.1
  obtain ⟨Y,hY,hq⟩ := (K.one_demand (h.feasible.occupied_edges (IsFeasible.single_sub A.single hf))).union
    (K.two_base_tail h A.single he' hb)
  have H₁ := X.cheap_long h hinj K P Z he A hx.ge hy.ge
  have H₂ := X.pooled_short h hinj K P X.paidSitesAll (X.selectedRule Z) he A hx.ge hs
  refine ⟨R,X.fixed_charge K P _ _ M R.netFee R hr (fun b σ c => if b then ∅ else Y c σ)
    (X.join_bill K P _ _ H₁ H₂) (fun w s b c T h => (hm w s b c T h).elim) ?_ ?_⟩
  · intro b σ c T e k I hn hu hdis
    have hh := I
    rw [he] at hh
    by_cases hshort : T ∈ C.basicTriangles s(u,x)
    · exact .inr (.inl (.inr hshort))
    cases b
    · exact (hY c σ T e k hh (by
        rcases where_paid hg hh with he|he
        · exact .inr ⟨he,(A.short_list (he ▸ I.full)).resolve_left hshort⟩
        exact .inl he) hu hdis).elim
    have hj := (I.at_outer h.feasible hu).1
    rcases where_paid hg hh with rfl|rfl
    · exact .inl (hd K σ c _ (mem_union_right _ (I.option (hj.resolve_left
        fun hk => hshort (I.basic hk)))) hu)
    rcases hj with hk|hk
    · exact .inr (.inl (.inl ⟨rfl,I.basic hk⟩))
    exact .inl (hd K σ c _ (mem_union_left _ (I.option hk)) hu)
  have hc : C.sideCount s(v,x) s(u,x) = 3 := by
    rw [sideCount,card_exteriorOptions A.single hf,card_exteriorOptions A.single he',hx,hy]
    norm_num
  have hfee' : R.netFee ≤ 39/2 := by
    apply hr.net_cap.trans
    rw [hR]
    linarith only [hc,ht.2]
  have hp := (Rat.cast_le (K := ℝ)).mpr hfee'
  have hq' := (Rat.cast_le (K := ℝ)).mpr hq
  simp only [markBill,Bool.false_eq_true,↓reduceIte,card_empty,Nat.cast_zero,Fintype.expect_const]
  push_cast at hp hq' ⊢
  linarith only [hp,hq']


theorem forced_shared (hx : 1 ≤ (C.exteriorBases s(v,x)).card)
    (hy : 2 ≤ (C.exteriorBases s(u,x)).card) :
    X.SharedClaim K P X.paidSitesAll (X.selectedRule Z) (releasedEdges C) i (125/2) := by
  obtain ⟨hf,_,_⟩ := A.arms h
  have hs : C.OnlySingles (tri u v x) s(u,x) := by
    refine (A.short_kind h).resolve_right ?_
    rintro ⟨p,r,H,hp⟩
    rw [←card_exteriorOptions A.single hf,A.spoke_no_outer h hinj H hp,card_empty] at hx
    omega
  have H₁ := X.cheap_long h hinj K P Z he A hx hy
  have H₂ := X.pooled_short h hinj K P X.paidSitesAll (X.selectedRule Z) he A hx hs
  have H₃ := X.duo_tail_only h K P X.paidSitesAll (X.selectedRule Z)
    (i := i) (e := s(v,x)) (by rw [he]; exact hf)
  refine X.shared_partial K P _ _ (X.duo_uncovered K P _ _
    (X.join_bill K P _ _ (X.join_bill K P _ _ H₁ H₂) H₃) ?_ le_rfl) (by norm_num)
  intro b σ c T e k I hu hn
  have I' := I
  rw [he] at I'
  have no_base {e} (ht : T ∈ C.baseTriangles e) : False := hn (released_hit ht)
  rcases where_paid hg I' with rfl|rfl
  · exact .inl (.inr ((A.short_list I.full).resolve_right no_base))
  cases b
  · exact .inr ⟨rfl,I.demand_mem⟩
  rcases (I.at_outer h.feasible hu).1 with hk|hk
  · exact .inl (.inl ⟨rfl,I.basic hk⟩)
  exact False.elim (no_base (mem_exteriorBases.mp (I.option hk)).1)

theorem multiple_one_two (hx : (C.exteriorBases s(v,x)).card = 1)
    (hy : (C.exteriorBases s(u,x)).card = 2) (M : Contract C)
    (hm : ∀ w s b c T, ¬M i w s b c T) :
    X.MarkClaim K P X.paidSitesAll (X.selectedRule Z) i (397/4) ∧
    X.NetClaim K P X.paidSitesAll (X.selectedRule Z) M i (197/2) ∧
    X.SharedClaim K P X.paidSitesAll (X.selectedRule Z) (releasedEdges C) i (125/2) := by
  have hb : (C.baseTriangles s(u,x)).card = 2 := by
    by_contra hh
    have hc : 3 ≤ (C.baseTriangles s(u,x)).card := by have := A.bases; omega
    have hw := card_le_card (show C.exteriorBases s(v,x) ⊆ C.baseTriangles s(v,x)
        from filter_subset ..)
    rw [A.no_base h hinj hc,card_empty] at hw
    omega
  exact ⟨X.claim_mark K P _ _ (X.forced_bill h hinj K P Z he A hg hx hy hb),
    X.forced_net h hinj K P Z he A hg M hm hx hy hb,
    X.forced_shared h hinj K P Z he A hg hx.ge hy.ge⟩

end RegularIndex
end
end Tuza.ColorPlan
