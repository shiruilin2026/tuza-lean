import Tuza.DuoCheapShared

/-! # Net charges on the three exterior contacts of an expensive duo -/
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


open scoped Classical
namespace RegularIndex
open Tuza.Requests
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans)

include h in
theorem duo_net_receipts (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)
    (M : Contract C) {n : ℕ} {z : ℝ}
    (A : C.ShortDuo (X.entry i) e f g r s) (hg : C.fullTriangles g = ∅)
    (hc : (C.exteriorBases e).card + (C.exteriorBases f).card ≤ n)
    (he : C.HasBasicSpoke e → (C.exteriorBases e).card = 0)
    (hf : C.HasBasicSpoke f → (C.exteriorBases f).card = 0)
    (hm : ∀ w s b c T, ¬M i w s b c T)
    (B : C.Primary e p r) (J : C.Primary f q s)
    (H : X.PartialBill K P D L i (bothRequests {e,p,r} {f,q,s}) z) :
    X.NetClaim K P D L M i (44 + 13/2*n + z) := by
  let U := C.exteriorBases e ∪ C.exteriorBases f
  have hU : ∀ T ∈ U, C.LightEligible (X.entry i) T := by
    intro T ht
    rcases mem_union.mp ht with h₁|h₂
    · exact ⟨e,A.left,h₁,fun h => notMem_empty _ (card_eq_zero.mp (he h) ▸ h₁)⟩
    exact ⟨f,A.right,h₂,fun h => notMem_empty _ (card_eq_zero.mp (hf h) ▸ h₂)⟩
  obtain ⟨R,hR,hr,_,hd⟩ := TicketSite.light_receipt h.feasible A.single hU
  refine ⟨R,X.fixed_home K P _ _ M R.netFee rfl R hr (fun _ => ∅)
    (A.empty_tail h K hg).home_at H
      (fun w t b c T h => (hm w t b c T h).elim) ?_ ?_⟩
  · intro σ c T d k I _ hu _
    have ht := I.2.2.1
    rw [A.different_face h,mem_insert,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · rcases A.duo_old h.feasible I hu B with rfl|hh
      · exact .inr (.inl (.inl ⟨rfl,rfl⟩))
      exact .inl (hd K σ c T (mem_union_left _ hh) hu)
    · rcases A.swap.duo_old h.feasible I hu J with rfl|hh
      · exact .inr (.inl (.inr ⟨rfl,rfl⟩))
      exact .inl (hd K σ c T (mem_union_right _ hh) hu)
    exact False.elim (notMem_empty _ (hg ▸ I.full))
  have hv : (U.card : ℝ) ≤ n := by exact_mod_cast (card_union_le _ _).trans hc
  have hp := (Rat.cast_le (K := ℝ)).mpr hr.net_cap
  rw [hR] at hp
  simp at hp ⊢
  linarith only [hv,hp]


variable (L : C.KLabels X.shortMembers) (M : ShortGrouping X.shortMembers L.red L.spoke)
    (hi' : i ∈ X.outsiders X.paidSitesAll)

include h hi hi'

theorem d_costly_net (W : Contract C) (hd : C.DuoExpensive (X.entry i))
    (hm : ∀ w s b c T, ¬W i w s b c T) {z : ℝ} (hz : 181/2 ≤ z) :
    X.NetClaim K P X.paidSitesAll (X.dSelected L M) W i z := by
  obtain ⟨_,_,_,_,_,A,hg,he,hf,_⟩ := hd
  obtain ⟨_,_,E,J⟩ := A.both_grow h hi he.ge hf.ge
  obtain ⟨_,B⟩ := A.first.basic.primary
  obtain ⟨_,H⟩ := A.second.basic.primary
  have he' := he
  rw [←card_exteriorOptions A.single A.left] at he'
  have hh := X.basic_guarded h (i := i) rfl A.right
    (fun _ _ _ => A.guard h hi (option_two he'.ge))
  have hb := X.head_bill h hi K P _ _ H.basic A.right (J _ H.basic)
    (hh _ H.basic) (X.d_half h hi L M hi' A he hf H.basic)
  exact X.duo_lean_mono K P W (X.duo_net_receipts h K P _ _ W A hg
    (n:=3) (by rw [he,hf]) (fun H => (OnlySingles.free h.feasible A.single A.left E H).elim)
    (fun HH => (OnlySingles.free h.feasible A.single A.right J HH).elim) hm B H
    (X.join_bill K P _ _ (X.duo_any_full h K P _ _ B.basic A.left) hb))
    (by linarith only [hz])

theorem reserve_costly_net (W : Contract C) (hd : C.DuoExpensive (X.entry i))
    (hm : ∀ w s b c T, ¬W i w s b c T) {z : ℝ} (hz : 181/2 ≤ z) :
    X.NetClaim K P X.paidSitesAll (X.reserveSelected L M) W i z := by
  exact X.reserve_net_sub K P _ _ L M (X.reserve_sub L M)
    (X.d_costly_net h hi K P L M hi' W hd hm hz)

end RegularIndex
end
end Tuza.ColorPlan
