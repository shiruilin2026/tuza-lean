import Tuza.MultipleForced

/-! # Using the cheaper of the two long permissions (§16) -/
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

include h hinj in
theorem cheap_permission {Y W : Event V} (H : C.PaymentPair T R f Y W)
    (ht : SinglePartner F (X.entry i) T) (hc : X.Cleared ∅ i T) (hn : ¬ X.DuoBlocks i T) :
    X.PartialBill K P X.paidSitesAll (X.selectedRule Z) i (headSet {T,R}) (45/2) := by
  obtain ⟨Q,B,hq,hB⟩ := X.one_allowed h hinj K P X.paidSitesAll (X.selectedRule Z) H ht hc
  refine ⟨Q,B,hq.trans ?_,hB⟩
  have hp : X.headRate X.paidSitesAll (X.selectedRule Z) i T + X.designationFee i T false ≤ 9 := by
    by_cases hh : X.ToRegular i T
    · rw [X.head_regular _ _ hh]
      norm_num [designationFee,hh]
    simp only [designationFee,hh,↓reduceIte,add_zero]
    exact X.head_half _ _ (X.duo_unblocked h Z hn)
  have hp' := (Rat.cast_le (K := ℝ)).mpr hp
  push_cast at hp' ⊢
  linarith only [hp']

variable (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅)
include he A h hinj

theorem cheap_long (hx : 1 ≤ (C.exteriorBases s(v,x)).card)
    (hy : 2 ≤ (C.exteriorBases s(u,x)).card) :
    X.PartialBill K P X.paidSitesAll (X.selectedRule Z) i
      (headSet (C.basicTriangles s(v,x))) (45/2) := by
  obtain ⟨T,R,Y,W,hl,H⟩ := list_payment h A.single (A.arms h).1 A.two
  have ht : T ∈ C.basicTriangles s(v,x) := by rw [hl]; simp
  have hr : R ∈ C.basicTriangles s(v,x) := by rw [hl]; simp
  have hc := X.multiple_long h hinj he A hy
  rw [hl]
  rcases X.one_long_open h hinj he A hx hy ht hr H.distinct with hh|hh
  · exact X.cheap_permission h hinj K P Z H (by rw [he]; exact A.partners h ht) (hc _ ht) hh
  rw [pair_comm]
  exact X.cheap_permission h hinj K P Z H.flip (by rw [he]; exact A.partners h hr) (hc _ hr) hh

include hg in
theorem forced_bill (hx : (C.exteriorBases s(v,x)).card = 1)
    (hy : (C.exteriorBases s(u,x)).card = 2) (hb : (C.baseTriangles s(u,x)).card = 2) :
    X.MarkPageBill K P X.paidSitesAll (X.selectedRule Z) i (397/4) := by
  obtain ⟨hf,he',_⟩ := A.arms h
  have hs : C.OnlySingles (tri u v x) s(u,x) := by
    refine (A.short_kind h).resolve_right ?_
    rintro ⟨p,r,H,hp⟩
    rw [←card_exteriorOptions A.single hf,A.spoke_no_outer h hinj H hp,card_empty] at hx
    omega
  have ht := A.light_set h hs
  rw [←he] at ht
  obtain ⟨R,_,hr,hfee,hd⟩ := TicketSite.light_receipt h.feasible (X.entry_single i) ht.1
  obtain ⟨Y,hY,hq⟩ := (K.one_demand (h.feasible.occupied_edges (IsFeasible.single_sub A.single hf))).union
    (K.two_base_tail h A.single he' hb)
  have H₁ := X.cheap_long h hinj K P Z he A hx.ge hy.ge
  have H₂ := X.pooled_short h hinj K P X.paidSitesAll (X.selectedRule Z) he A hx.ge hs
  refine X.finish_bill K P _ _ R hr.safe (fun b σ c => if b then ∅ else Y c σ)
    (X.join_bill K P _ _ H₁ H₂) ?_ ?_
  · intro b σ c T e k I hn hu hdis
    have hh := I
    rw [he] at hh
    by_cases hshort : T ∈ C.basicTriangles s(u,x)
    · exact .inr (.inr hshort)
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
    · exact .inr (.inl ⟨rfl,I.basic hk⟩)
    exact .inl (hd K σ c _ (mem_union_left _ (I.option hk)) hu)
  have hc : C.sideCount s(v,x) s(u,x) = 3 := by
    rw [sideCount,card_exteriorOptions A.single hf,card_exteriorOptions A.single he',hx,hy]
    norm_num
  have hfee' : R.fee ≤ 81/4 := by rw [hfee]; linarith only [hc,ht.2]
  have hp := (Rat.cast_le (K := ℝ)).mpr hfee'
  have hq' := (Rat.cast_le (K := ℝ)).mpr hq
  simp only [markBill,Bool.false_eq_true,↓reduceIte,card_empty,Nat.cast_zero,Fintype.expect_const]
  push_cast at hp hq' ⊢
  linarith only [hp,hq']

include hg in
theorem multiple_ordinary :
    X.MarkClaim K P X.paidSitesAll (X.selectedRule Z) i (399/4) := by
  apply X.claim_mark
  by_cases hy : 3 ≤ (C.exteriorBases s(u,x)).card
  · obtain ⟨R,Q,Y,hq,hY,hR⟩ := X.pooled_high h hinj K P X.paidSitesAll (X.selectedRule Z) he A hg hy
    exact ⟨R,Q,Y,hq.trans (by norm_num),hY,hR⟩
  by_cases hx : 2 ≤ (C.exteriorBases s(v,x)).card
  · obtain ⟨R,Q,Y,hq,hY,hR⟩ := X.linked_payment h hinj K P Z he A hg hx
    exact ⟨R,Q,Y,hq.trans (by norm_num),hY,hR⟩
  by_cases hn : (C.exteriorBases s(v,x)).card = 0
  · exact X.no_long_outer h hinj K P X.paidSitesAll (X.selectedRule Z) he A hg hn (by omega)
  have hb : (C.baseTriangles s(u,x)).card = 2 := by
    by_contra hh
    have hc : 3 ≤ (C.baseTriangles s(u,x)).card := by have := A.bases; omega
    have hw := card_le_card (show C.exteriorBases s(v,x) ⊆ C.baseTriangles s(v,x)
        from filter_subset ..)
    rw [A.no_base h hinj hc,card_empty] at hw
    omega
  by_cases hj : (C.exteriorBases s(u,x)).card = 2
  · obtain ⟨R,Q,Y,hq,hY,hR⟩ := X.forced_bill h hinj K P Z he A hg (by omega) hj hb
    exact ⟨R,Q,Y,hq.trans (by norm_num),hY,hR⟩
  have hh := (A.counts h hinj).1
  have hm := X.pooled_variable h hinj K P X.paidSitesAll (X.selectedRule Z) he A hg
    (by omega) hb (q := 18) (P' := 399/4)
    (fun hs => by
      simpa using X.pooled_short h hinj K P X.paidSitesAll (X.selectedRule Z) he A (by omega) hs)
    (by rw [show (C.exteriorBases s(v,x)).card = 1 by omega,
        show (C.exteriorBases s(u,x)).card = 1 by omega]; decide +kernel)
  simpa using hm

end RegularIndex
end
end Tuza.ColorPlan
