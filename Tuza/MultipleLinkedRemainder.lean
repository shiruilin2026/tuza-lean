import Tuza.MultipleRemainder

/-! # Which contacts can still face a group after the two shared options (§16) -/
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

include h in
theorem paid_irregular (hn : X.Near X.paidSitesAll i T) : ¬ X.ToRegular i T := by
  obtain ⟨j,hj,hu,hm⟩ := hn
  obtain ⟨l,hl,hlj⟩ := mem_image.mp (X.all_sub hu)
  obtain rfl := X.entry.injective hlj
  have hj' := X.further_outside hl
  rintro ⟨z,e,f,r,H,rfl⟩
  obtain ⟨k,hk⟩ := C.tag_of_red H.red
  have I := H.swap.at_first h.feasible hk
  rw [insert_comm] at I
  exact X.no_partner_regular h I hj' hj hm ⟨z,e,f,r,H,rfl⟩

variable (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅) (hx : 2 ≤ (C.exteriorBases s(v,x)).card)

include he A hg h hinj hx

theorem linked_pending (hu : i ∈ X.claimPending) :
    ∃ T R W, C.basicTriangles s(v,x) = {T,R} ∧ T ≠ R ∧ C.basicTriangles s(u,x) = {W} ∧
      ¬X.Near X.paidSitesAll i W ∧
      (X.Near X.paidSitesAll i T ∨ X.Near X.paidSitesAll i R →
        7 ≤ (C.fullTriangles s(v,x)).card ∧ ¬X.ToRegular i W ∧
        ¬X.ToRegular i T ∧ ¬X.ToRegular i R ∧
        ¬ (X.Near X.paidSitesAll i T ∧ X.Near X.paidSitesAll i R)) := by
  obtain ⟨hxy,hy⟩ := A.counts h hinj
  have hb : (C.baseTriangles s(u,x)).card = 2 := by
    by_contra hh
    have hn : 3 ≤ (C.baseTriangles s(u,x)).card := by omega
    have hc := card_le_card (show C.exteriorBases s(v,x) ⊆ C.baseTriangles s(v,x)
        from filter_subset ..)
    rw [A.no_base h hinj hn,card_empty] at hc
    omega
  have hL := A.double h hinj hx
  rw [←he] at hL
  obtain ⟨T,R,Y,Z,hl,H⟩ := list_payment h A.single (A.arms h).1 A.two
  obtain ⟨W,hw⟩ := card_eq_one.mp A.short
  have ht : T ∈ C.basicTriangles s(v,x) := by rw [hl]; simp
  have hr : R ∈ C.basicTriangles s(v,x) := by rw [hl]; simp
  have hw' : W ∈ C.basicTriangles s(u,x) := by rw [hw]; simp
  have hn := (mem_filter.mp hu).2
  unfold Affordable at hn
  push Not at hn
  obtain ⟨K,P,Z',hn⟩ := hn
  let L := X.selectedRule Z'
  have hq := (X.multiple_bill h hinj K P X.paidSitesAll L he A hg hl H hw).resolve_left
    (fun hh => hn (X.claim_mark K P _ _ hh))
  have ha := X.multiple_long h hinj he A (hx.trans hxy)
  have ha' := X.multiple_short h hinj he A (by omega) W hw'
  have hc : 86 < tailPrice C s(v,x) s(u,x) + X.combinedPrice X.paidSitesAll L i T R +
      27 + X.headRate X.paidSitesAll L i W := by
    have hq' := hq.2.resolve_right (by
      rintro ⟨_,_,_,_,ho,_⟩
      rw [←card_exteriorOptions A.single (A.arms h).1,ho,card_empty] at hx
      omega)
    have hj := hq'.2
    rw [sideCount,card_exteriorOptions A.single (A.arms h).1,card_exteriorOptions A.single (A.arms h).2.1,
      show (C.exteriorBases s(v,x)).card = 2 by omega,
      show (C.exteriorBases s(u,x)).card = 2 by omega] at hj
    simp only [pairPrice,onePrice,ha T ht,ha R hr,ha',↓reduceIte] at hj
    norm_num at hj
    linarith only [hj]
  have htail := tail_cap C s(v,x) s(u,x)
  have hp := X.linked_pair h hinj Z' hL hl H.distinct
  refine ⟨T,R,W,hl,H.distinct,hw,?_,?_⟩
  · intro hw₀
    have h₀ := X.linked_near h hinj Z' hL.flip hw' hw₀ (X.paid_irregular h hw₀)
    unfold L at hc
    linarith only [htail,hc,hp,h₀]
  intro hg'
  have hpt := X.head_half _ _ (X.linked_half h hinj Z' hL ht)
  have hpr := X.head_half _ _ (X.linked_half h hinj Z' hL hr)
  have hpw := X.head_half _ _ (X.linked_half h hinj Z' hL.flip hw')
  have hpt' := fun h' => X.linked_near h hinj Z' hL ht h' (X.paid_irregular h h')
  have hpr' := fun h' => X.linked_near h hinj Z' hL hr h' (X.paid_irregular h h')
  have hq' := X.combined_le X.paidSitesAll (X.selectedRule Z') i T R
  unfold L at hc
  have hu' : X.combinedPrice X.paidSitesAll (X.selectedRule Z') i T R ≤ 9 := by
    rcases hg' with ht₀|hr₀
    · linarith only [hq',hpr,hpt' ht₀]
    linarith only [hq',hpt,hpr' hr₀]
  refine ⟨?_,?_,?_,?_,?_⟩
  · by_contra! hh
    linarith only [hc,hu',hpw,A.short_cap hb (show (C.fullTriangles s(v,x)).card ≤ 6 by omega)]
  · intro hw₀
    linarith only [htail,hc,hu',X.head_regular X.paidSitesAll (X.selectedRule Z') hw₀]
  · intro ht₀
    have hr₀ := hg'.resolve_left (fun ht₁ => X.paid_irregular h ht₁ ht₀)
    linarith only [htail,hc,hpw,hq',hpr' hr₀,X.head_regular X.paidSitesAll (X.selectedRule Z') ht₀]
  · intro hr₀
    have ht₀ := hg'.resolve_right (fun hr₁ => X.paid_irregular h hr₁ hr₀)
    linarith only [htail,hc,hpw,hq',hpt' ht₀,X.head_regular X.paidSitesAll (X.selectedRule Z') hr₀]
  rintro ⟨ht₀,hr₀⟩
  linarith only [htail,hc,hpw,hq',hpt' ht₀,hpr' hr₀]

end RegularIndex
end
end Tuza.ColorPlan
