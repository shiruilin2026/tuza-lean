import Tuza.MultiplePriority

/-! # Payment of both linked demands under the selected rule (§16) -/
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

include h hinj

theorem linked_pair (A : C.DoubleLinked (X.entry i) f e)
    (hl : C.basicTriangles f = {T,R}) (hne : T ≠ R) :
    X.combinedPrice X.paidSitesAll (X.selectedRule Z) i T R ≤ 63/4 := by
  have ht : T ∈ C.basicTriangles f := by rw [hl]; simp
  have hr : R ∈ C.basicTriangles f := by rw [hl]; simp
  have hb := X.combined_le X.paidSitesAll (X.selectedRule Z) i T R
  have ht' := X.head_half _ _ (X.linked_half h hinj Z A ht)
  have hr' := X.head_half _ _ (X.linked_half h hinj Z A hr)
  by_cases ht₀ : X.ToRegular i T
  · rw [X.head_regular _ _ ht₀] at hb
    linarith only [hb,hr']
  by_cases hr₀ : X.ToRegular i R
  · rw [X.head_regular _ _ hr₀] at hb
    linarith only [hb,ht']
  by_cases ht₁ : X.Near X.paidSitesAll i T
  · rw [X.linked_near h hinj Z A ht ht₁ ht₀] at hb
    linarith only [hb,hr']
  by_cases hr₁ : X.Near X.paidSitesAll i R
  · rw [X.linked_near h hinj Z A hr hr₁ hr₀] at hb
    linarith only [hb,ht']
  exact X.combined_far _ _ hne ht₁ hr₁

variable (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅) (hx : 2 ≤ (C.exteriorBases s(v,x)).card)
include he A hg hx

theorem linked_payment :
    X.MarkPageBill K P X.paidSitesAll (X.selectedRule Z) i 93 := by
  obtain ⟨hxy,hy⟩ := A.counts h hinj
  have hb : (C.baseTriangles s(u,x)).card = 2 := by
    by_contra hh
    have hn : 3 ≤ (C.baseTriangles s(u,x)).card := by omega
    have hc := card_le_card (show C.exteriorBases s(v,x) ⊆ C.baseTriangles s(v,x)
        from filter_subset ..)
    rw [A.no_base h hinj hn,card_empty] at hc
    omega
  have hs : C.OnlySingles (tri u v x) s(u,x) := by
    refine (A.short_kind h).resolve_right ?_
    rintro ⟨p,r,H,hp⟩
    rw [←card_exteriorOptions A.single (A.arms h).1,A.spoke_no_outer h hinj H hp,card_empty] at hx
    omega
  have hd := A.double h hinj hx
  rw [←he] at hd
  have hc := X.multiple_long h hinj he A (hx.trans hxy)
  have hz := X.pair_estimate h hinj K P X.paidSitesAll (X.selectedRule Z) he A hc
    (fun _ _ => X.linked_pair h hinj Z hd)
  obtain ⟨W,hw⟩ := card_eq_one.mp A.short
  have hm : W ∈ C.basicTriangles s(u,x) := by rw [hw]; simp
  have hh := X.head_bill h hinj K P X.paidSitesAll (X.selectedRule Z) (i := i) hm
    (by rw [he]; exact (A.arms h).2.1) (by rw [he]; exact hs _ hm)
    (X.multiple_short h hinj he A (by omega) _ hm) (X.linked_half h hinj Z hd.flip hm)
  have hh' := X.join_bill K P _ _ hz hh
  have ht := A.light_set h hs
  have hs' : {X.entry i} ∈ F := X.entry_single _
  rw [←he] at ht
  obtain ⟨R,_,hr,hq,hu⟩ := TicketSite.light_receipt h.feasible hs' ht.1
  have hY := A.two_home h hg K hb
  rw [←he] at hY
  obtain ⟨Y,hY,hp⟩ := hY
  refine X.finish_bill K P _ _ R hr.safe (fun b σ c => if b then ∅ else Y c σ) hh' ?_ ?_
  · rintro (_|_) σ c T e k I hn hs ha
    · exact (hY c σ T e k I hn hs ha).elim
    have hh := (I.at_outer h.feasible hs).1
    have hv := I
    rw [he] at hv
    rcases where_paid hg hv with rfl|rfl
    · rcases hh with hh|hh
      · exact .inr (.inr ⟨rfl,mem_singleton.mp (hw ▸ I.basic hh)⟩)
      exact .inl (hu K σ c _ (mem_union_right _ (I.option hh)) hs)
    rcases hh with hh|hh
    · exact .inr (.inl ⟨rfl,I.basic hh⟩)
    exact .inl (hu K σ c _ (mem_union_left _ (I.option hh)) hs)
  have hc : C.sideCount s(v,x) s(u,x) ≤ 4 := by
    rw [sideCount,card_exteriorOptions A.single (A.arms h).1,
      card_exteriorOptions A.single (A.arms h).2.1]
    exact_mod_cast (show (C.exteriorBases s(v,x)).card + (C.exteriorBases s(u,x)).card ≤ 4 by omega)
  have hf : R.fee ≤ 27 := by rw [hq]; linarith only [ht.2,hc]
  simp only [markBill,Bool.false_eq_true,↓reduceIte,card_empty,Nat.cast_zero,Fintype.expect_const]
  have hf' := (Rat.cast_le (K := ℝ)).mpr hf
  have hp' := (Rat.cast_le (K := ℝ)).mpr hp
  push_cast at hf' hp' ⊢
  linarith only [hf',hp']

end RegularIndex
end
end Tuza.ColorPlan
