import Tuza.MultipleZero

/-! # On a short full list the long pair can use permissions on both branches (§16) -/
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

open Credits (Permission jointFloor)
variable {Y Z : Event V}

def branchPrice (a b : Permission) : ℚ :=
  87/2 - 29/2 * (a.prob + b.prob + jointFloor a b) + a.fee + b.fee

def outerPrice (i : Fin (singleCount F)) (T R : Edges V) : ℚ :=
  branchPrice (X.outerType D i T) (X.outerType D i R)

theorem outer_cap (i : Fin (singleCount F)) (T R : Edges V) : X.outerPrice D i T R ≤ 28 := by
  unfold outerPrice branchPrice
  linarith only [Credits.pair_gain (X.outerType D i T) (X.outerType D i R) le_rfl]

theorem outer_pair_cap (H : C.PaymentPair T R f Y Z) (i : Fin (singleCount F)) :
    Tuza.Requests.bill (cancelPair (X.outerGate D i T) (X.outerGate D i R) Y Z f) +
      (X.designationFee i T true + X.designationFee i R true) ≤ X.outerPrice D i T R := by
  have hh := H.rates.price (X.outerGate D i T) (X.outerGate D i R) f
  unfold outerGate at hh
  rw [units_issue,units_issue,units_joint _ _ _ _ H.distinct] at hh
  rw [←X.outer_fee D,←X.outer_fee D _ R,outerPrice,branchPrice]
  unfold outerGate
  linarith only [hh]

include h hinj
theorem outer_finish_pair (H : C.PaymentPair T R f Y Z)
    (ht : SinglePartner F (X.entry i) T) (hr : SinglePartner F (X.entry i) R)
    (et : OpenTriad G F T) (er : OpenTriad G F R)
    (hs : X.ScarceOpposite i)
    (A : K.DuoPlan (X.entry i) (fun _ U => U ∈ ({T,R} : Finset _)) (X.outerPrice D i T R)) :
    X.MarkClaim K P D L i 86 := by
  obtain ⟨J,W,hJ,_,hq,hW⟩ := A
  obtain ⟨Q,hQ,hT,hR⟩ := X.route_pair h hinj P i T R true true
  let B := cancelPair (X.outerGate D i T) (X.outerGate D i R) Y Z f
  refine ⟨J,fun _ => Q,fun _ s b σ c => W b σ c ∪ B b s c,?_,?_,hJ.safe⟩
  · have hq' : markBill (C := C) W + J.fee + (Tuza.Requests.bill B +
        (X.designationFee i T true + X.designationFee i R true)) ≤ 86 :=
      (add_le_add le_rfl (X.outer_pair_cap D H i)).trans hq
    have hc := expect_le_expect (s := univ) fun s _ =>
      MarkBuy.union_bound (C := C) W (fun b _ c => B b s c)
    rw [expect_add_distrib,Fintype.expect_const,mark_splits (C := C)] at hc
    have hd := (Rat.cast_le (K := ℝ)).mpr hc
    have he := (Rat.cast_le (K := ℝ)).mpr hq'
    rw [Fintype.expect_const]
    push_cast at hQ hd he
    linarith only [hQ,hd,he]
  intro w b σ c s U e k I hd hn ha
  rcases hW b σ c U e k I hd hn (ha.mono_right subset_union_left) with hj|hu
  · exact .inr (.inl hj)
  have hh := H.protects (X.outerGate D i T) (X.outerGate D i R) K b σ c s
  have hb : Disjoint U (B b s c) := ha.mono_right subset_union_right
  have hu' : SinglePartner F (X.entry i) U ∧ X.outerJoint D L i Q w U b s := by
    rw [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact ⟨ht,.inl ⟨⟨hT b (.inl rfl),hh.1 hn hb⟩,et⟩⟩
    exact ⟨hr,.inl ⟨⟨hR b (.inl rfl),hh.2 hn hb⟩,er⟩⟩
  rcases X.outer_obligation h D L I hu'.1 hu'.2 with ⟨rfl,j,hj⟩|hh
  · exact .inl ⟨rfl,⟨_,hs I hd hj⟩,hj.2.2.2⟩
  exact .inr (.inr hh)

end RegularIndex
end
end Tuza.ColorPlan
