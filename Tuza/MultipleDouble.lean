import Tuza.MultipleJointBill

/-! # Exact overlap of the two independent heads draws (§16) -/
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

variable {H : ContactIndex V → Bool}

theorem split_denial (H : ContactIndex V → Bool) (hn : T ≠ R) :
    units (requireBoth (includeTails (splitRule H T)) (includeTails (splitRule H R))) = 18 := by
  have hh :
      (𝔼 s : Draw (ContactIndex V), bit (allow .mutual (!H T) true (s T) ∧
        allow .mutual (!H R) true (s R))) = 1/4 := by
    simp only [bit_inter]
    rw [fresh_test T (fun t => bit (allow .mutual (!H T) true t))
        (fun s => bit (allow .mutual (!H R) true (s R)))
        (by intro s t hh; rw [hh R hn.symm]),
      draw_mean R (fun t => bit (allow .mutual (!H R) true t)),allow_mean,allow_mean]
    norm_num [fraction]
  rw [units,branches (fun b => 𝔼 s, bit (requireBoth (includeTails (splitRule H T))
    (includeTails (splitRule H R)) b s))]
  simp only [requireBoth,includeTails,splitRule,issued,true_or,not_true_eq_false,
    Bool.true_eq_false,false_or,false_and,←mutual_exclusive,hh]
  norm_num

theorem combined_far (hn : T ≠ R) (ht : ¬ X.Near D i T) (hr : ¬ X.Near D i R) :
    X.combinedPrice D L i T R ≤ 63/4 := by
  have hh := X.combined_le D L i T R
  by_cases ht' : X.ToRegular i T
  · rw [X.head_regular D L ht'] at hh
    linarith only [hh,X.head_far D L hr]
  by_cases hr' : X.ToRegular i R
  · rw [X.head_regular D L hr'] at hh
    linarith only [hh,X.head_far D L ht]
  have hd : X.doubleDenial D L i T R = 18 := by
    have ht'' (w) : X.jointGate D L i T w = splitRule (X.splitSide i) T := by
      simp [jointGate,ht,ht',permit,issuedType,splitRule]
    have hr'' (w) : X.jointGate D L i R w = splitRule (X.splitSide i) R := by
      simp [jointGate,hr,hr',permit,issuedType,splitRule]
    simp only [doubleDenial,ht'',hr'',split_denial _ hn,Fintype.expect_const]
  unfold combinedPrice
  linarith only [hd,X.head_far D L ht,X.head_far D L hr]

open MultipleLengths
variable (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅)
include he A h hinj

theorem pair_estimate (hc : X.AllowedHeads i (C.basicTriangles s(v,x)))
    {q : ℚ} (hp : ∀ T R, C.basicTriangles s(v,x) = {T,R} → T ≠ R →
      X.combinedPrice D L i T R ≤ q) :
    X.PartialBill K P D L i (headSet (C.basicTriangles s(v,x))) (↑q : ℝ) := by
  obtain ⟨T,R,U,W,hTR,H⟩ := list_payment h A.single (A.arms h).1 A.two
  have hm : C.OnlySingles (X.entry i) s(v,x) := by rw [he]; exact A.paid_long h
  unfold OnlySingles at hm
  rw [hTR] at hm hc ⊢
  exact X.combined_bill h hinj K P D L H (hm _ (by simp)) (hm _ (by simp))
    hc (hp _ _ hTR H.distinct)

theorem far_estimate (hc : X.AllowedHeads i (C.basicTriangles s(v,x)))
    (hf : ∀ T ∈ C.basicTriangles s(v,x), ¬ X.Near D i T) :
    X.PartialBill K P D L i (headSet (C.basicTriangles s(v,x))) ((↑(63/4:ℚ)) : ℝ) := by
  refine X.pair_estimate h hinj K P D L he A hc ?_
  intro T R hTR hn
  rw [hTR] at hf
  exact X.combined_far D L hn (hf _ (by simp)) (hf _ (by simp))

end RegularIndex
end
end Tuza.ColorPlan
