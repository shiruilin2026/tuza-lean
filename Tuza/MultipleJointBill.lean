import Tuza.MultipleResolution

/-! # Price of one heads payment protecting two different designations (§16) -/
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

variable {A B : Event V} {q : ℚ}

def doubleDenial (i : Fin (singleCount F)) (T R : Edges V) : ℚ :=
  𝔼 w, units (requireBoth (includeTails (X.jointGate D L i T w))
    (includeTails (X.jointGate D L i R w)))

def combinedPrice (i : Fin (singleCount F)) (T R : Edges V) : ℚ :=
  X.headRate D L i T + X.headRate D L i R - X.doubleDenial D L i T R / 8

theorem combined_le (i : Fin (singleCount F)) (T R : Edges V) :
    X.combinedPrice D L i T R ≤ X.headRate D L i T + X.headRate D L i R :=
  sub_le_self _ (div_nonneg (expect_nonneg fun _ _ => units_nonneg _) (by norm_num))

def twoHeads (i : Fin (singleCount F)) (T R : Edges V) (A B : Event V) (e : Sym2 V)
    (w : JointDraw V) : SplitPurchase V :=
  cancelPair (includeTails (X.jointGate D L i T w))
    (includeTails (X.jointGate D L i R w)) A B e

theorem twoHeads_price (H : C.PaymentPair T R e A B) (i : Fin (singleCount F)) :
    X.designationFee i T false + X.designationFee i R false +
      (𝔼 w, Tuza.Requests.bill (X.twoHeads D L i T R A B e w)) ≤ X.combinedPrice D L i T R := by
  have hh := expect_le_expect (s := univ) fun w _ =>
    mul_le_mul_of_nonneg_left H.rates.joint
      (units_nonneg (requireBoth (includeTails (X.jointGate D L i T w))
        (includeTails (X.jointGate D L i R w))))
  rw [←expect_mul,←expect_mul] at hh
  simp only [twoHeads,bill_cancel,H.rates.first,H.rates.second,units_denied,units_include,
    expect_sub_distrib,expect_add_distrib,←expect_mul,Fintype.expect_const,
    combinedPrice,headRate,doubleDenial]
  linarith only [hh]

include h in
theorem heads_right (ht : SinglePartner F (X.entry i) T) (hc : X.Cleared ∅ i T)
    (I : C.Incidence (X.entry i) T e k) (hd : ¬ C.Dispensable (X.entry i) T)
    {w : JointDraw V} {s : Draw (ContactIndex V)}
    (ha : includeTails (X.jointGate D L i T w) true s) (hn : ¬ X.ToRegular i T) :
    X.AdjacentSite i T X.outsideSites ∧
      if X.Near D i T then true = false ∨ ¬ X.Delegates D (L w) i T else X.grants i T true s := by
  have hg := ha.resolve_left (by decide)
  refine ⟨(X.adjacent_iff h I ht hn).mpr (fun hh => by simpa [Near] using hc I hd hh),?_⟩
  by_cases hm : X.Near D i T
  · rw [ite_eq_left hm]
    exact .inr (by simpa [jointGate,hn,hm,selectHead] using hg)
  rw [ite_eq_right hm]
  simpa [jointGate,hn,hm,permit,issuedType,grants,splitRule] using hg

include h hinj in
theorem combined_bill (H : C.PaymentPair T R e A B)
    (ht : SinglePartner F (X.entry i) T) (hr : SinglePartner F (X.entry i) R)
    (hc : X.AllowedHeads i {T,R}) (hp : X.combinedPrice D L i T R ≤ q) :
    X.PartialBill K P D L i (headSet {T,R}) (↑q : ℝ) := by
  obtain ⟨Q,hQ,hF⟩ := X.designation_order h hinj P i T false
  obtain ⟨Q',hQ',hF'⟩ := X.designation_order h hinj P i R false
  let M : Bool → X.Orders := fun b => if b then Q else Q'
  refine ⟨X.combineOrders M,X.twoHeads D L i T R A B e,?_,?_⟩
  · have H₁ := (Rat.cast_le (K:=ℝ)).mpr ((X.twoHeads_price D L H i).trans hp)
    rw [Rat.cast_add,Rat.cast_add] at H₁
    unfold M
    linarith only [H₁,hQ,hQ',X.paired_price P Q Q']
  rintro w b σ c t J f k I hd hn ha ⟨rfl,hj⟩
  have hh := H.protects (includeTails (X.jointGate D L i T w))
    (includeTails (X.jointGate D L i R w)) K true σ c t
  rw [mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl
  · exact ⟨X.fulfill_lift (B := M) true (hF true (.inr rfl)),
      X.heads_right h D L ht (hc _ (by simp)) I hd (hh.1 hn ha)⟩
  exact ⟨X.fulfill_lift (B := M) false (hF' true (.inr rfl)),
    X.heads_right h D L hr (hc _ (by simp)) I hd (hh.2 hn ha)⟩

end RegularIndex
end
end Tuza.ColorPlan
