import Tuza.MultipleDualPlan
import Tuza.MultipleSelected

/-! # Pool permissions for a single contact or a pair on both branches -/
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

variable {Y Z : Event V}

include h in
theorem both_right (ht : SinglePartner F (X.entry i) T) (hc : X.Cleared ∅ i T)
    (I : C.Incidence (X.entry i) T e k) (hd : ¬ C.Dispensable (X.entry i) T)
    {w : JointDraw V} {b : Bool} {s : Draw (ContactIndex V)}
    (ha : X.poolGate D i T b s) (hn : ¬ X.ToRegular i T) :
    X.AdjacentSite i T X.outsideSites ∧
      if X.Near D i T then b = false ∨ ¬ X.Delegates D (L w) i T else X.grants i T b s := by
  refine ⟨(X.adjacent_iff h I ht hn).mpr (fun hh => by simpa [Near] using hc I hd hh),?_⟩
  by_cases hm : X.Near D i T
  · rw [ite_eq_left hm]
    exact .inl (by simpa [poolGate,poolType,hn,hm,issued,allow] using ha)
  rw [ite_eq_right hm]
  simpa [poolGate,poolType,hn,hm,grants,splitRule] using ha

include h hinj
theorem both_pair (H : C.PaymentPair T R f Y Z)
    (ht : SinglePartner F (X.entry i) T) (hr : SinglePartner F (X.entry i) R)
    (hc : X.AllowedHeads i {T,R}) :
    X.PartialBill K P D L i (fun _ U => U ∈ ({T,R} : Finset _)) 28 := by
  obtain ⟨Q,hQ,hT,hR⟩ := X.route_pair h hinj P i T R true true
  let B := cancelPair (X.poolGate D i T) (X.poolGate D i R) Y Z f
  refine ⟨Q,fun _ => B,?_,?_⟩
  · have hh := H.rates.ordinary (X.poolType D i T) (X.poolType D i R)
      (X.splitSide i T) (X.splitSide i R) H.distinct f
    rw [X.pool_fee,X.pool_fee] at hh
    have hh' : Tuza.Requests.bill B + (X.designationFee i T true + X.designationFee i R true) ≤ 28 := by
      unfold B poolGate; linarith only [hh]
    have hh'' := (Rat.cast_le (K := ℝ)).mpr hh'
    rw [Fintype.expect_const]
    push_cast at hQ hh''
    linarith only [hQ,hh'']
  intro w b σ c s U e k I hd hn ha hu
  have hh := H.protects (X.poolGate D i T) (X.poolGate D i R) K b σ c s
  rw [mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl
  · exact ⟨hT b (.inl rfl),X.both_right h D L ht (hc _ (by simp)) I hd (hh.1 hn ha)⟩
  exact ⟨hR b (.inl rfl),X.both_right h D L hr (hc _ (by simp)) I hd (hh.2 hn ha)⟩

theorem both_single (ht : T ∈ C.basicTriangles f) (hf : f ∈ X.entry i)
    (hp : SinglePartner F (X.entry i) T) (hc : X.Cleared ∅ i T) :
    X.PartialBill K P D L i (fun _ U => U = T) 18 := by
  obtain ⟨ht,p,hp',r,_,rfl⟩ := C.mem_basicTriangles.mp ht
  let T : Edges V := {f,p,r}
  obtain ⟨Q,hQ,hT⟩ := X.designation_order h hinj P i T true
  let Y : SplitPurchase V := Tuza.Requests.buy
    (fun b s c => denied (X.poolGate D i T) b s ∧ act f p c) f
  refine ⟨Q,fun _ => Y,?_,?_⟩
  · have hh : Tuza.Requests.bill Y + X.designationFee i T true ≤ 18 := by
      unfold Y
      rw [bill_buy,gate_bill,units_denied,Tuza.Requests.activation ht]
      have hf' : 0 ≤ X.designationFee i T true := by unfold designationFee; split <;> norm_num
      linarith only [X.pool_gain D i T,hf']
    have hh' := (Rat.cast_le (K := ℝ)).mpr hh
    rw [Fintype.expect_const]
    push_cast at hh'
    linarith only [hh',hQ]
  rintro w b σ c s U e k I hd hn ha rfl
  refine ⟨hT b (.inl rfl),X.both_right h D L hp hc I hd ?_⟩
  by_contra he
  have ht' := BlockKit.unpaid_act hn (C.single_edge_blue h.feasible (X.entry_single i) hf)
    (C.nonbase_blue hp')
  exact disjoint_left.mp ha (by simp : f ∈ _) (mem_buy ⟨he,ht'⟩)

end RegularIndex
end
end Tuza.ColorPlan
