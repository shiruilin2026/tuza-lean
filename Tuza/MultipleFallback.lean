import Tuza.MultipleDouble

/-! # Buying a heads contact outright if its opposite cannot issue consent (§16) -/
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

def onePrice (i : Fin (singleCount F)) (T : Edges V) :=
  if X.Cleared ∅ i T then X.headRate D L i T else 18

def pairPrice (i : Fin (singleCount F)) (T R : Edges V) :=
  if X.Cleared ∅ i T then
    if X.Cleared ∅ i R then X.combinedPrice D L i T R else 18 + X.headRate D L i T / 2 +
      X.designationFee i T false / 2
  else 18 + X.onePrice D L i R / 2 + (if X.Cleared ∅ i R then X.designationFee i R false / 2 else 0)

include h hinj in
theorem one_charged (ht : T ∈ C.basicTriangles e) (he : e ∈ X.entry i)
    (hp : SinglePartner F (X.entry i) T) :
    X.HeadBill K P D L i T (↑(X.onePrice D L i T) : ℝ) := by
  rw [onePrice]
  split
  · exact X.head_estimate h hinj K P D L ht he hp (by assumption) le_rfl
  obtain ⟨ht,f,hf,r,_,rfl⟩ := C.mem_basicTriangles.mp ht
  let A : SplitPurchase V := Tuza.Requests.buy (fun b _ c => b = true ∧ act e f c) e
  refine ⟨X.noRequests,fun _ => A,?_,?_⟩
  · have ha : Tuza.Requests.bill A = 18 := by
      rw [show A = Tuza.Requests.buy (fun b _ c => b = true ∧ act e f c) e from rfl,
        bill_buy,gate_bill,Tuza.Requests.activation ht]
      rw [units,branches (fun b => 𝔼 _s : Draw (ContactIndex V), bit (b = true))]
      norm_num
    simp [ha,X.no_orders P]
  rintro w b σ c s T g k I hd hu hh ⟨rfl,rfl⟩
  have hx := BlockKit.unpaid_act hu (C.single_edge_blue h.feasible (X.entry_single i) he)
    (C.nonbase_blue hf)
  exact False.elim (disjoint_left.mp hh (by simp : e ∈ ({e,f,r} : Edges V)) (mem_buy ⟨rfl,hx⟩))

include h hinj in
theorem one_allowed (H : C.PaymentPair T R e A B)
    (ht : SinglePartner F (X.entry i) T) (hc : X.Cleared ∅ i T) :
    X.PartialBill K P D L i (headSet {T,R})
      ((↑(18 + X.headRate D L i T / 2 + X.designationFee i T false / 2 : ℚ)) : ℝ) := by
  obtain ⟨Q,hQ,hF⟩ := X.designation_order h hinj P i T false
  let U (w) := includeTails (X.jointGate D L i T w)
  let N := includeTails (noneAllowed (ContactIndex V))
  refine ⟨Q,fun w => cancelPair (U w) N A B e,?_,?_⟩
  · have hh := expect_le_expect (s := univ) fun w _ =>
      H.rates.price (U w) N e
    have hn : units N = 44 := by rw [show N = _ from rfl,units_include]; simp [units,onHeads,noneAllowed]
    have heq (w) : (fun b s => U w b s ∧ N b s) = N := by
      funext b s
      simp [N,U,includeTails,noneAllowed]
      tauto
    simp only [heq,hn,U,units_include,expect_sub_distrib,expect_add_distrib,←expect_div,
      Fintype.expect_const] at hh
    refine (add_le_add_left hQ _).trans ?_
    rw [←Rat.cast_add]
    apply Rat.cast_le.mpr
    unfold headRate
    linarith only [hh]
  rintro w b σ c t J f k I hd hn ha ⟨rfl,hj⟩
  have hh := H.protects (U w) N K true σ c t
  rw [mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl
  · exact ⟨hF true (.inr rfl),X.heads_right h D L ht hc I hd (hh.1 hn ha)⟩
  exact ((hh.2 hn ha).resolve_left (by decide)).elim

theorem neither_allowed (H : C.PaymentPair T R e A B) :
    X.PartialBill K P D L i (headSet {T,R}) 27 := by
  let N := includeTails (noneAllowed (ContactIndex V))
  refine ⟨X.noRequests,fun _ => cancelPair N N A B e,?_,?_⟩
  · have hn : units N = 44 := by rw [show N = _ from rfl,units_include]; simp [units,onHeads,noneAllowed]
    have hh := H.rates.price N N e
    simp only [and_self,hn] at hh
    have hc : Tuza.Requests.bill (cancelPair N N A B e) ≤ 27 := by linarith only [hh]
    rw [X.no_orders P,zero_add,Fintype.expect_const]
    exact_mod_cast hc
  rintro w b σ c t J f k I hd hn ha ⟨rfl,hj⟩
  have hh := H.protects N N K true σ c t
  rw [mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl
  · exact ((hh.1 hn ha).resolve_left (by decide)).elim
  exact ((hh.2 hn ha).resolve_left (by decide)).elim

include h hinj in
theorem pair_charged (H : C.PaymentPair T R e A B)
    (ht : SinglePartner F (X.entry i) T) (hr : SinglePartner F (X.entry i) R) :
    X.PartialBill K P D L i (headSet {T,R}) (↑(X.pairPrice D L i T R) : ℝ) := by
  unfold pairPrice onePrice
  split_ifs with hT hR hR
  · refine X.combined_bill h hinj K P D L H ht hr ?_ le_rfl
    intro U hu
    rw [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact hT
    exact hR
  · exact X.one_allowed h hinj K P D L H ht hT
  · rw [Finset.pair_comm]
    exact X.one_allowed h hinj K P D L H.flip hr hR
  norm_num
  exact X.neither_allowed K P D L H

end RegularIndex
end
end Tuza.ColorPlan
