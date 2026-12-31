import Tuza.MarkPageBill

/-! # Lifting ordinary purchases to the account for marked contacts -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k l m r : Sym2 V} {a x y z u v w : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


namespace TicketSite

def nil (C : ColorPlan G F) (hs : {S} ∈ F) : C.TicketSite S where
  single := hs
  contacts := ∅
  request := fun j => False.elim (notMem_empty _ j.property)
  id j := False.elim (notMem_empty _ j.property)
  demand j := False.elim (notMem_empty _ j.property)
  unique j := False.elim (notMem_empty _ j.property)

def lone (hs : {S} ∈ F) (N : C.Nomination) (he : N.demand ∈ S) : C.TicketSite S where
  single := hs
  contacts := {N.contact}
  request := fun _ => N
  id j := (mem_singleton.mp j.property).symm
  demand _ := he
  unique _ _ _ _ _ := rfl

theorem lone_due (hs : {S} ∈ F) (N : C.Nomination) (he : N.demand ∈ S)
    {coin : Bool} {c : V → Bool} (hr : N.required coin c) :
    (lone hs N he).Due N.contact coin c :=
  ⟨⟨_,mem_singleton_self N.contact⟩,rfl,hr⟩

theorem lone_fee (hs : {S} ∈ F) (N : C.Nomination) (he : N.demand ∈ S) :
    (lone hs N he).fee = N.role.rate := by
  change (∑ _ : ({N.contact} : Finset _), N.role.rate) = N.role.rate
  rw [sum_const,card_univ,Fintype.card_coe,card_singleton,one_smul]

theorem nil_fee (hs : {S} ∈ F) : (nil C hs).fee = 0 := by
  exact sum_eq_zero fun j _ => False.elim (notMem_empty _ j.property)

end TicketSite
end
end Tuza.ColorPlan
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


open Tuza.Requests
variable (P : X.Plans)

variable (D : Finset (Edges V))

variable {U W : Edges V} {o x y u : V} {g t p q : Sym2 V}

variable (K : C.BlockKit) (L : JointDraw V → GroupLaw V)

theorem mark_splits (B : SplitPurchase V) :
    (𝔼 s, markBill (C := C) (fun b _ c => B b s c)) = Tuza.Requests.bill B := by
  unfold Tuza.Requests.bill Tuza.Requests.price
  rw [branches (fun b => 𝔼 s, 𝔼 c, ((B b s c).card : ℚ))]
  simp only [markBill,Fintype.expect_const,expect_add_distrib,← mul_expect]

theorem mark_of_page {p : ℝ} (H : X.PageBill P D L i p) :
    X.MarkPageBill K P D L i p := by
  obtain ⟨q,hq,hb⟩ := H
  unfold OnBill at hb
  choose Q B hp hB using hb
  refine ⟨TicketSite.nil C (X.entry_single i),Q,fun w s b _ c => B w b s c,?_,?_,?_⟩
  · simp only [TicketSite.nil_fee,Rat.cast_zero,add_zero,mark_splits]
    exact (expect_le_expect fun w _ => hp w).trans hq
  · intro w b σ c s T e k I hd hn hdis
    exact .inr (hB w K b σ c s T e k I hd hn hdis)
  exact fun j => False.elim (notMem_empty _ j.property)

end
end Tuza.ColorPlan.RegularIndex
