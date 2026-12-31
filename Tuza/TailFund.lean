import Tuza.ReservePrices

/-! # Only the tails part of the reserve is required for open pairs -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable {d p q l m a : Sym2 V}


def tailReserve : C.MarkBuy := fun b σ c => if b then ∅ else X.coverReserve b σ c

def tailContract (a : Fin (singleCount F)) : Contract C :=
  fun i _ _ b _ T => i = a ∧ b = false ∧ X.reserveDuty T

def tailCharge (a i : Fin (singleCount F)) : ℝ :=
  if i = a then 66 * (X.reserveSites.card : ℝ) else 0

def tailBuy (a i : Fin (singleCount F)) : C.MarkBuy :=
  if i = a then X.tailReserve else fun _ _ _ => ∅

theorem tail_protects {σ : C.B → Fin 3} {b : Bool} {c : V → Bool}
    {w : JointDraw V} {s : Draw (ContactIndex V)}
    (hr : X.tailContract j i w s b c T) (hn : ¬ K.secured b σ c T) :
    ¬Disjoint T (X.tailBuy j i b σ c) := by
  obtain ⟨rfl,rfl,hd⟩ := hr
  simpa [tailBuy,tailReserve] using X.reserve_protects K hd hn

include h

theorem tail_cost (j i : Fin (singleCount F)) :
    (markBill (C := C) (X.tailBuy j i) : ℝ) ≤ X.tailCharge j i := by
  by_cases hi : i = j
  case neg => simp [tailBuy,tailCharge,hi,markBill]
  rw [tailBuy,tailCharge,ite_eq_left hi,ite_eq_left hi]
  have he : markBill (C := C) X.tailReserve = (11/29) * markBill (C := C) X.coverReserve := by
    have hq (σ : C.B → Fin 3) (c : V → Bool) :
        X.coverReserve true σ c = X.coverReserve false σ c := rfl
    simp only [markBill,tailReserve,↓reduceIte,Bool.false_eq_true,hq,card_empty,
      Nat.cast_zero,Fintype.expect_const]
    ring
  rw [he]
  have hh := (Rat.cast_le (K := ℝ)).mpr (X.cover_reserve_cost h)
  push_cast at hh ⊢
  linarith only [hh]

include hi

theorem tail_pair (ha : j ∈ X.outsiders D) (ho : i ∈ X.openPairs) :
    X.ContractClaim K P D L (X.tailContract j) i (86 + X.tailCharge j i) := by
  obtain ⟨_,T,U,A,E,H⟩ := mem_filter.mp ho
  obtain ⟨Q,B,hq,hB⟩ := X.outer_P h hi P D L A E H
  let Y (w : JointDraw V) (s : Draw (ContactIndex V)) : C.MarkBuy :=
    fun b σ c => B w b s c ∪ X.tailBuy j i b σ c
  refine ⟨TicketSite.nil C (X.entry_single i),fun _ => Q,Y,?_,?_,?_⟩
  · have hu (w : JointDraw V) : (𝔼 s, markBill (C := C) (Y w s)) ≤
        Tuza.Requests.bill (B w) + markBill (C := C) (X.tailBuy j i) := by
      have hh := expect_le_expect (s := univ) fun s _ =>
        MarkBuy.union_bound (C := C) (fun b _ c => B w b s c) (X.tailBuy j i)
      rwa [expect_add_distrib,mark_splits,Fintype.expect_const] at hh
    have ht := expect_le_expect (s := univ) fun w _ =>
      add_le_add_right ((Rat.cast_le (K := ℝ)).mpr (hu w)) (X.totalOrders P Q)
    simp only [ClaimCost,TicketSite.nil_fee,Rat.cast_zero,add_zero]
    rw [expect_add_distrib,Fintype.expect_const] at ht
    simp only [Rat.cast_add,expect_add_distrib,Fintype.expect_const] at ht
    have hg : (𝔼 w, (Tuza.Requests.bill (B w) : ℝ)) = (↑(𝔼 w, Tuza.Requests.bill (B w)) : ℝ) := by
      simp [Fintype.expect_eq_sum_div_card]
    rw [hg] at ht
    rw [expect_add_distrib,Fintype.expect_const]
    linarith only [hq,ht,X.tail_cost h j i]
  · intro w
    constructor
    · intro b σ c s T hm hn hh
      exact X.tail_protects K hm hn (hh.mono_right subset_union_right)
    intro b σ c s T e k I hd hn hh
    obtain ⟨hp,hg⟩ := hB w K b σ c s T e k I hn (hh.mono_right subset_union_left)
    rcases X.outer_obligation h D L I hp hg with ⟨rfl,l,_,_,hl,f,r,I',_⟩|H'
    · exact .inl ⟨j,ha,rfl,rfl,l,mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_filter.mp h).2 _ hl⟩,f,r,I'⟩
    exact .inr (.inr (.inr H'))
  exact fun j => False.elim (notMem_empty _ j.property)

end
end Tuza.ColorPlan.RegularIndex
