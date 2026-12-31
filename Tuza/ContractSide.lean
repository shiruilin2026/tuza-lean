import Tuza.ContractFee

/-! # One endpoint of a simultaneous pair of short requests -/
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


variable (M : Contract C) {E H J : Event V} {u b : Bool} {s : Draw (ContactIndex V)} {c : V → Bool}

theorem paired_protects (hu : pairedDuty T H J u s b c) (he : E c) :
    r ∈ pairedPay T E H J u r b s c := by
  cases b
  · change H c ∨ (¬ J c ∧ issued .mutual u T false s) at hu
    by_cases hh : H c
    · exact mem_union_left _ (mem_union_right _ (mem_buy ⟨rfl,hh⟩))
    have hf := hu.resolve_left hh
    exact mem_union_right _ (mem_buy ⟨⟨rfl,hf.2⟩,⟨he,hh⟩,hf.1⟩)
  exact mem_union_left _ (mem_union_left _ (mem_buy ⟨⟨rfl,hu⟩,he⟩))

theorem paired_base (hh : H c) : r ∈ pairedPay T E H J u r false s c :=
  mem_union_left _ (mem_union_right _ (mem_buy ⟨rfl,hh⟩))

def Pledges (M : Contract C) (i : Fin (singleCount F)) (T : Edges V)
    (H J : Event V) (u : Bool) : Prop :=
  ∀ w s b c U, M i w s b c U ↔ U = T ∧ pairedDuty T H J u s b c

include h

theorem paired_side (A : C.PrimeRule (X.entry i) T W e f r)
    (B : C.PaymentPair T W r E H)
    (hs : mass (fun c => (E c ∧ ¬ H c) ∧ ¬ J c) ≤ 1/16)
    (hi' : i ∈ X.outsiders D) (hj : j ∈ X.outsiders D)
    (hm : Pledges M i T H J u) (hn : Pledges M j T J H (!u)) :
    X.NetClaim K P D L M i (687/8) := by
  obtain ⟨R,hc,hR,hfee,hDue⟩ := TicketSite.light_receipt h.feasible A.single (U := {W})
    (fun _ ht => (mem_singleton.mp ht).symm ▸ A.light)
  have hf := R.light_net hR hc (by simpa using hfee)
  let Y := pairedPay T E H J u r
  let Z := Tuza.Requests.long (ContactIndex V) e
  refine ⟨R,fun _ => X.noRequests,fun _ s b _ c => Z b s c ∪ Y b s c,?_,?_,hR.safe⟩
  · have hz : Tuza.Requests.bill Z = 58 :=
      long_edge_bill _ (h.feasible.occupied_edges (IsFeasible.single_sub A.single A.long))
    have hy : Tuza.Requests.bill Y ≤ 171/8 :=
      paired_amount T u r B.rates.first B.rates.second hs
    have hh := (Rat.cast_le (K := ℝ)).mpr ((bill_union Z Y).trans (add_le_add hz.le hy))
    unfold ClaimCost
    rw [Fintype.expect_const,mark_splits,hf,X.no_orders]
    push_cast at hh ⊢
    linarith only [hh]
  intro w
  constructor
  · intro b σ c s U ha hu hh
    obtain ⟨rfl,hp⟩ := (hm w s b c U).mp ha
    exact disjoint_left.mp hh B.left
      (mem_union_right _ (paired_protects hp ((B.need K b σ c).1 hu)))
  intro b σ c s U g k I _ hu hh
  rcases A.complete I with hg|rfl|rfl
  · subst g
    have ha : e ∈ U := by obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := I; simp
    exact False.elim (disjoint_left.mp hh ha (mem_union_left _ (mem_buy (I.unpaid hu).1)))
  · left
    rcases shares_duty U H J u s b c with hx|hx
    · exact ⟨i,hi',(hm w s b c U).mpr ⟨rfl,hx⟩⟩
    exact ⟨j,hj,(hn w s b c U).mpr ⟨rfl,hx⟩⟩
  cases b
  · exact False.elim (disjoint_left.mp hh B.right
      (mem_union_right _ (paired_base ((B.need K false σ c).2 hu))))
  exact .inr (.inr (.inl (hDue K σ c _ (mem_singleton_self _) hu)))

end
end Tuza.ColorPlan.RegularIndex

