import Tuza.DispUnique

/-! # The reserve uses at most one edge at each single. -/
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


def dispEdges (j : Fin (singleCount F)) :=
  (X.entry j).filter fun e => ∃ T k, C.Incidence (X.entry j) T e k ∧ C.Dispensable (X.entry j) T

def dispDuty (T : Edges V) : Prop :=
  ∃ j ∈ X.reserveSites, ∃ g r, C.Incidence (X.entry j) T g r ∧ C.Dispensable (X.entry j) T

def dispPay (g : Sym2 V) : C.MarkBuy := fun b _ c => if b then ∅ else longCross g c

def dispSingle (j : Fin (singleCount F)) : C.MarkBuy :=
  MarkBuy.pack (C := C) (fun g : X.dispEdges j => dispPay (C := C) g.val)

def dispReserve : C.MarkBuy :=
  MarkBuy.pack (C := C) (fun j : X.reserveSites => X.dispSingle j)

def dispContract (a : Fin (singleCount F)) : Contract C :=
  fun i _ _ b _ T => i = a ∧ b = false ∧ X.dispDuty T

def dispCharge (a i : Fin (singleCount F)) : ℝ :=
  if i = a then 22 * (X.reserveSites.card : ℝ) else 0

def dispBuy (a i : Fin (singleCount F)) : C.MarkBuy :=
  if i = a then X.dispReserve else fun _ _ _ => ∅

theorem disp_protects {σ : C.B → Fin 3} {b : Bool} {c : V → Bool}
    {w : JointDraw V} {s : Draw (ContactIndex V)}
    (hr : X.dispContract j i w s b c T) (hn : ¬ K.secured b σ c T) :
    ¬Disjoint T (X.dispBuy j i b σ c) := by
  obtain ⟨rfl,rfl,hd⟩ := hr
  obtain ⟨a,ha,g,k,I,hd⟩ := hd
  have hm : g ∈ T := I.demand_mem
  have hx : crossing g c := (I.unpaid hn).1
  rw [dispBuy,ite_eq_left rfl]
  refine not_disjoint_iff.mpr ⟨g,hm,?_⟩
  refine mem_biUnion.mpr ⟨⟨a,ha⟩,mem_univ _,?_⟩
  have hg : g ∈ X.dispEdges a := mem_filter.mpr ⟨I.2.2.1,T,k,I,hd⟩
  exact mem_biUnion.mpr ⟨⟨g,hg⟩,mem_univ _,by simp [dispPay,longCross,hx]⟩


theorem disp_pay (C : ColorPlan G F) (hf : f ∈ G.edgeSet) :
    markBill (C := C) (dispPay f) = 22 := by
  have h₁ : (𝔼 c, ((longCross f c).card : ℚ)) = 1/2 := by
    rw [← Cut.edge_half hf false]
    apply expect_congr rfl
    intro c _
    cases hh : Cut.same c f <;> simp [longCross,crossing,hh]
  norm_num [markBill,dispPay,h₁]

include h hi

theorem disp_unique (j : Fin (singleCount F)) : (X.dispEdges j).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro a ha b hb
  obtain ⟨_,_,_,I,hd⟩ := mem_filter.mp ha
  obtain ⟨_,_,_,J,hu⟩ := mem_filter.mp hb
  exact dispense_unique h hi (X.entry_single j) J hu I hd

theorem disp_single (j : Fin (singleCount F)) : markBill (C := C) (X.dispSingle j) ≤ 22 := by
  have ht := (h.feasible.valid _ (X.entry_single j)).subset (mem_singleton_self _)
  refine (MarkBuy.pack_bound (C := C) (fun a : X.dispEdges j => dispPay (C := C) a.val)).trans ?_
  refine (sum_le_sum (g := fun _ => (22:ℚ)) fun a _ =>
    (disp_pay C (triangle_subset_edges G ht (mem_filter.mp a.property).1)).le).trans ?_
  have hc := (Nat.cast_le (α := ℚ)).mpr (X.disp_unique h hi j)
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe]
  push_cast at hc
  linarith only [hc]

theorem disp_cost (j i : Fin (singleCount F)) :
    (markBill (C := C) (X.dispBuy j i) : ℝ) ≤ X.dispCharge j i := by
  by_cases he : i = j
  case neg => simp [dispBuy,dispCharge,he,markBill]
  rw [dispBuy,dispCharge,ite_eq_left he,ite_eq_left he]
  have hh : markBill (C := C) X.dispReserve ≤ 22 * X.reserveSites.card := by
    refine (MarkBuy.pack_bound (C := C) (fun j : X.reserveSites => X.dispSingle j)).trans ?_
    simpa [mul_comm] using sum_le_sum (s := univ) (fun j _ => X.disp_single h hi (j : X.reserveSites))
  simpa using (Rat.cast_le (K := ℝ)).mpr hh

theorem disp_pair (ha : j ∈ X.outsiders D) (ho : i ∈ X.openPairs) :
    X.ContractClaim K P D L (X.dispContract j) i (86 + X.dispCharge j i) := by
  obtain ⟨_,T,U,A,E,H⟩ := mem_filter.mp ho
  obtain ⟨Q,B,hq,hB⟩ := X.outer_P h hi P D L A E H
  let Y (w : JointDraw V) (s : Draw (ContactIndex V)) : C.MarkBuy :=
    fun b σ c => B w b s c ∪ X.dispBuy j i b σ c
  refine ⟨TicketSite.nil C (X.entry_single i),fun _ => Q,Y,?_,?_,?_⟩
  · have hu (w : JointDraw V) : (𝔼 s, markBill (C := C) (Y w s)) ≤
        Tuza.Requests.bill (B w) + markBill (C := C) (X.dispBuy j i) := by
      have hh := expect_le_expect (s := univ) fun s _ =>
        MarkBuy.union_bound (C := C) (fun b _ c => B w b s c) (X.dispBuy j i)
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
    linarith only [hq,ht,X.disp_cost h hi j i]
  · intro w
    constructor
    · intro b σ c s T hm hn hh
      exact X.disp_protects K hm hn (hh.mono_right subset_union_right)
    intro b σ c s T e k I hd hn hh
    obtain ⟨hp,hg⟩ := hB w K b σ c s T e k I hn (hh.mono_right subset_union_left)
    rcases X.outer_obligation h D L I hp hg with ⟨rfl,l,_,_,hl,f,r,I',_⟩|H'
    · exact .inl ⟨j,ha,rfl,rfl,l,mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_filter.mp h).2 _ hl⟩,f,r,I',hl⟩
    exact .inr (.inr (.inr H'))
  exact fun j => False.elim (notMem_empty _ j.property)

end
end Tuza.ColorPlan.RegularIndex

