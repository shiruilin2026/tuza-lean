import Tuza.MultipleForcedBill
import Tuza.BaseAllowance

/-! # Multiple additions after buying released base edges globally -/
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

include h in
theorem multiple_bases (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅) :
    X.PartialBill K P D L i (fun _ T => ¬∃ a ∈ releasedEdges C, a ∈ T) 78 := by
  obtain ⟨Z,_,hz,hZ⟩ := duo_purchase h.feasible A.single (A.arms h).1 (C.basic_sub_full _)
  rw [A.two,show 72 * rate 2 = 27 by decide +kernel] at hz
  have hf := h.feasible.occupied_edges (IsFeasible.single_sub A.single (A.arms h).1)
  have hh : (𝔼 c, ((longCross s(v,x) c).card : ℚ)) = 1/2 := by
    rw [← Cut.edge_half hf false]
    apply expect_congr rfl
    intro c _
    cases hh : Cut.same c s(v,x) <;> simp [longCross,crossing,hh]
  obtain ⟨W,hw⟩ := card_eq_one.mp A.short
  obtain ⟨hW,p,hp,r,_,rfl⟩ := C.mem_basicTriangles.mp
    (show W ∈ C.basicTriangles s(u,x) by rw [hw]; simp)
  let Y : (V → Bool) → Edges V := fun c => if act s(u,x) p c then {s(u,x)} else ∅
  have hy : (𝔼 c, ((Y c).card : ℚ)) = 1/4 := by
    have h' (c) : ((Y c).card : ℚ) = bit (act s(u,x) p c) := by
      by_cases hx : act s(u,x) p c <;> simp [Y,hx]
    simp_rw [h']
    exact Tuza.Requests.activation hW
  let U : SplitPurchase V := fun b _ c => if b then Z c else longCross s(v,x) c
  let R : SplitPurchase V := fun _ _ c => Y c
  have hm : Tuza.Requests.bill (fun b s c => U b s c ∪ R b s c) ≤ 78 := by
    refine (bill_union U R).trans ?_
    simp only [Tuza.Requests.bill,Tuza.Requests.price,Fintype.expect_const,U,R,hy]
    rw [branches (fun b => 𝔼 c, (((if b then Z c else longCross s(v,x) c)).card : ℚ))]
    simp only [Bool.false_eq_true,↓reduceIte,hh]
    linarith only [hz]
  refine ⟨X.noRequests,fun _ b s c => U b s c ∪ R b s c,?_,?_⟩
  · rw [X.no_orders P,Fintype.expect_const,zero_add]
    exact_mod_cast hm
  intro w b σ c s T e k I _ hu ha hn
  rw [he] at I
  exfalso
  have no_base {e} (ht : T ∈ C.baseTriangles e) : False := by
    exact hn (released_hit ht)
  rcases where_paid hg I with rfl|rfl
  · have ht := (A.short_list I.full).resolve_right no_base
    rw [hw,mem_singleton] at ht
    subst T
    have hc := BlockKit.unpaid_act hu I.2.2.2.1 (C.nonbase_blue hp)
    exact disjoint_left.mp ha I.demand_mem (mem_union_right _ (by simp [R,Y,hc]))
  cases b with
  | false =>
    exact disjoint_left.mp ha I.demand_mem (mem_union_left _ (by
      have hc : crossing s(v,x) c := (I.unpaid hu).1
      simp [U,longCross,hc]))
  | true =>
    rcases (I.at_outer h.feasible hu).1 with hk|hk
    · exact hZ K σ c T (I.basic hk) hu (ha.mono_right subset_union_left)
    exact no_base (mem_exteriorBases.mp (I.option hk)).1

end RegularIndex
end
end Tuza.ColorPlan
