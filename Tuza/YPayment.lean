import Tuza.YGeometry
import Tuza.RequestRules

/-! # Head and tail purchases at Y, with the price of all regular orders (§14)
The capped version also implements the three-request cutoff. -/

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


def pairedRed (e p g q r : Sym2 V) (c : V → Bool) : Finset (Sym2 V) :=
  if act e p c ∨ act g q c then {r} else ∅

theorem pairedRed_bill (C : ColorPlan G F) (ht : {e,p,r} ∈ triangles G)
    (hu : {g,q,r} ∈ triangles G) (hn : ({e,p,r} : Finset _) ≠ {g,q,r}) :
    markBill (C := C) (fun _ _ => pairedRed e p g q r) = 87/2 := by
  have h₁ : (𝔼 c, ((pairedRed e p g q r c).card : ℚ)) = 3/8 := by
    rw [← Tuza.Requests.either ht hu hn]
    apply expect_congr rfl
    intro c _
    unfold pairedRed
    split <;> simp_all only [bit,↓reduceIte,card_singleton,card_empty,Nat.cast_one,Nat.cast_zero]
  norm_num [markBill,h₁]

def yTest (cap : Bool) (f : Sym2 V) (R : Finset (Sym2 V)) : Event V :=
  if cap = true ∧ 3 ≤ R.card then crossing f else longTake f R

def yLong (cap : Bool) (f : Sym2 V) (R : Finset (Sym2 V))
    (coin : Bool) (c : V → Bool) : Finset (Sym2 V) :=
  if coin then (if yTest cap f R c then {f} else ∅) else longCross f c

omit [DecidableEq V] [Fintype V] in
theorem yLong_head (cap : Bool) {c : V → Bool} (hp : p ∈ R) (ha : act f p c) :
    f ∈ yLong cap f R true c := by
  have HH : yTest cap f R c := by
    unfold yTest
    split
    · exact ha.1
    exact ⟨p,hp,ha⟩
  simp [yLong,HH]

omit [DecidableEq V] [Fintype V] in
theorem yLong_tail (cap : Bool) {c : V → Bool} (ha : crossing f c) :
    f ∈ yLong cap f R false c := by simp [yLong,longCross,ha]

theorem yLong_bill (cap : Bool) (D : C.Tests f R) (hf : IsFeasible (triangles G) F)
    (he : f ∈ G.edgeSet) :
    markBill (C := C) (fun coin _ => yLong cap f R coin) - 9 * R.card ≤ 31 := by
  have hm : mass (crossing f) = 1/2 := by
    rw [← Cut.edge_half he false]
    apply expect_congr rfl
    intro c _
    cases hh : Cut.same c f <;> simp [crossing,bit,hh]
  have h₁ : (𝔼 c, ((yLong cap f R true c).card : ℚ)) = mass (yTest cap f R) := by
    apply expect_congr rfl
    intro c _
    by_cases hx : yTest cap f R c <;> simp [yLong,bit,hx]
  have h₂ : (𝔼 c, ((yLong cap f R false c).card : ℚ)) = 1/2 := by
    rw [← hm]
    apply expect_congr rfl
    intro c _
    by_cases hx : crossing f c <;> simp [yLong,longCross,bit,hx]
  rw [markBill]
  simp only [Fintype.expect_const,h₁,h₂]
  unfold yTest
  split
  · rename_i hcap
    rw [hm]
    linarith only [show (3 : ℚ) ≤ R.card by exact_mod_cast hcap.2]
  have hh := longTake_bound hf he D
  rw [Credits.halfPow_succ] at hh
  have hnet := Credits.requestNet_le_bounded (by norm_num : (0 : ℚ) ≤ 1) 9 R.card
  unfold Credits.requestNet at hnet
  linarith only [hh,hnet,Credits.fan_Y R.card]

def buyY (o x y u : V) (cap : Bool) (R : Finset (Sym2 V)) (coin : Bool)
    (c : V → Bool) : Finset (Sym2 V) :=
  pairedRed s(o,x) s(x,u) s(o,y) s(y,u) s(o,u) c ∪ yLong cap s(x,y) R coin c

namespace SpokeFan
variable (A : C.SpokeFan o x y u i j) (hne : i ≠ j)
    (X : C.RegularIndex) (P : X.Plans)
include A h

theorem long_edge : s(x,y) ∈ G.edgeSet :=
  triangle_subset_edges G ((h.feasible.valid _ A.single).subset (mem_singleton_self _))
    (by simp [tri])

theorem buyY_price (D : C.Tests s(x,y) R) (cap : Bool) :
    markBill (C := C) (fun coin _ => buyY o x y u cap R coin) - 9 * R.card ≤ 149/2 := by
  have hle := MarkBuy.union_bound (C := C)
    (fun _ _ => pairedRed s(o,x) s(x,u) s(o,y) s(y,u) s(o,u))
    (fun coin _ => yLong cap s(x,y) R coin)
  rw [pairedRed_bill C A.contact A.flip.contact (A.short_distinct h)] at hle
  unfold buyY
  linarith only [hle,yLong_bill cap D h.feasible (A.long_edge h)]

include hne hinj

theorem outer_bound : (X.outerNeighbors (tri o x y) s(x,y)).card ≤ 2 := by
  rw [← card_image_of_injective _ X.single_inj]
  refine (card_le_card ?_).trans (A.two_regular h hne)
  intro T ht
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
  obtain ⟨b,t,J⟩ := (mem_filter.mp hz).2
  obtain ⟨R,L⟩ := (X.site z).exists_regular h hinj
  exact (mem_regularAlong h.feasible).mpr ⟨b,t,_,R,J.common h.feasible,J.outer,L⟩

theorem orders_Y :
    X.totalOrders P (X.headOrders (tri o x y) s(x,y)
      (X.outerNeighbors (tri o x y) s(x,y)) h.feasible) ≤ 8 := by
  rw [X.headOrders_total h hinj P _ _ _ h.feasible (fun _ hz => X.outerNeighbor_site hz h.feasible)]
  let D := X.outerNeighbors (tri o x y) s(x,y)
  have hp : (∑ z ∈ D, P.p z) ≤ ∑ _ ∈ D, (1 : ℝ) :=
    sum_le_sum fun z _ => (P.p_bounds z).2
  simp only [sum_const,nsmul_eq_mul,mul_one] at hp
  have hle : (D.card : ℝ) ≤ 2 := by exact_mod_cast A.outer_bound h hinj hne X
  change 4 * (∑ z ∈ D, P.p z) ≤ _
  linarith only [hp,hle]

/-- The actual orders cost 4 per enabled regular site. This leaves a
slack of two even after the allowance of 5 per site in the statement. -/
theorem ledger_Y (D : C.Tests s(x,y) R) (cap : Bool) :
    (markBill (C := C) (fun coin _ => buyY o x y u cap R coin) : ℝ) +
      X.totalOrders P (X.headOrders (tri o x y) s(x,y)
        (X.outerNeighbors (tri o x y) s(x,y)) h.feasible) -
        ((routine .longY).transfer : ℝ) * R.card ≤ 169/2 := by
  have hle := (Rat.cast_le (K := ℝ)).mpr (A.buyY_price h D cap)
  norm_num [routine] at hle ⊢
  linarith only [hle,A.orders_Y h hinj hne X P]

end SpokeFan
end
end Tuza.ColorPlan
