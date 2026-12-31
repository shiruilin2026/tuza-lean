import Tuza.LocalPageTeam
import Tuza.ScarceBasicTail
import Tuza.RequestRules

/-! # Short requests addressed to the sites of §20

Group by the actual recipient and its exterior red, before any priorities
or vertex bits are drawn. This gives a single list of obligations for all
§20 purchases. Multiple indices naming the same request never increase
the number of credits used by the recipient.
-/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J]
    {S T U W : Edges V} {e f r k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

open Tuza.Requests (Neighbor routine)

/-- An oriented common contact. Its destination is recorded by the
single itself even when several singles have the same exterior red. -/
structure Short19Request (C : ColorPlan G F) where
  source : Edges V
  dest : C.scarceSites
  demand : Sym2 V
  other : Sym2 V
  red : Sym2 V
  joined : C.PriorityJoin source dest.val demand other red

namespace Short19Request

variable (a : C.Short19Request)

def contact : Edges V := {a.demand, a.other, a.red}

theorem opposite (hf : IsFeasible (triangles G) F) :
    C.Incidence a.dest.val a.contact a.other a.red :=
  RegularIndex.partner a.joined hf

theorem basic (hf : IsFeasible (triangles G) F) : C.BasicKey a.other a.red :=
  a.joined.flip.basic hf

theorem edge (hf : IsFeasible (triangles G) F) (Y : C.ScarceTable) :
    a.other = Y.first a.dest :=
  by_contra fun hn => (Y.face a.dest).blank _ a.joined.second hn _ (a.basic hf)

/-- Merging repeated labels cannot lose a different contact. -/
theorem same_contact (hf : IsFeasible (triangles G) F) (Y : C.ScarceTable)
    (b : C.Short19Request) (hd : a.dest = b.dest) (hr : a.red = b.red) :
    a.contact = b.contact ∧ a.source = b.source := by
  have he : a.other = b.other := by rw [a.edge hf Y, b.edge hf Y, hd]
  have ht := a.joined.flip.contact
  rw [he,hr] at ht
  have hp := partner_of_same_red ht b.joined.flip.contact
  refine ⟨by simp [contact,hp,hr,he], ?_⟩
  exact singleton_injective (hf.owner a.joined.left b.joined.left
    (show a.demand ∈ support {a.source} by simpa using a.joined.first)
      (by rw [hp]; simpa using b.joined.first))

end Short19Request

namespace ScarceRate

/-- C with four or more options uses the reduced price from the
second distinct red onwards, including the first request in the batch. -/
def shortNeighbor (n : ℕ) : ScarceRate → Tuza.Requests.Neighbor
  | .direct => .protectedEnd
  | .split | .C3 => .dispensable
  | .C4 => .priorityC (decide (2 ≤ n))
  | .L => .priorityL
  | .B | .P => .priorityBP

def shortPrice (n : ℕ) (r : ScarceRate) : ℚ :=
  (routine (shortNeighbor n r)).transfer

theorem short_bounds (n : ℕ) (r : ScarceRate) :
    0 ≤ r.shortPrice n ∧ r.shortPrice n ≤ 12 := by
  cases r <;> norm_num [shortPrice,shortNeighbor,routine]
  split <;> norm_num

theorem short_revenue (n : ℕ) (r : ScarceRate) :
    incoming n r ≤ r.shortPrice n * n := by
  by_cases hz : n = 0
  · cases r <;> norm_num [hz,incoming,shortPrice,shortNeighbor,routine]
  have hn : (1 : ℚ) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hz)
  cases r <;> simp only [incoming,hz,↓reduceIte,shortPrice,shortNeighbor,routine,
    decide_eq_true_eq] <;> linarith

end ScarceRate

namespace ScarceTable
variable (Y : C.ScarceTable) (A : J → C.Short19Request)

/-- The receiver is determined before all random choices. -/
def addressed (i : C.scarceSites) := univ.filter fun j => (A j).dest = i

def labels19 (i : C.scarceSites) := (addressed A i).image fun j => (A j).red

def inbox19 (i : C.scarceSites) := Y.freeTests i ∪ labels19 A i

def tariff19 (i : C.scarceSites) := (Y.rate i).shortPrice (labels19 A i).card

def debit19 (j : J) : ℝ := Y.tariff19 A (A j).dest

theorem listed19 (j : J) : (A j).red ∈ Y.inbox19 A (A j).dest :=
  mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩)

theorem valid19 (hf : IsFeasible (triangles G) F) (i) :
    Y.inbox19 A i ⊆ C.basicKeys (Y.first i) := by
  apply union_subset (Y.free_subset i)
  intro k hk
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
  obtain rfl := (mem_filter.mp hj).2
  rw [← (A j).edge hf Y]
  exact C.mem_basicKeys.mpr ((A j).basic hf)

theorem debit_bounds (j : J) :
    0 ≤ Y.debit19 A j ∧ Y.debit19 A j ≤ 12 := by
  unfold debit19 tariff19
  exact_mod_cast ScarceRate.short_bounds (labels19 A (A j).dest).card (Y.rate (A j).dest)

theorem receive_distinct (i : C.scarceSites) :
    ScarceRate.incoming (Y.inbox19 A i).card (Y.rate i) ≤
      Y.tariff19 A i * (labels19 A i).card := by
  by_cases hd : Y.rate i = .direct
  · simp [hd,tariff19,ScarceRate.incoming,ScarceRate.shortPrice,
      ScarceRate.shortNeighbor,routine]
  rw [inbox19,freeTests,ite_eq_right hd,empty_union]
  exact ScarceRate.short_revenue _ _

theorem receive_indexed (i : C.scarceSites) :
    (ScarceRate.incoming (Y.inbox19 A i).card (Y.rate i) : ℝ) ≤
      ∑ j ∈ addressed A i, Y.debit19 A j := by
  have hp : 0 ≤ Y.tariff19 A i := (ScarceRate.short_bounds _ _).1
  have hn : (labels19 A i).card ≤ (addressed A i).card := card_image_le
  have hh := (Y.receive_distinct A i).trans (mul_le_mul_of_nonneg_left
    ((Nat.cast_le (α := ℚ)).mpr hn) hp)
  have he : (∑ j ∈ addressed A i, Y.debit19 A j) =
      ∑ _ ∈ addressed A i, (Y.tariff19 A i : ℝ) := by
    refine sum_congr rfl fun j hj => ?_
    rw [debit19,(mem_filter.mp hj).2]
  rw [he,sum_const,nsmul_eq_mul,mul_comm]
  exact_mod_cast hh

/-- The sender's debit appears in exactly one fiber. In particular,
no second recipient can draw on it, including when colors coincide. -/
theorem revenue19 : Y.revenue (Y.inbox19 A) ≤ ∑ j, Y.debit19 A j := by
  refine (sum_le_sum (s := univ) (fun i _ => Y.receive_indexed A i)).trans ?_
  exact le_of_eq (sum_fiberwise_of_maps_to
    (s := univ) (t := univ) (g := fun j => (A j).dest) (fun _ _ => mem_univ _) _)

theorem cap19 : Y.revenue (Y.inbox19 A) ≤ 12 * Fintype.card J := by
  refine (Y.revenue19 A).trans ?_
  simpa [mul_comm] using sum_le_sum (s := univ) (fun j _ => (Y.debit_bounds A j).2)

end ScarceTable

end
end Tuza.ColorPlan

