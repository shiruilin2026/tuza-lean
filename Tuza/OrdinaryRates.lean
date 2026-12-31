import Tuza.OrdinaryBill

/-! # Realized payments with one designation or with heads designations (§14) -/
namespace Tuza.Requests
open Finset Sym2 Tickets ColorPlan
open Credits (bit Permission jointFloor)
open scoped BigOperators Classical
noncomputable section
variable {I V : Type*} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
  {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {e f g l r m p q : Sym2 V} {a x : V} {i j : I}

def noneAllowed (I : Type*) : Gate I := fun _ _ => False
def onHeads (A : Gate I) : Gate I := fun b s => b = true ∧ A true s
def includeTails (A : Gate I) : Gate I := fun b s => b = false ∨ A true s

theorem units_include (A : Gate I) : units (includeTails A) = 44 + units (onHeads A) := by
  unfold units
  rw [branches (fun b => 𝔼 s, bit (includeTails A b s)),branches (fun b => 𝔼 s, bit (onHeads A b s))]
  simp [includeTails,onHeads]
  ring

theorem units_both_tails (A B : Gate I) :
    44 ≤ units (fun b s => includeTails A b s ∧ includeTails B b s) := by
  have h := units_nonneg (onHeads (fun b s => A b s ∧ B b s))
  have he : (fun b s => includeTails A b s ∧ includeTails B b s) =
      includeTails (fun b s => A b s ∧ B b s) := by
    funext b s
    simp only [includeTails]
    apply propext
    tauto
  rw [he,units_include]
  linarith only [h]

theorem units_none : units (noneAllowed I) = 0 := by simp [units,noneAllowed]

variable {X Y Z W : Event V} {A B D : Gate I} {u v w : ℚ}

theorem Matched.relief (H : Matched X Y) (A B : Gate I) (r : Sym2 V) :
    bill (cancelPair A B X Y r) ≤ 87/2 - (units A + units B)/8 := by
  linarith only [H.price A B r,units_nonneg (fun b s => A b s ∧ B b s)]

theorem Matched.one (H : Matched X Y) (A : Gate I) (r : Sym2 V) :
    bill (cancelPair A (noneAllowed I) X Y r) ≤ 87/2 - units A/8 := by
  simpa only [units_none,add_zero] using H.relief A (noneAllowed I) r

theorem Matched.full (H : Matched X Y) (I : Type*) [Fintype I] [DecidableEq I] (r : Sym2 V) :
    bill (cancelPair (noneAllowed I) (noneAllowed I) X Y r) ≤ 87/2 := by
  simpa only [units_none,zero_div,sub_zero] using H.one (noneAllowed I) r

theorem Matched.class_O (H : Matched X Y) (J : Matched Z W)
    (gain : 11/2 ≤ units A/8 - u) (r l : Sym2 V) :
    bill (fun b s c => cancelPair A (noneAllowed I) X Y r b s c ∪
      cancelPair (noneAllowed I) (noneAllowed I) Z W l b s c) + u ≤ 163/2 := by
  linarith only [gain,H.one A r,J.full I l,bill_union (cancelPair A (noneAllowed I) X Y r)
    (cancelPair (noneAllowed I) (noneAllowed I) Z W l)]

def tailDemand (I : Type*) (e : Sym2 V) : Purchase I V :=
  buy (fun b _ c => b = false ∧ crossing e c) e

theorem tailDemand_bill (I : Type*) [Fintype I] [DecidableEq I] (he : e ∈ G.edgeSet) :
    bill (tailDemand I e) = 22 := by
  have H : mass (crossing e) = 1/2 := by
    induction e using Sym2.ind with | h x y =>
    exact cross_mean (show G.Adj x y from he).ne.symm
  rw [tailDemand,bill_buy,gate_bill (fun _b _s => _b = false) (crossing e),H]
  unfold units
  rw [branches (fun b => 𝔼 _ : Draw I, bit (b = false))]
  norm_num

def longPair (A B : Gate I) (X Y : Event V) (e : Sym2 V) : Purchase I V :=
  fun b s c => cancelPair (includeTails A) (includeTails B) X Y e b s c ∪ tailDemand I e b s c

theorem Matched.long_pair (H : Matched X Y) (A B : Gate I) (he : e ∈ G.edgeSet) :
    bill (longPair A B X Y e) ≤ 49 - (units (onHeads A) + units (onHeads B))/8 := by
  have h := H.price (includeTails A) (includeTails B) e
  rw [units_include,units_include] at h
  unfold longPair
  have hl := bill_union (cancelPair (includeTails A) (includeTails B) X Y e) (tailDemand I e)
  rw [tailDemand_bill I he] at hl
  linarith only [hl,h,units_both_tails A B]

theorem Matched.class_M (H : Matched X Y) (J : Matched Z W) (he : e ∈ G.edgeSet)
    (gain : 13/2 ≤ (units A + units (onHeads B) + units (onHeads D))/8 - u - v - w)
    (r : Sym2 V) :
    bill (fun b s c => cancelPair A (noneAllowed I) X Y r b s c ∪
      longPair B D Z W e b s c) + u + v + w ≤ 86 := by
  linarith only [gain,H.one A r,J.long_pair B D he,
    bill_union (cancelPair A (noneAllowed I) X Y r) (longPair B D Z W e)]

end
end Tuza.Requests
