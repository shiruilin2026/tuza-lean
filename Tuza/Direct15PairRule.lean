import Tuza.Draft14ExactMean

/-! # Sections 14 and 17. Pair permissions across the ordinary boundary
The same contact coordinate splits two P designations in opposite
directions. A short ordinary designation facing a P designation takes
heads. This includes P pairs at the different-tip sites of Section 17. -/

namespace Tuza.ColorPlan.RegularIndex.Direct15.Pair
open Finset Sym2 FullCut Tuza.Requests Draft14
open Tuza.Credits (Permission bit)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs) (P : X.Plans)
    (D B : Finset (Fin (singleCount F))) {i j : Fin (singleCount F)}
    {S T R W Z : Edges V} {e f r k : Sym2 V} {b : Bool} {s : Coin V}
    {long : Fin (singleCount F) → Edges V → Prop} {U : Supply F}

/-- The sites in B are the paired different-tip sites of Section 17. -/
def near (i : Fin (singleCount F)) (T : Edges V) :=
  ∃ j ∈ B, j ≠ i ∧ ¬ Disjoint T (X.entry j)

def kind (i : Fin (singleCount F)) (T : Edges V) : Permission :=
  if X.ToRegular i T then .paid
  else if near X B i T ∨ beside X D i T True then .mutual else .tails

def gate (i : Fin (singleCount F)) (T : Edges V) :=
  issued (kind X D B i T) (X.splitSide i T) T

theorem fee_eq (i : Fin (singleCount F)) (T : Edges V) :
    (kind X D B i T).fee = X.designationFee i T true := by
  unfold kind designationFee
  split_ifs <;> norm_num [Permission.fee] at *

def shortRule (i : Fin (singleCount F)) (T : Edges V) : Tuza.Requests.Gate (ContactIndex V) :=
  if near X B i T ∧ ¬X.ToRegular i T then
    if isP X i then issued .mutual (X.splitSide i T) T else fun b _ => b = true
  else short X D i T

theorem p_gate (hp : isP X i) : shortRule X D B i T = gate X D B i T := by
  have hiff : (isP X i) = True := propext (iff_true_intro hp)
  unfold shortRule gate kind short shortType
  rw [hiff]
  split_ifs <;> simp_all

theorem gain (i : Fin (singleCount F)) (T : Edges V) :
    11/2 ≤ units (shortRule X D B i T)/8 - X.designationFee i T true := by
  unfold shortRule
  split
  · rename_i ha
    split
    · rw [units_issue]
      norm_num [Permission.prob,designationFee,ha.2]
    rw [head_full]
    norm_num [designationFee,ha.2]
  exact short_gain X D i T

/-- The branch information includes the identity of the opposite single,
so the original rule is unchanged at every other class. -/
def release (long : Fin (singleCount F) → Edges V → Prop)
    (U : Supply F) (i j : Fin (singleCount F)) (T : Edges V) (b : Bool) (s : Coin V) :=
  if long i T then b = true ∧ U i T b s else
    if j ∈ B then
      if isP X i then issued .mutual (X.splitSide i T) T b s else b = true
    else b = false

theorem outside (hj : j ∉ B) :
    release X B long U i j T b s ↔ assigned X long U i T b s := by
  simp [release,hj,assigned]

include h in
theorem near_iff (I : C.Incidence (X.entry i) T e k)
    (hne : j ≠ i) (ht : ¬ Disjoint T (X.entry j)) :
    near X B i T ↔ j ∈ B := by
  refine ⟨?_,fun h => ⟨j,h,hne,ht⟩⟩
  rintro ⟨l,hl,hn,hm⟩
  exact (X.other_unique h I hm hn ht hne) ▸ hl

include h in
theorem pair_pair (hi : i ∈ B) (hj : j ∈ B) (hne : j ≠ i)
    (I : C.Incidence (X.entry i) T e k) (hm : ¬Disjoint T (X.entry j))
    (nr : ¬X.ToRegular i T) (nr' : ¬X.ToRegular j T)
    (a : gate X D B i T b s) (a' : gate X D B j T b s) : False := by
  have h₁ : near X B i T := ⟨_,hj,hne,hm⟩
  have h₂ : near X B j T := ⟨_,hi,hne.symm,X.incident_meets I⟩
  simp only [gate,kind,nr,nr',h₁,h₂,true_or,↓reduceIte,issued] at a a'
  rw [X.split_opposite h I hm hne,mutual_exclusive] at a'
  exact a' a

include h in
theorem ordinary_pair (hd : Disjoint D B) (hi : i ∈ D) (hj : j ∈ B)
    (hl : validLong X long) (hne : j ≠ i)
    (I : C.Incidence (X.entry i) T e k) (J : C.Incidence (X.entry j) T f r)
    (nr' : ¬X.ToRegular j T) (a : release X B long U i j T b s)
    (a' : gate X D B j T b s) : False := by
  have h₂ : ¬ near X B j T := by
    rw [near_iff X h B J hne.symm (X.incident_meets I)]
    exact disjoint_left.mp hd hi
  have hb := beside_iff X h D J hi hne.symm (X.incident_meets I) True
  by_cases hp : isP X i
  · have hh := hb.mpr (iff_true_intro hp)
    have hn : ¬long i T := fun he => (hl i T he).1 hp
    simp only [release,hn,hj,hp,↓reduceIte,issued] at a
    simp only [gate,kind,nr',hh,or_true,↓reduceIte,issued] at a'
    rw [X.split_opposite h I (X.incident_meets J) hne,mutual_exclusive] at a'
    exact a' a
  have hh : ¬beside X D j T True := fun he => hp ((hb.mp he).mpr trivial)
  have ht : b = false := by simpa [gate,kind,nr',h₂,hh,issued,allow] using a'
  simp [release,hj,hp,ht] at a

end
end Tuza.ColorPlan.RegularIndex.Direct15.Pair
