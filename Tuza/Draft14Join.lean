import Tuza.Draft14Residual

/-! # §§14, 22. Complementary protection on the boundary

Every unprotected contact across the boundary has a specific incidence
at the other single. Only tails and authorized long M heads can be left
by the ordinary family. Even an opposite dispensable incidence must
respect its tails assignment. -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (K : C.BlockKit) (P : X.Plans)

namespace Draft14
open Tuza.Requests
open Tuza.Credits (Permission bit)
variable (D : Finset (Fin (singleCount F))) {i j : Fin (singleCount F)}
    {T R W Z : Edges V} {e f r k : Sym2 V}

variable (U : Supply F)


def turn (i : Fin (singleCount F)) (T : Edges V) (b : Bool) (s : Coin V) : Prop :=
  b = false ∨ (b = true ∧ U i T b s ∧ ∃ g, C.AtM (X.entry i) g ∧ T ∈ C.basicTriangles g)

def needed (s : Coin V) (j : Fin (singleCount F)) (T : Edges V) (b : Bool) : Prop :=
  (¬C.Dispensable (X.entry j) T ∧
    ¬∃ i ∈ family X, i ≠ j ∧ ¬ Disjoint T (X.entry i)) ∨
  (∃ i ∈ family X, i ≠ j ∧ ¬ Disjoint T (X.entry i) ∧ turn X U i T b s)

def Later (s : Coin V) (R : X.Orders) (B : C.MarkBuy) : Prop :=
  ∀ b σ c, ∀ j ∈ rest X, ∀ T f k, C.Incidence (X.entry j) T f k →
    needed X U s j T b → ¬ K.secured b σ c T → Disjoint T (B b σ c) →
    X.ToRegular j T ∧ X.fulfills j T R b

def merge (Q R : X.Orders) : X.Orders :=
  X.combineOrders (fun b : Bool => if b then Q else R)

theorem merge_cost (Q R : X.Orders) :
    X.totalOrders P (merge X Q R) ≤ X.totalOrders P Q + X.totalOrders P R := by
  simpa [merge,Fintype.sum_bool,add_comm] using
    X.combineOrders_price P (fun b : Bool => if b then Q else R)

variable {Q R : X.Orders} {Y : Coin V → C.MarkBuy} {A B : C.MarkBuy} {s : Coin V}
include h hi in
theorem common (hd : Boundary X (family X) U Q Y)
    (ha : ∀ b σ c, ∀ i ∈ X.further, i ∉ X.unsettled →
        ∀ T e k, C.Incidence (X.entry i) T e k → ¬K.secured b σ c T → ¬Disjoint T (A b σ c))
    (hb : Later X K U s R B) :
    X.Complementary22 K (merge X Q R)
      (fun b σ c => A b σ c ∪ Y s b σ c ∪ B b σ c) (fun i _ _ => i ∈ X.unsettled) := by
  have ho : family X ⊆ X.outsideSites := (subset X).trans ((unpaid X).trans X.further_outside)
  intro b σ c i hf T e k I hI hn hmiss
  obtain ⟨hAY,hB⟩ := disjoint_union_right.mp hmiss
  obtain ⟨hA,hY⟩ := disjoint_union_right.mp hAY
  have hu : i ∈ X.unsettled :=
    by_contra fun hm => ha b σ c i hf hm T e k I hn hA
  by_cases hd' : i ∈ family X
  · rcases hd s K b σ c i hd' T e k I hn hY with
      hr|⟨_,j,hj,hout,hne,⟨f,J⟩,ht⟩
    · exact .inl ⟨hr.1,X.fulfill_lift (B := fun b : Bool => if b then Q else R) true hr.2⟩
    by_cases hj' : j ∈ X.unsettled
    · have hp := hb b σ c j (mem_sdiff.mpr ⟨hj',hout⟩) T f k J
        (.inr ⟨i,hd',hne.symm,X.incident_meets I,ht⟩) hn hB
      exact (X.no_partner_regular h J (ho hd') hne.symm (X.incident_meets I) hp.1).elim
    exact .inr ⟨hu,j,hj,hne.symm,hj',fun he => hj' (disp_unsettled X h hi J he),f,k,J⟩
  have hj' : i ∈ rest X := mem_sdiff.mpr ⟨hu,hd'⟩
  have hp : needed X U s i T b := by
    by_cases hf' : ∃ j ∈ family X, j ≠ i ∧ ¬ Disjoint T (X.entry j)
    · obtain ⟨j,hj,hne,hm⟩ := hf'
      obtain ⟨l,hl,f,r,_,_,J⟩ := X.opposite_site h I
        ⟨_,X.entry_single j,fun he => hne (X.entry.injective he),hm⟩
      obtain rfl := X.other_unique h I (X.incident_meets J) hl hm hne
      rcases hd s K b σ c l hj T f k J hn hY with hr|⟨_,_,_,_,_,_,ht⟩
      · exact (X.no_partner_regular h J (X.further_outside hf) hl.symm (X.incident_meets I) hr.1).elim
      exact .inr ⟨_,hj,hl,hm,ht⟩
    exact .inl ⟨hI,hf'⟩
  obtain ⟨ht,hr⟩ := hb b σ c i hj' T e k I hp hn hB
  exact .inl ⟨ht,X.fulfill_lift (B := fun b : Bool => if b then Q else R) false hr⟩

end Draft14
end
end Tuza.ColorPlan.RegularIndex
