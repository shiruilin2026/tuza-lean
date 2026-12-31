import Tuza.StrongBudget
import Tuza.FanPayment

/-! # Combining independent payments at nonregular sites

Every payment here is a set of graph purchases as a function of the
branch and vertex bits. The block choices are arbitrary. The rules that
also request regular protection are combined separately.
-/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable {U W : Finset (Fin (singleCount F))} {p q : ℝ}

/-- The graph obligation is for every retained incidence and every
coloring. Costs are scaled by the two branch weights. -/
def CanPay (X : C.RegularIndex) (U : Finset (Fin (singleCount F))) (p : ℝ) : Prop :=
  ∃ A : Bool → (V → Bool) → Edges V,
    (∀ (K : C.BlockKit) b σ c, ∀ i ∈ U, ∀ T e k, C.Incidence (X.entry i) T e k →
      ¬ C.Dispensable (X.entry i) T → ¬ K.secured b σ c T → ¬ Disjoint T (A b c)) ∧
    72 * (𝔼 c, ((A true c).card : ℝ)) + 44 * (𝔼 c, ((A false c).card : ℝ)) ≤ p

variable {X}
theorem CanPay.weaken (H : X.CanPay U p) (h : p ≤ q) : X.CanPay U q := by
  obtain ⟨A,ha,hp⟩ := H
  exact ⟨A,ha,hp.trans h⟩

theorem CanPay.union (H : X.CanPay U p) (D : X.CanPay W q) : X.CanPay (U ∪ W) (p + q) := by
  obtain ⟨A,ha,hp⟩ := H
  obtain ⟨B,hb,hq⟩ := D
  refine ⟨fun b c => A b c ∪ B b c,?_,?_⟩
  · intro K b σ c i hi T e k H hn hm hd
    rcases mem_union.mp hi with hu|hw
    · exact ha K b σ c i hu T e k H hn hm (hd.mono_right subset_union_left)
    exact hb K b σ c i hw T e k H hn hm (hd.mono_right subset_union_right)
  have hh (b) : (𝔼 c, ((A b c ∪ B b c).card : ℝ)) ≤
      (𝔼 c, ((A b c).card : ℝ)) + 𝔼 c, ((B b c).card : ℝ) := by
    rw [← expect_add_distrib]
    exact expect_le_expect fun c _ => by exact_mod_cast card_union_le _ _
  linarith only [hp,hq,hh true,hh false]

variable (X)
theorem canPay_empty : X.CanPay ∅ 0 := by
  refine ⟨fun _ _ => ∅,?_,?_⟩ <;> simp

theorem canPay_many {ι : Type*} (S : Finset ι) (U : ι → Finset (Fin (singleCount F)))
    (p : ι → ℝ) (H : ∀ i ∈ S, X.CanPay (U i) (p i)) :
    X.CanPay (S.biUnion U) (∑ i ∈ S, p i) := by
  induction S using Finset.induction_on with
  | empty => simpa using X.canPay_empty
  | @insert i S hi ih =>
    rw [biUnion_insert,sum_insert hi]
    exact (H _ (mem_insert_self _ _)).union (ih fun j hj => H _ (mem_insert_of_mem hj))

include h hi
theorem canPay_ordinary (U : Finset (Fin (singleCount F))) :
    X.CanPay U (116 * U.card) := by
  refine ⟨X.ordinaryPay h hi U,?_,X.ordinary_cost h hi U⟩
  intro K b σ c i hU T e k I hn hm hd
  exact X.ordinary_hit h hi K b c σ I ⟨_,I,hn⟩ hm (hd.mono_right
    (subset_biUnion_of_mem (fun i => (X.ordinary h hi i).buy G b c) hU))

theorem canPay_simple : X.CanPay X.simple (116 * X.simple.card) := by
  refine ⟨fun _ => X.simplePay,?_,?_⟩
  · intro K b σ c i hU T e k I _ hm hd
    obtain ⟨ht,_,_,_,f,_,r,_,_,eq⟩ := id I
    have he : e ∈ T := by simp [eq]
    exact disjoint_left.mp hd he (paid_mem (triangle_subset_edges G ht he)
      (X.simple_demand h hi hU I) (I.unpaid hm).1)
  linarith only [X.simple_cost h]

end
end Tuza.ColorPlan.RegularIndex
