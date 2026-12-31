import Tuza.FanMoveBill

/-! # A payment with two half-edge charges at each reconfigured fan -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

def moveLong (s : X.moveSites) : Sym2 V :=
  Classical.choose (show ∃ e, C.FanWitness (X.entry s) e (X.introduced s) from by
    obtain ⟨_,A⟩ := X.moved s
    obtain ⟨_,_,_,_,_,H⟩ := A.position
    exact ⟨_,H⟩)

theorem moveLong_ok (s : X.moveSites) :
    C.FanWitness (X.entry s) (X.moveLong s) (X.introduced s) :=
  Classical.choose_spec (show ∃ e, C.FanWitness (X.entry s) e (X.introduced s) from by
    obtain ⟨_,A⟩ := X.moved s
    obtain ⟨_,_,_,_,_,H⟩ := A.position
    exact ⟨_,H⟩)

def movePay (c : V → Bool) :=
  Cut.select G c (univ.image X.moveLong) false ∪ Cut.select G c X.moveReds true

theorem move_cost : 2 * (𝔼 c, ((X.movePay c).card : ℝ)) ≤ 2 * (X.moveSites.card : ℝ) := by
  have hl : (univ.image X.moveLong).card ≤ X.moveSites.card := by
    exact card_image_le.trans (by rw [card_univ,Fintype.card_coe])
  have hr : X.moveReds.card ≤ X.moveSites.card := by
    exact card_image_le.trans (by rw [card_univ,Fintype.card_coe])
  have hh := (((paid_select G _ false).mono hl).union ((paid_select G _ true).mono hr)).real
  rw [Nat.cast_add,← two_mul] at hh
  exact hh

theorem move_buys (c : V → Bool) (hr : r ∈ X.moveReds) (hc : Cut.same c r = true) :
    r ∈ X.movePay c := by
  obtain ⟨s,_,rfl⟩ := mem_image.mp hr
  exact mem_union_right _ (paid_mem (X.moveLong_ok s).red_actual.1
    (mem_image_of_mem _ (mem_univ s)) hc)

include h hi
theorem move_hits (K : C.BlockKit) (b : Bool) (σ : C.B → Fin 3) (c : V → Bool)
    (hs : i ∈ X.moveSites) (I : C.Incidence (X.entry i) T e k)
    (hn : ¬ K.secured b σ c T) : ¬ Disjoint T (X.movePay c) := by
  let s : X.moveSites := ⟨i,hs⟩
  have W := X.moveLong_ok s
  have hh := W.protection h hi I hn (Subset.refl _) true
  intro hd
  apply hh (hd.mono_right (union_subset_union ?_ ?_))
  · intro x hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    obtain ⟨h₁,hg⟩ := Cut.mem_prune.mp h₁
    obtain rfl := mem_singleton.mp h₁
    exact paid_mem hg (mem_image_of_mem _ (mem_univ s)) h₂
  intro x hx
  simp only [Cut.redPayment,true_or,and_true] at hx
  split at hx
  next hc =>
    obtain rfl := mem_singleton.mp hx
    exact paid_mem W.red_actual.1 (mem_image_of_mem _ (mem_univ s)) hc
  simp at hx

def exceptMoves := X.remaining \ X.moveSites

theorem move_rest {p : ℝ} (H : X.CanPay X.exceptMoves p) :
    ∃ A : Bool → (V → Bool) → Edges V,
    (∀ (K : C.BlockKit) b σ c, ∀ i ∈ X.outsideSites, ∀ T e k, C.Incidence (X.entry i) T e k →
      ¬ C.Dispensable (X.entry i) T → ¬ K.secured b σ c T → ¬ Disjoint T (A b c)) ∧
    (∀ c, ∀ r ∈ X.moveReds, Cut.same c r = true → r ∈ A true c) ∧
    72 * (𝔼 c, ((A true c).card : ℝ)) + 44 * (𝔼 c, ((A false c).card : ℝ)) ≤
      116 * X.simple.card + p + 116 * X.moveSites.card := by
  obtain ⟨A,ha,hp⟩ := (X.canPay_simple h hi).union H
  refine ⟨fun b c => A b c ∪ X.movePay c,?_,
    fun c _ hr hc => mem_union_right _ (X.move_buys c hr hc),?_⟩
  · intro K b σ c i hI T e k I hd hn hdis
    by_cases hm : i ∈ X.moveSites
    · exact X.move_hits h hi K b σ c hm I hn (hdis.mono_right subset_union_right)
    have hu : i ∈ X.simple ∪ X.exceptMoves := by
      by_cases hs : i ∈ X.strong
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hs,(mem_sdiff.mp hI).2⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hs⟩,hm⟩)
    exact ha K b σ c i hu T e k I hd hn (hdis.mono_right subset_union_left)
  have hh (b) : (𝔼 c, ((A b c ∪ X.movePay c).card : ℝ)) ≤
      (𝔼 c, ((A b c).card : ℝ)) + 𝔼 c, ((X.movePay c).card : ℝ) := by
    rw [← expect_add_distrib]
    exact expect_le_expect fun c _ => by exact_mod_cast card_union_le _ _
  linarith only [hp,X.move_cost,hh true,hh false]

end
end Tuza.ColorPlan.RegularIndex
