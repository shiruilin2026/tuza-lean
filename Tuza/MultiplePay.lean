import Tuza.MultipleLists

/-! # Joint purchases for two linked demands (§16)

When both demands receive requests, buy a single common red in
the saving event. Otherwise pay each demand on activation.
-/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open Tuza.Tickets
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section

def outerCovered (C : ColorPlan G F) (e : Sym2 V) (c : V → Bool)
    (Z : Finset (Sym2 V)) :=
  ∀ a ∈ C.blue, ∀ r ∉ extended G F, {e,a,r} ∈ triangles G →
    Simultaneous c e a → ¬ Disjoint {e,a,r} Z

def takeOuter (C : ColorPlan G F) (e : Sym2 V) (c : V → Bool) : Finset (Sym2 V) :=
  if longTake e (C.outerTests e) c then {e} else ∅

theorem outer_hit (C : ColorPlan G F) (e : Sym2 V) (c : V → Bool)
    {Z : Finset (Sym2 V)} (hZ : C.takeOuter e c ⊆ Z) :
    C.outerCovered e c Z := by
  intro a ha r hr ht hx
  have he : longTake e (C.outerTests e) c := ⟨a,mem_filter.mpr ⟨ha,r,hr,ht⟩,hx⟩
  exact not_disjoint_iff.mpr ⟨e,by simp,hZ (by simp [takeOuter,he])⟩

theorem outer_card (C : ColorPlan G F) (e : Sym2 V) (c : V → Bool) :
    ((C.takeOuter e c).card : ℚ) = bit (longTake e (C.outerTests e) c) := by
  by_cases hh : longTake e (C.outerTests e) c <;> simp [takeOuter,hh]

theorem MultipleLengths.both_requested (A : C.MultipleLengths u v x)
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
    (hb : (C.baseTriangles s(u,x)).card = 2)
    (hx : 2 ≤ (C.exteriorBases s(v,x)).card) :
    ∃ buy : (V → Bool) → Finset (Sym2 V),
      (∀ c, C.outerCovered s(u,x) c (buy c) ∧ C.outerCovered s(v,x) c (buy c)) ∧
      22 + 77/4 + 72 * (𝔼 c, ((buy c).card : ℚ)) - 2*(39/4) ≤ 86 := by
  obtain ⟨y,z,hy,hy',hz,hz',hc,hh⟩ := A.hits h hinj hb hx
  let E := twoSavingsEvent (G := G) (F := F) (C.basicTips u x ∪ C.basicTips v x) u v x y z
  let pick := fun c : V → Bool => if c x = c y then s(x,y) else s(x,z)
  let buy := fun c => if E c then ({pick c} : Finset _) else
    C.takeOuter s(u,x) c ∪ C.takeOuter s(v,x) c
  refine ⟨buy,?_,?_⟩
  · intro c
    by_cases hE : E c
    · have hp {e} (he : e = s(u,x) ∨ e = s(v,x)) : C.outerCovered e c (buy c) := by
        intro a ha r hr ht hx
        have heq : r = pick c := hh c hE e he _ ha _ hr ht hx
        exact not_disjoint_iff.mpr ⟨r,by simp,by simp [buy,hE,heq]⟩
      exact ⟨hp (.inl rfl),hp (.inr rfl)⟩
    simp only [buy,hE,↓reduceIte]
    exact ⟨C.outer_hit _ _ subset_union_left,C.outer_hit _ _ subset_union_right⟩
  have hc' : 1/64 ≤ mass E := hc
  have hcost : (𝔼 c, ((buy c).card : ℚ)) ≤
      mass (longTake s(u,x) (C.outerTests s(u,x))) +
      mass (longTake s(v,x) (C.outerTests s(v,x))) - mass E := by
    unfold mass
    rw [← expect_add_distrib,← expect_sub_distrib]
    apply expect_le_expect
    intro c _
    by_cases hE : E c
    · have h₁ : Cut.same c s(u,x) = false := by simp [hE.1]
      have h₂ : Cut.same c s(v,x) = false := by simp [hE.2.1]
      have h₃ : (c x = c y) ∨ (c x = c z) := by
        have hne := hE.2.2.1
        revert hne
        cases c x <;> cases c y <;> cases c z <;> decide
      rcases h₃ with hyc|hzc
      · have hu := hy.taken h.feasible h₁ (by simp [hyc])
        have hv := hy'.taken h.feasible h₂ (by simp [hyc])
        simp [buy,hE,hu,hv]
      have hu := hz.taken h.feasible h₁ (by simp [hzc])
      have hv := hz'.taken h.feasible h₂ (by simp [hzc])
      simp [buy,hE,hu,hv]
    simp only [buy,hE,↓reduceIte,Credits.bit_no (not_false),sub_zero,← outer_card]
    exact_mod_cast card_union_le _ _
  obtain ⟨hf,he,_⟩ := A.arms h
  have hS := (h.feasible.valid _ A.single).subset (mem_singleton_self _)
  obtain ⟨h₁,h₂⟩ := A.counts h hinj
  have h₃ := A.two
  have h₄ := A.short
  have hu := outerTests_rate (C := C) h.feasible (triangle_subset_edges G hS he) (n := 3) (by omega)
  have hv := outerTests_rate (C := C) h.feasible (triangle_subset_edges G hS hf) (n := 4) (by omega)
  norm_num [halfPow] at hu hv
  linarith only [hcost,hu,hv,hc']

end
end Tuza.ColorPlan
