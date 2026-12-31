import Tuza.Direct16Low
import Tuza.MultiplePay

/-! ## §16. Both linked demands have an incoming request

The shared red is bought instead of both demands on the saving event.
Keeping the explicit choice records the ownership of every edge and
which vertex bits are used. -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {e f g k r p q d t : Sym2 V} {u v x y z : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

namespace RegularIndex
open Tuza.Requests
open Draft14 (Coin)
variable {X : C.RegularIndex} {i : Fin (singleCount F)}
    (A : X.MultipleRow i) (K : C.BlockKit) (P : X.Plans)

namespace MultipleRow

open Credits (bit halfPow)

theorem both16 {u v x : V} (D : C.MultipleLengths u v x)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (hb : (C.baseTriangles s(u,x)).card = 2)
    (hx : 2 ≤ (C.exteriorBases s(v,x)).card) :
    ∃ buy : (V → Bool) → Edges V, Cut.Reads 21 buy ∧
      (∀ c, ∀ e ∈ buy c, e ∈ tri u v x ∨ e ∉ extended G F) ∧
      (∀ c, C.outerCovered s(u,x) c (buy c) ∧ C.outerCovered s(v,x) c (buy c)) ∧
      22 + 77/4 + billed16 buy - 2*(39/4) ≤ 86 := by
  obtain ⟨y,z,hy,hy',hz,hz',hc,hh⟩ := D.hits h hi hb hx
  let E := twoSavingsEvent (G := G) (F := F) (C.basicTips u x ∪ C.basicTips v x) u v x y z
  let pick := fun c : V → Bool => if c x = c y then s(x,y) else s(x,z)
  let buy := fun c => if E c then ({pick c} : Finset _) else
    C.takeOuter s(u,x) c ∪ C.takeOuter s(v,x) c
  refine ⟨buy,?_,?_,?_,?_⟩
  · let L := C.basicTips u x ∪ C.basicTips v x
    have hL : L.card ≤ 3 :=
      (card_union_le _ _).trans (by rw [C.card_basicTips,C.card_basicTips,D.short,D.two])
    have he : Cut.Reads 8 (fun c => (E c,pick c)) := by
      let M : Finset V := {u,v,x,y,z}
      have hm : M.card ≤ 5 := by
        exact (card_insert_le _ _).trans (Nat.succ_le_succ
          ((card_insert_le _ _).trans (Nat.succ_le_succ
            ((card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)))))
      refine ⟨M ∪ L,(card_union_le _ _).trans (Nat.add_le_add hm hL),?_⟩
      intro c t ht
      have heq (a) (ha : a ∈ M) := ht a (mem_union_left L ha)
      have hu := heq u (by simp [M])
      have hv := heq v (by simp [M])
      have hx := heq x (by simp [M])
      have hy := heq y (by simp [M])
      have hz := heq z (by simp [M])
      have hall : (∀ a ∈ L, (c a = c x ↔ s(x,a) ∈ extended G F)) ↔
          (∀ a ∈ L, (t a = t x ↔ s(x,a) ∈ extended G F)) := by
        apply forall_congr'
        intro a
        apply forall_congr'
        intro ha
        rw [ht a (mem_union_right _ ha),hx]
      apply Prod.ext
      · change E c = E t
        unfold E twoSavingsEvent
        rw [hall,hu,hv,hx,hy,hz]
      change pick c = pick t
      simp [pick,hx,hy]
    have h₂ := (C.takeOuter_local s(u,x)).binary (C.takeOuter_local s(v,x))
    refine (he.by_two h₂ buy ?_).mono ?_
    · intro c t heq hZ
      obtain ⟨he',hp'⟩ := Prod.mk.inj heq
      unfold buy
      rw [he',hp',hZ]
    obtain ⟨h₁,h₂⟩ := D.counts h hi
    rw [D.short,D.two]
    omega
  · intro c e he
    unfold buy at he
    split at he
    · right
      rw [mem_singleton.mp he]
      unfold pick
      split
      · exact hy.1
      exact hz.1
    left
    rcases mem_union.mp he with he|he
    · unfold takeOuter at he
      split at he
      · exact (mem_singleton.mp he).symm ▸ tip_edge ..
      exact False.elim (notMem_empty _ he)
    unfold takeOuter at he
    split at he
    · rw [mem_singleton.mp he]; simp [tri]
    exact False.elim (notMem_empty _ he)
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
  obtain ⟨hf,he,_⟩ := D.arms h
  have hS := (h.feasible.valid _ D.single).subset (mem_singleton_self _)
  obtain ⟨h₁,h₂⟩ := D.counts h hi
  have h₃ := D.two
  have h₄ := D.short
  have hu := outerTests_rate (C := C) h.feasible (triangle_subset_edges G hS he) (n := 3) (by omega)
  have hv := outerTests_rate (C := C) h.feasible (triangle_subset_edges G hS hf) (n := 4) (by omega)
  norm_num [halfPow] at hu hv
  unfold billed16
  linarith only [hcost,hu,hv,hc']


end MultipleRow
end RegularIndex

end
end Tuza.ColorPlan
