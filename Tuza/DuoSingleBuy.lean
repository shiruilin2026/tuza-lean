import Tuza.DuoSingleChance

/-! # Prices for simultaneous purchase with one or two shared reds -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


variable {α x y z w u v : V}


open Credits (bit halfPow)
open scoped Classical
namespace MultipleLengths
variable (A : C.MultipleLengths u v x)
include h A


theorem solo_buy (hx : (C.exteriorBases s(v,x)).card = 0)
    (hy : (C.exteriorBases s(u,x)).card = 2) (E : (V → Bool) → Prop)
    (hh : ∀ c, E c → ∃ y, C.soloEvent u v x y c ∧
      C.BasicKey s(v,x) s(x,y) ∧ C.ExteriorOption s(u,x) s(x,y))
    {q : ℚ} (hprice : 117/2 - 72 * mass E ≤ q) :
    ∃ buy : (V → Bool) → Edges V,
      (∀ c, C.outerCovered s(u,x) c (buy c) ∧ C.outerCovered s(v,x) c (buy c)) ∧
      72 * (𝔼 c, ((buy c).card : ℚ)) ≤ q := by
  have : Nonempty V := ⟨x⟩
  choose! pick hp hB hJ using hh
  let buy := fun c => if E c then ({s(x,pick c)} : Edges V) else
    C.takeOuter s(u,x) c ∪ C.takeOuter s(v,x) c
  refine ⟨buy,?_,?_⟩
  · intro c
    by_cases hE : E c
    · simp only [buy,hE,↓reduceIte]
      have hm := hp c hE
      exact ⟨soloCovered hm.2.2.1 (fun z hz => hm.2.2.2 z (mem_union_left _ hz)),
        soloCovered hm.2.2.1 (fun z hz => hm.2.2.2 z (mem_union_right _ hz))⟩
    simp only [buy,hE,↓reduceIte]
    exact ⟨C.outer_hit _ _ subset_union_left,C.outer_hit _ _ subset_union_right⟩
  have hcost : (𝔼 c, ((buy c).card : ℚ)) ≤
      mass (longTake s(u,x) (C.outerTests s(u,x))) +
      mass (longTake s(v,x) (C.outerTests s(v,x))) - mass E := by
    unfold mass
    rw [← expect_add_distrib,← expect_sub_distrib]
    apply expect_le_expect
    intro c _
    by_cases hE : E c
    · obtain ⟨hu,hv⟩ := solo_take h (hB c hE) (hJ c hE) (hp c hE)
      simp [buy,hE,hu,hv]
    simp only [buy,hE,↓reduceIte,Credits.bit_no (not_false),sub_zero,← outer_card]
    exact_mod_cast card_union_le _ _
  obtain ⟨hf,he,_⟩ := A.arms h
  have hS := (h.feasible.valid _ A.single).subset (mem_singleton_self _)
  have hu := outerTests_rate (C := C) h.feasible (triangle_subset_edges G hS he)
    (n := 3) (by rw [A.short,hy])
  have hv := outerTests_rate (C := C) h.feasible (triangle_subset_edges G hS hf)
    (n := 2) (by rw [A.two,hx])
  norm_num [halfPow] at hu hv
  linarith only [hcost,hu,hv,hprice]

omit h in
theorem solo_count (hx : (C.exteriorBases s(v,x)).card = 0)
    (hy : (C.exteriorBases s(u,x)).card = 2) :
    (C.soloTips u x).card + (C.soloTips v x).card ≤ 5 := by
  have ha := C.soloTips_card u x
  have hb := C.soloTips_card v x
  rw [A.short,hy] at ha
  rw [A.two,hx] at hb
  omega

theorem one_shared_buy (hx : (C.exteriorBases s(v,x)).card = 0)
    (hy : (C.exteriorBases s(u,x)).card = 2)
    (H : C.BasicKey s(v,x) t) (J : C.ExteriorOption s(u,x) t) :
    ∃ buy : (V → Bool) → Edges V,
      (∀ c, C.outerCovered s(u,x) c (buy c) ∧ C.outerCovered s(v,x) c (buy c)) ∧
      72 * (𝔼 c, ((buy c).card : ℚ)) ≤ 459/8 := by
  obtain ⟨y,rfl,h₁,h₂⟩ := A.shared_tip h H J
  have hc := A.solo_count hx hy
  have hm := card_union_add_card_inter (C.soloTips u x) (C.soloTips v x)
  have hi := card_pos.mpr (show (C.soloTips u x ∩ C.soloTips v x).Nonempty from
    ⟨y,mem_inter.mpr ⟨h₁,h₂⟩⟩)
  have hs := A.solo_chance h (n := 3) h₁ (by
    rw [card_erase_of_mem (mem_union_left _ h₁)]
    omega)
  refine A.solo_buy h hx hy (C.soloEvent u v x y) (fun _ hh => ⟨_,hh,H,J⟩) ?_
  norm_num [halfPow] at hs
  linarith only [hs]

theorem two_shared_buy (hx : (C.exteriorBases s(v,x)).card = 0)
    (hy : (C.exteriorBases s(u,x)).card = 2)
    (H : C.BasicKey s(v,x) t) (J : C.ExteriorOption s(u,x) t)
    (H' : C.BasicKey s(v,x) r) (J' : C.ExteriorOption s(u,x) r) (hne : t ≠ r) :
    ∃ buy : (V → Bool) → Edges V,
      (∀ c, C.outerCovered s(u,x) c (buy c) ∧ C.outerCovered s(v,x) c (buy c)) ∧
      72 * (𝔼 c, ((buy c).card : ℚ)) ≤ 54 := by
  obtain ⟨y,rfl,h₁,h₂⟩ := A.shared_tip h H J
  obtain ⟨z,rfl,h₃,h₄⟩ := A.shared_tip h H' J'
  have hyz : y ≠ z := by rintro rfl; exact hne rfl
  have hc := A.solo_count hx hy
  have hm := card_union_add_card_inter (C.soloTips u x) (C.soloTips v x)
  have hi : 1 < (C.soloTips u x ∩ C.soloTips v x).card := one_lt_card_iff.mpr
    ⟨_,_,mem_inter.mpr ⟨h₁,h₂⟩,mem_inter.mpr ⟨h₃,h₄⟩,hyz⟩
  have hs := A.solo_chance h (n := 2) h₁ (by
    rw [card_erase_of_mem (mem_union_left _ h₁)]
    omega)
  have ht := A.solo_chance h (n := 2) h₃ (by
    rw [card_erase_of_mem (mem_union_left _ h₃)]
    omega)
  let E := fun c => C.soloEvent u v x y c ∨ C.soloEvent u v x z c
  have hh : mass (C.soloEvent u v x y) + mass (C.soloEvent u v x z) ≤ mass E := by
    unfold mass
    rw [← expect_add_distrib]
    apply expect_le_expect
    intro c _
    by_cases hu : C.soloEvent u v x y c
    · have hv : ¬ C.soloEvent u v x z c := fun hv =>
        J'.1 ((hu.2.2.2 z (mem_union_left _ h₃) hyz.symm).mp hv.2.2.1)
      simp [hu,hv,E]
    simp [hu,E]
  refine A.solo_buy h hx hy E ?_ ?_
  · intro c he
    rcases he with he|he
    · exact ⟨_,he,H,J⟩
    exact ⟨_,he,H',J'⟩
  norm_num [halfPow] at hs ht
  linarith only [hs,ht,hh]

end MultipleLengths
end
end Tuza.ColorPlan
