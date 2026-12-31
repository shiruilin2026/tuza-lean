import Tuza.DuoUniform

/-! # Paying just the four shared options on tails in §21 -/
namespace Tuza.Requests.Four
open Finset Sym2 Tickets ColorPlan
open Credits (bit halfPow)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {x y z u v w : V}

def options (x y z u v w : V) (c : V → Bool) : Finset (Sym2 V) :=
  if first x y z u v w c then {s(x,v)}
  else if second x y z u v w c then {s(x,w)}
  else (if Htest x z v w c then {s(x,z)} else ∅) ∪
    (if Htest x y v w c then {s(x,y)} else ∅)

omit [Fintype V] in
theorem options_cover (x y z u v w : V) (c : V → Bool) :
    let B := options x y z u v w c
    (act s(x,z) s(z,v) c → Hits B {s(x,z),s(z,v),s(x,v)}) ∧
    (act s(x,z) s(z,w) c → Hits B {s(x,z),s(z,w),s(x,w)}) ∧
    (act s(x,y) s(y,v) c → Hits B {s(x,y),s(y,v),s(x,v)}) ∧
    (act s(x,y) s(y,w) c → Hits B {s(x,y),s(y,w),s(x,w)}) := by
  dsimp only [options]
  split
  next h =>
    obtain ⟨_,_,h₁,h₂,h₃,h₄⟩ := first_state h
    simp [Hits,h₁,h₂,h₃,h₄]
  split
  next h =>
    obtain ⟨_,_,h₁,h₂,h₃,h₄⟩ := second_state h
    simp [Hits,h₁,h₂,h₃,h₄]
  exact ⟨fun ha => ⟨s(x,z),by simp [Htest,ha],by simp⟩,
    fun ha => ⟨s(x,z),by simp [Htest,ha],by simp⟩,
    fun ha => ⟨s(x,y),by simp [Htest,ha],by simp⟩,
    fun ha => ⟨s(x,y),by simp [Htest,ha],by simp⟩⟩

omit [Fintype V] in
theorem options_size (x y z u v w : V) (c : V → Bool) :
    ((options x y z u v w c).card : ℚ) + bit (first x y z u v w c) +
       bit (second x y z u v w c) ≤ bit (Htest x z v w c) + bit (Htest x y v w c) := by
  by_cases hf : first x y z u v w c
  · have ha := first_state hf
    have hs : ¬ second x y z u v w c := fun he => (second_state he).2.2.1 ha.2.2.1
    simp [options,hf,hs,Htest,ha]
  by_cases hs : second x y z u v w c
  · have ha := second_state hs
    simp [options,hf,hs,Htest,ha]
  simp only [options,bit,hf,hs,↓reduceIte,add_zero]
  refine le_trans (Nat.cast_le.mpr (card_union_le _ _)) ?_
  by_cases hl : Htest x z v w c <;> by_cases hr : Htest x y v w c <;> norm_num [hl,hr]

theorem options_cost (h : IsFeasible (triangles G) F)
    (D : C.DoubleOption x z y v w) (A : TicketSingle F x u)
    (B : TicketSingle F y u) (U : TicketOuter G F z u) :
    44 * (𝔼 c, ((options x y z u v w c).card : ℚ)) ≤ 121/4 := by
  have he : (𝔼 c, ((options x y z u v w c).card : ℚ)) + mass (first x y z u v w) +
      mass (second x y z u v w) ≤ mass (Htest x z v w) + mass (Htest x y v w) := by
    unfold mass
    simp only [← expect_add_distrib]
    exact expect_le_expect fun c _ => options_size x y z u v w c
  have hn := distinct h D A B U
  rw [first,second,rate hn,rate hn] at he
  have h₁ : mass (Htest x z v w) ≤ 3/8 :=
    double_rate h (D.xu.single.rev.adj h) (option_trial h D.xu) (option_trial h D.xv)
  have h₂ : mass (Htest x y v w) ≤ 3/8 :=
    double_rate h (D.yu.single.rev.adj h) (option_trial h D.yu) (option_trial h D.yv)
  linarith only [he,h₁,h₂]

end
end Tuza.Requests.Four

namespace Tuza.ColorPlan.ShortDuo
open Finset Sym2
open scoped BigOperators
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S : Finset (Sym2 V)} {e f g k r a : Sym2 V}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
  (D : C.ShortDuo S e f g r r)
include h hi D

theorem restrictions_four (K : C.BlockKit) (H : C.ExteriorOption g k) (A : C.BaseKey e a)
    (hc : 4 ≤ (C.exteriorOptions e).card + (C.exteriorOptions g).card) :
    K.TailBudget S (fun p t _ => p = g ∨ p = e ∧ t ≠ r) (121/4) := by
  obtain ⟨x,y,z,u,rfl,rfl,rfl,rfl,rfl,R,ht,hu⟩ := D.common_shape h
  obtain ⟨v,w,M⟩ := DoubleOption.of_two h.feasible D.single (D.four_options h hi H A hc)
  have X := D.partner_ticket h H D.left D.eg D.first ht
  have Y := D.partner_ticket h H D.right D.fg D.second hu
  refine ⟨fun c _ => Requests.Four.options x y z u v w c,?_,?_⟩
  · intro c σ T p t I hp hm
    obtain ⟨h₁,h₂,h₃,h₄⟩ := Requests.Four.options_cover x y z u v w c
    rcases D.six h hi (M.has_left h.feasible) (M.flip.has_left h.feasible)
        (M.swap.has_left h.feasible) (M.swap.flip.has_left h.feasible) M.red_ne I with
      ⟨rfl,rfl|rfl|rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩
    · exact False.elim (hp.elim D.eg fun hz => hz.2 rfl)
    · exact I.hit_of_named hm M.xu.red.rev.out
        (by rw [←tri_edges,tri_rotate]; exact M.xu.triangle h.feasible) h₁
    · exact I.hit_of_named hm M.xv.red.rev.out
        (by rw [←tri_edges,tri_rotate]; exact M.xv.triangle h.feasible) h₂
    · exact False.elim (hp.elim D.fg fun hz => D.ef.symm hz.1)
    · exact I.hit_of_named hm M.yu.red.rev.out
        (by rw [←tri_edges,tri_rotate]; exact M.yu.triangle h.feasible) h₃
    exact I.hit_of_named hm M.yv.red.rev.out
      (by rw [←tri_edges,tri_rotate]; exact M.yv.triangle h.feasible) h₄
  simpa only [Fintype.expect_const] using Requests.Four.options_cost h.feasible M X Y R

end Tuza.ColorPlan.ShortDuo
