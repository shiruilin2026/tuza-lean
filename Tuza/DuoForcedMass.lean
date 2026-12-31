import Tuza.DuoForcedShape

/-! # A saving on two disjoint sets of five color bits -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


variable {α x y z w u v : V}
open Tuza.Requests
open scoped Classical

namespace DuoTriple
open DoubleOption

omit [Fintype V] [DecidableEq V] in
theorem no_loop (α y : V) (c : V → Bool) : ¬act s(α,y) s(y,y) c := by
  simp [act,Simultaneous,Cut.same_mk]

include h in
theorem shared_five (hs : {tri α x y} ∈ F) (XU : C.TicketUse x u α)
    (XV : C.TicketUse x v α) (hyu : y ≠ u) (hyv : y ≠ v) (huv : u ≠ v)
    (A : C.Primary s(α,x) p r) :
    1/32 ≤ mass (shared α x y u v p s(y,y)) := by
  obtain ⟨z,b,_,_,hαz,hxz,hyz,hzu,hzv,hz⟩ := inactive_left h hs XU XV A
  have hαx := (XU.single.rev.adj h.feasible).ne
  have hαy := (show G.Adj α y from h.feasible.occupied_edges
    (IsFeasible.single_sub hs (tip_edge α x y))).ne
  have hαu := XU.red.rev.adj.ne
  have hαv := XV.red.rev.adj.ne
  have hxy := (show G.Adj x y from h.feasible.occupied_edges
    (IsFeasible.single_sub hs (by simp [tri] : s(x,y) ∈ _))).ne
  have hxu := (XU.base.adj h.feasible).ne
  have hxv := (XV.base.adj h.feasible).ne
  let bits (a : V) := if a = z then b else if a = u then true else false
  let U : Finset V := {x,y,z,u,v}
  have hU : α ∉ U := by simp [U,hαx,hαy,hαz,hαu,hαv]
  have hc : U.card = 5 := by
    unfold U
    rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,card_pair]
    all_goals simp; grind only
  have hh := all_spins α U bits hU
  rw [hc,show Credits.halfPow 5 = 1/32 by decide +kernel] at hh
  rw [←hh]
  apply mass_le
  intro c H
  simp only [U,forall_mem_insert] at H
  simp [bits,hxz,hxu,hyz,hyu,hzu.symm,hzv.symm,huv.symm] at H
  obtain ⟨hx,hy,hz',hu,hv⟩ := H
  obtain ⟨ha,hb⟩ := active_state hx hu hv
  obtain ⟨hd,he⟩ := active_state hy hu hv
  exact ⟨hz c hx hz',no_loop _ _ _,ha,hd,hb,he⟩

variable (M : C.DuoTriple α x y u v)
include h M

theorem mass_left (A : C.Primary s(α,x) p r) : mass (active α x u v p) ≤ 7/16 := by
  have hf : C.Tests s(α,x) {p,s(x,u),s(x,v)} := by
    intro a ha
    rw [mem_insert,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact A.trial
    · exact Four.option_trial h.feasible M.xu
    exact Four.option_trial h.feasible M.xv
  have hh := demand_rate h.feasible (M.xu.single.rev.adj h.feasible) hf
  have hl := Credits.halfPow_anti (show ({p,s(x,u),s(x,v)} : Finset _).card ≤ 3 from card_le_three)
  rw [show Credits.halfPow 3 = 1/8 by decide +kernel] at hl
  unfold active
  linarith only [hh,hl]

theorem mass_right : mass (active α y u v s(y,y)) ≤ 3/8 := by
  have hf : C.Tests s(α,y) {s(y,u),s(y,v)} := by
    intro a ha
    rw [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact Four.option_trial h.feasible M.yu
    exact M.yv.trial
  have hh := demand_rate h.feasible (M.yu.single.rev.adj h.feasible) hf
  have hl := Credits.halfPow_anti (show ({s(y,u),s(y,v)} : Finset _).card ≤ 2 from card_le_two)
  rw [show Credits.halfPow 2 = 1/4 by decide +kernel] at hl
  have he : active α y u v s(y,y) = anyAct s(α,y) {s(y,u),s(y,v)} := by
    ext c
    simp [active,anyAct,no_loop]
  rw [he]
  linarith only [hh,hl]

theorem cost (A : C.Primary s(α,x) p r) :
    72 * (𝔼 c, ((purchase α x y u v p s(y,y) c).card : ℚ)) ≤ 54 := by
  have he : (𝔼 c, ((purchase α x y u v p s(y,y) c).card : ℚ)) + mass (shared α x y u v p s(y,y)) +
      mass (shared α x y v u p s(y,y)) ≤ mass (active α x u v p) + mass (active α y u v s(y,y)) := by
    unfold mass
    simp only [←expect_add_distrib]
    exact expect_le_expect fun c _ => saving α x y u v p s(y,y) c
  have hyu := (M.yu.base.adj h.feasible).ne
  have hyv := (show G.Adj y v from triangle_subset_edges G M.yv.triangle (by simp : s(y,v) ∈ _)).ne
  linarith only [he,shared_five h M.single M.xu M.xv hyu hyv M.ne A,
    shared_five h M.single M.xv M.xu hyv hyu M.ne.symm A,M.mass_left h A,M.mass_right h]

end DuoTriple
end
end Tuza.ColorPlan
