import Tuza.DuoSpins

/-! # Shared exterior activation saves at least one unit per 64 colorings -/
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

namespace DoubleOption

def shared (α x y u v : V) (p q : Sym2 V) : Event V :=
  fun c => ¬act s(α,x) p c ∧ ¬act s(α,y) q c ∧
    act s(α,x) s(x,u) c ∧ act s(α,y) s(y,u) c ∧
    ¬act s(α,x) s(x,v) c ∧ ¬act s(α,y) s(y,v) c

omit [Fintype V] [DecidableEq V] in
theorem active_state {c : V → Bool} (hx : spin α x false c) (hu : spin α u true c)
    (hv : spin α v false c) : act s(α,x) s(x,u) c ∧ ¬act s(α,x) s(x,v) c := by
  simp only [spin,act,Simultaneous,Cut.same_mk] at *
  cases hc : c α <;> simp [hc] at hx hu hv <;> simp [hx,hu,hv]

include h in
theorem shared_mass (M : C.DoubleOption α x y u v)
    (A : C.Primary s(α,x) p r) (B : C.Primary s(α,y) q s) (hn : r ≠ s) :
    1/64 ≤ mass (shared α x y u v p q) := by
  obtain ⟨z,b,hzp,hzr,hαz,hxz,hyz,hzu,hzv,hz⟩ := M.inactive h A
  obtain ⟨w,d,hwq,hws,hαw,hyw,hxw,hwu,hwv,hw⟩ := M.swap.inactive h B
  have hzw : z ≠ w := by
    rintro rfl
    exact hn (C.same_tip_tag h M.single (by simp [tri]) (tip_edge _ _ _) A.triangle B.triangle
      A.tag B.tag hzp hzr hwq hws).1
  have hαx := (M.xu.single.rev.adj h.feasible).ne
  have hαy := (M.yu.single.rev.adj h.feasible).ne
  have hαu := M.xu.red.rev.adj.ne
  have hαv := M.xv.red.rev.adj.ne
  have hxy := (show G.Adj x y from h.feasible.occupied_edges
    (IsFeasible.single_sub M.single (by simp [tri] : s(x,y) ∈ _))).ne
  have hxu := (M.xu.base.adj h.feasible).ne
  have hxv := (M.xv.base.adj h.feasible).ne
  have hyu := (M.yu.base.adj h.feasible).ne
  have hyv := (M.yv.base.adj h.feasible).ne
  have huv := M.ne
  let bits (a : V) := if a = z then b else if a = w then d else if a = u then true else false
  let U : Finset V := {x,y,z,w,u,v}
  have hU : α ∉ U := by simp [U,hαx,hαy,hαz,hαw,hαu,hαv]
  have hc : U.card = 6 := by
    unfold U
    rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,
      card_pair]
    all_goals simp; grind only
  have hh := all_spins α U bits hU
  rw [hc,show Credits.halfPow 6 = 1/64 by decide +kernel] at hh
  rw [←hh]
  apply mass_le
  intro c H
  simp only [U,forall_mem_insert] at H
  simp [bits,hxz,hxw,hxu,hyz,hyw,hyu,hzw.symm,hzu.symm,hwu.symm,hzv.symm,hwv.symm,huv.symm] at H
  obtain ⟨hx,hy,hz',hw',hu,hv⟩ := H
  obtain ⟨ha,hb⟩ := active_state hx hu hv
  obtain ⟨hd,he⟩ := active_state hy hu hv
  exact ⟨hz c hx hz',hw c hy hw',ha,hd,hb,he⟩

end DoubleOption
end
end Tuza.ColorPlan
