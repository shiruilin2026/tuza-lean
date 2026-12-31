import Tuza.DuoCheap
import Tuza.DuoPrepaid

/-! # Two light receipts and a shared exterior payment -/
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


variable {α x y z u v : V}
open Tuza.Requests
open Credits (bit)
open scoped Classical

namespace DuoTriple

def discount (e f p b q : Sym2 V) : Event V :=
  fun c => ¬act e p c ∧ act e b c ∧ act f q c

def hybrid (e f p b q s : Sym2 V) (c : V → Bool) : Edges V :=
  if discount e f p b q c then {s} else
    (if anyAct e {p,b} c then {e} else ∅) ∪ (if act f q c then {f} else ∅)

omit [Fintype V] in
theorem hybrid_cost (e f p b q s : Sym2 V) (c : V → Bool) :
    ((hybrid e f p b q s c).card : ℚ) + bit (discount e f p b q c) ≤
      bit (anyAct e {p,b} c) + bit (act f q c) := by
  by_cases hd : discount e f p b q c
  · have he : anyAct e {p,b} c := ⟨b,by simp,hd.2.1⟩
    simp [hybrid,hd,he,hd.2.2]
  rw [hybrid,ite_eq_right hd]
  refine le_trans (add_le_add_left (Nat.cast_le.mpr (card_union_le _ _)) _) ?_
  by_cases he : anyAct e {p,b} c <;> by_cases hf : act f q c <;> norm_num [he,hf,hd]

omit [Fintype V] in
theorem hybrid_hits {c : V → Bool} (r : Sym2 V)
    (ht : T = {e,p,r} ∧ act e p c ∨ T = {e,b,s} ∧ act e b c ∨ T = {f,q,s} ∧ act f q c) :
    ¬Disjoint T (hybrid e f p b q s c) := by
  unfold hybrid
  split
  next hd =>
    rcases ht with ⟨_,ha⟩|⟨rfl,_⟩|⟨rfl,_⟩
    · exact False.elim (hd.1 ha)
    · simp
    simp
  rcases ht with ⟨rfl,ha⟩|⟨rfl,ha⟩|⟨rfl,ha⟩
  · have he : anyAct e {p,b} c := ⟨p,by simp,ha⟩
    exact not_disjoint_iff.mpr ⟨e,by simp,mem_union_left _ (by simp [he])⟩
  · have he : anyAct e {p,b} c := ⟨b,by simp,ha⟩
    exact not_disjoint_iff.mpr ⟨e,by simp,mem_union_left _ (by simp [he])⟩
  exact not_disjoint_iff.mpr ⟨f,by simp,mem_union_right _ (by simp [ha])⟩

variable (M : C.DuoTriple α x y u v)
include h M

theorem hybrid_saving (A : C.Primary s(α,x) p r) :
    1/16 ≤ mass (discount s(α,x) s(α,y) p s(x,v) s(y,v)) := by
  obtain ⟨z,b,_,_,hαz,hxz,hyz,_,hzv,hz⟩ := inactive_left h M.single M.xu M.xv A
  have hαx := (M.xu.single.rev.adj h.feasible).ne
  have hαy := (M.yu.single.rev.adj h.feasible).ne
  have hαv := M.xv.red.rev.adj.ne
  have hxy := (show G.Adj x y from h.feasible.occupied_edges
    (IsFeasible.single_sub M.single (by simp [tri] : s(x,y) ∈ _))).ne
  have hxv := (M.xv.base.adj h.feasible).ne
  have hyv := (show G.Adj y v from triangle_subset_edges G M.yv.triangle (by simp : s(y,v) ∈ _)).ne
  let bits (a : V) := if a = z then b else if a = v then true else false
  let U : Finset V := {x,y,z,v}
  have hU : α ∉ U := by simp [U,hαx,hαy,hαz,hαv]
  have hc : U.card = 4 := by
    unfold U
    rw [card_insert_of_notMem,card_insert_of_notMem,card_pair]
    all_goals simp; grind only
  have hh := all_spins α U bits hU
  rw [hc,show Credits.halfPow 4 = 1/16 by decide +kernel] at hh
  rw [←hh]
  apply mass_le
  intro c H
  simp only [U,forall_mem_insert] at H
  simp [bits,hxz,hxv,hyz,hyv,hzv.symm] at H
  obtain ⟨hx,hy,hz',hv⟩ := H
  exact ⟨hz c hx hz',(DoubleOption.active_state hx hv hx).1,(DoubleOption.active_state hy hv hy).1⟩

theorem hybrid_total (A : C.Primary s(α,x) p r) :
    72 * (𝔼 c, ((hybrid s(α,x) s(α,y) p s(x,v) s(y,v) s(α,v) c).card : ℚ)) ≤ 81/2 := by
  have hf : C.Tests s(α,x) {p,s(x,v)} := by
    intro a ha
    rw [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact A.trial
    exact Four.option_trial h.feasible M.xv
  have hh := demand_rate h.feasible (M.xu.single.rev.adj h.feasible) hf
  have hl := Credits.halfPow_anti (show ({p,s(x,v)} : Finset _).card ≤ 2 from card_le_two)
  rw [show Credits.halfPow 2 = 1/4 by decide +kernel] at hl
  have he := expect_le_expect (s := univ) fun c _ =>
    hybrid_cost s(α,x) s(α,y) p s(x,v) s(y,v) s(α,v) c
  rw [expect_add_distrib,expect_add_distrib] at he
  have hd := M.hybrid_saving h A
  have hy := Requests.activation M.yv.triangle
  unfold mass at hd hh hy
  linarith only [hd,he,hy,hh,hl]

end DuoTriple
end
end Tuza.ColorPlan
