import Tuza.ScarceTail
import Tuza.ReserveSaving
import Tuza.PlainCorrection

/-! # Actual payments for a marked class in the two-vertex cover

Only crossing demands whose common endpoint lies in a strict majority
of its block require a payment. Switching the other three block bits
simultaneously bounds the cost per demand by a quarter.
-/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t u v : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

open Credits (bit)
open Tickets (mass)
namespace BlockKit
variable (K : C.BlockKit) (hv : IsFeasible (triangles G) F) {z : C.B}

def warn (K : C.BlockKit) (z : C.B) (e : Sym2 V) (c : V → Bool) :=
  Cut.same c e = false ∧ ∃ y ∈ e, y ∈ (K.block z).points ∧
    ¬ Cut.few ((K.block z).points.erase y) y c

include hv

theorem warn_chance (z : C.B) (he : e ∈ G.edgeSet) (hb : e ∈ C.blue) :
    mass (K.warn z e) ≤ 1/4 := by
  induction e using Sym2.ind with | h a b =>
  by_cases hy : ∃ y ∈ s(a,b), y ∈ (K.block z).points
  case neg =>
    have hn (c) : ¬ K.warn z s(a,b) c := fun h => hy (by obtain ⟨_,y,h₁,h₂,_⟩ := h; exact ⟨y,h₁,h₂⟩)
    norm_num [mass,hn]
  obtain ⟨y,hy,hp⟩ := hy
  have hu {x} (hx : x ∈ s(a,b)) (hx' : x ∈ (K.block z).points) : x = y := by
    have H := blue_out hv z hb
    rw [K.on_block hv z] at H
    have hn : a ≠ b := (show G.Adj a b from he).ne
    rw [Sym2.mem_iff] at hx hy
    grind only
  let A := (K.block z).points.erase y
  have ha : a ∉ A := fun h => (mem_erase.mp h).1 (hu (by simp) (mem_erase.mp h).2)
  have hb : b ∉ A := fun h => (mem_erase.mp h).1 (hu (by simp) (mem_erase.mp h).2)
  have hc : A.card ≤ 3 := by rw [show A = _ from rfl,card_erase_of_mem hp,(K.complete hv z).four]
  have hm : mass (fun c => K.warn z s(a,b) (Cut.switchOn A c)) = mass (K.warn z s(a,b)) :=
    Fintype.expect_bijective _ (Cut.switch_invol A).bijective _ _ fun _ => rfl
  have hn (c) (w : K.warn z s(a,b) c) : ¬Cut.few A y c := by
    obtain ⟨_,x,hx,hx',hh⟩ := w
    obtain rfl := hu hx hx'
    exact hh
  have H : mass (K.warn z s(a,b)) + mass (fun c => K.warn z s(a,b) (Cut.switchOn A c)) ≤ 1/2 := by
    rw [mass,mass,← expect_add_distrib,← Cut.edge_half he false]
    refine expect_le_expect fun c _ => ?_
    have hh : Cut.same (Cut.switchOn A c) s(a,b) = Cut.same c s(a,b) := by
      simp [Cut.switchOn,ha,hb]
    rcases Cut.few_or_switch (notMem_erase _ _) hc c with h|h
    · have H : ¬ K.warn z s(a,b) c := fun w => hn c w h
      rw [Credits.bit_no H,zero_add]
      by_cases hw : K.warn z s(a,b) (Cut.switchOn A c)
      · simp [hw,← hh,hw.1]
      simp [hw]
      split <;> norm_num
    have H : ¬ K.warn z s(a,b) (Cut.switchOn A c) := fun w => hn _ w h
    rw [Credits.bit_no H,add_zero]
    by_cases hw : K.warn z s(a,b) c
    · simp [hw,hw.1]
    simp [hw]
    split <;> norm_num
  linarith only [hm,H]

theorem warn_hit {σ : C.B → Fin 3} {c : V → Bool}
    (ht : {e,f,r} ∈ triangles G) (hf : f ∈ C.blue)
    (hr : r ∈ C.zone z.val) (he : Cut.same c e = false)
    (hn : ¬ K.secured false σ c {e,f,r}) : K.warn z e c := by
  obtain ⟨x,y,t,rfl,rfl,rfl,_⟩ := named_contact ht rfl
  have hs := Trial.red_same ht he
    (Bool.eq_false_iff.mpr (fun hx => hn ⟨_,by simp,.inl ⟨hf,hx⟩⟩))
  refine ⟨he,y,by simp,((K.on_block hv z).mp hr).1,?_⟩
  intro hh
  apply hn
  refine ⟨s(y,t),by simp,.inr (mem_biUnion.mpr ⟨z,mem_univ _,(K.complete hv z).few_paid hh ?_ ?_ _⟩)⟩
  · rwa [K.edges]
  exact (show c y = c t by simpa using hs).symm

end BlockKit

end
end Tuza.ColorPlan

