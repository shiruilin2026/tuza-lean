import Tuza.ThirdPermission
import Tuza.ShortLedger
import Tuza.IndividualOrder

/-! # Paid protection at the exceptional shared-red contact of §17 -/
namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

namespace ThirdGrowth
variable (A : C.ThirdGrowth S f g m r) (H : C.SideBase S f m a d r)
    (J : C.SideBase S f g b l t) (W : C.CommonContact S T f n t)
    (ht : t ∉ extended G F) (X : C.RegularIndex) (P : X.Plans) (K : C.BlockKit)

def spokeCase (C : ColorPlan G F) (g r : Sym2 V) :=
  ∃ p, {g,p,r} ∈ triangles G ∧ C.OrdinarySpoke p

def cap (C : ColorPlan G F) (g r : Sym2 V) : ℝ :=
  if spokeCase C g r then 0 else 5

theorem cap_bound : cap C g r ≤ 5 := by unfold cap; split <;> norm_num

include h hi A H J W ht

theorem free_spoke (hs : spokeCase C g r) : ¬ C.NeedsPaid T n f t := by
  obtain ⟨p,hp,hs⟩ := hs
  exact (A.permissions h hi H J W ht).2 p hp hs

theorem regular_order (z : X.sites) (hz : X.single z = T) :
    ∃ Q : X.Orders, X.totalOrders P Q ≤ cap C g r ∧
      ∀ w, f ∈ (Q w z n).active true := by
  subst T
  refine ⟨X.oneOrder h.feasible z S f false,?_,fun w => X.one_active h.feasible W.swap false w (.inr rfl)⟩
  rw [X.one_total h hi P W.swap]
  have hp := (P.p_bounds z).2
  simp only [cap,Bool.false_eq_true,↓reduceIte]
  split
  · rename_i hs
    have hn := A.free_spoke h hi H J W ht hs
    have he : ∀ x : X.rows, z ≠ X.owner x := by
      intro x hx
      subst z
      exact hn (.inl ⟨_,_,X.regular x,X.survives x⟩)
    have h0 : P.p z = 0 := by
      simp [Credits.RegularPlan.p,Credits.mass,he]
    simp [h0]
  linarith only [hp]

theorem short_order (D : C.KMember T n e k p q j) :
    ∃ (Y : PageDraw V → C.MarkBuy) (Q : PageDraw V → X.Orders),
      (𝔼 π, ((markBill (C := C) (Y π) : ℝ) + X.totalOrders P (Q π))) ≤
        86 + cap C g r ∧
      ∀ π σ c k', C.Incidence T {f,n,t} n k' → ¬K.secured true σ c {f,n,t} →
        ¬ Disjoint {f,n,t} (Y π true σ c) := by
  let pre := ¬ C.Obligation n q {f,n,t}
  obtain ⟨Y,Q,hp,hcov⟩ := D.individual_payment h hi K X P pre
  refine ⟨Y,Q,hp.trans (add_le_add le_rfl ?_),?_⟩
  · unfold cap
    by_cases hs : spokeCase C g r
    · have hn : ¬pre := fun hh => A.free_spoke h hi H J W ht hs
        (.inr ⟨_,_,_,_,D.toShortSpoke,hh⟩)
      simp [hn,hs]
    rw [ite_eq_right hs]
    unfold priceK
    split_ifs <;> norm_num
  intro π σ c k' I hn hd
  obtain ⟨_,_,hx,_,hy,_⟩ := hcov π true σ c _ _ k' I hn hd
  exact hx (fun ho => hy (mem_union_left _ (mem_obligations.mpr ho)))

end ThirdGrowth
end
end Tuza.ColorPlan
