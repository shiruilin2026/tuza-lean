import Tuza.SharedTicketsSwitch
import Tuza.ShortBundle

/-! # Joint execution on the two branches, before D′ request purchases

All heads substitutions are simultaneous. The local certificate is
required only for purchases used as witnesses of old obligations.
The prior tails account is unaffected. -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J] {S T : Finset (Sym2 V)}
    {a b x y z w : V} {t : Bool} {c : V → Bool}
    (h : IsOptimal (triangles G) F)

namespace TicketSheet
variable (A : C.TicketSheet J) (j : J) (i : C.release) (hv : IsFeasible (triangles G) F)

variable (U : A.Reserve) (X : C.MarkBuy)

def finish (h : IsOptimal (triangles G) F) (U : A.Reserve) (X : C.MarkBuy) : C.MarkBuy :=
  fun coin σ c => if coin then (A.register h.feasible U).substitute (X true σ c) c
    else X false σ c ∪ (A.register h.feasible U).edges false c

def ready (U : A.Reserve) (X : C.MarkBuy) : Prop :=
  ∀ σ c, A.cleared U (X true σ c) c

def safe (U : A.Reserve) (X : C.MarkBuy) (coin : Bool) (σ : C.B → Fin 3)
    (c : V → Bool) (T : Finset (Sym2 V)) :=
  if coin then A.stable U (X true σ c) c T else ¬Disjoint T (X false σ c)

include h

theorem keeps (coin : Bool) (σ : C.B → Fin 3) (c : V → Bool) :
    (A.register h.feasible U).edges coin c ⊆ A.finish h U X coin σ c := by
  cases coin <;> exact subset_union_right

theorem retained {coin : Bool} {σ : C.B → Fin 3} (hs : A.safe U X coin σ c T) :
    ¬Disjoint T (A.finish h U X coin σ c) := by
  cases coin
  · exact fun hd => hs (hd.mono_right subset_union_left)
  exact A.preserve h U hs

theorem requested {coin : Bool} (σ : C.B → Fin 3)
    (hr : (A.row j).required coin c) (hn : ¬A.alone h.feasible U j) :
    ¬Disjoint (A.row j).contact (A.finish h U X coin σ c) :=
  fun hd => A.hits j h.feasible U hr hn (hd.mono_right (A.keeps h U X coin σ c))

theorem protects {K : C.BlockKit} {coin : Bool} {σ : C.B → Fin 3}
    (hn : ¬K.secured coin σ c (A.row j).contact)
    (ha : ¬A.alone h.feasible U j)
    (onHead : (A.row j).role = .heads ∨ (A.row j).role = .light → coin = true)
    (probe : (A.row j).role.conditional → ¬ spin (A.row j).b (A.row j).y (A.row j).flag c →
      A.safe U X coin σ c (A.row j).contact)
    (late : (A.row j).role = .late → (A.row j).lateException c →
      A.safe U X coin σ c (A.row j).contact) :
    ¬Disjoint (A.row j).contact (A.finish h U X coin σ c) := by
  by_cases hs : A.safe U X coin σ c (A.row j).contact
  · exact A.retained h U X hs
  refine A.requested h j U X σ ⟨(A.row j).activated h.feasible hn,?_⟩ ha
  cases hr : (A.row j).role
  · exact by_contra fun hh => hs (probe (.inl hr) hh)
  · exact ⟨onHead (.inl hr),by_contra fun hh => hs (probe (.inr hr) hh)⟩
  · exact onHead (.inr hr)
  · trivial
  exact fun he => hs (late hr he)

variable (hd : A.Separate) (hx : A.ready U X)
include hd hx

theorem local_count {σ : C.B → Fin 3} {B : ℝ} {d : ℕ} {u : (V → Bool) → ℝ}
    (hc : Cut.Counts d B (X true σ) u) :
    Cut.Counts (max d 19) (B + C.release.card) (A.finish h U X true σ)
      (fun c => u c + ((A.register h.feasible U).increase c : ℝ)) :=
  (A.register h.feasible U).substitute_counts h (A.unique h.feasible U hd)
    hc (fun _ => A.removable h U (hx σ _))

theorem net_bound :
    markBill (C := C) (A.finish h U X) ≤
      markBill (C := C) X + (A.register h.feasible U).netCost := by
  let R := A.register h.feasible U
  have hh : (𝔼 c, 𝔼 σ, ((A.finish h U X true σ c).card : ℚ)) ≤
      (𝔼 c, 𝔼 σ, ((X true σ c).card : ℚ)) + 𝔼 c, R.increase c := by
    rw [← expect_add_distrib]
    refine expect_le_expect fun c _ => ?_
    rw [← Fintype.expect_const (ι := C.B → Fin 3) (R.increase c),← expect_add_distrib]
    exact expect_le_expect fun σ _ => R.substitute_le h (A.unique h.feasible U hd)
      (A.removable h U (hx σ c))
  have ht : (𝔼 c, 𝔼 σ, ((A.finish h U X false σ c).card : ℚ)) ≤
      (𝔼 c, 𝔼 σ, ((X false σ c).card : ℚ)) + 𝔼 c, ((R.edges false c).card : ℚ) := by
    rw [← expect_add_distrib]
    refine expect_le_expect fun c _ => ?_
    rw [← Fintype.expect_const (ι := C.B → Fin 3) ((R.edges false c).card : ℚ),
      ← expect_add_distrib]
    refine expect_le_expect fun σ _ => ?_
    simp only [finish,Bool.false_eq_true,↓reduceIte,R]
    exact_mod_cast card_union_le _ _
  unfold markBill Register.netCost
  unfold R at hh ht
  linarith only [hh,ht]

theorem cost :
    markBill (C := C) (A.finish h U X) + (A.register h.feasible U).individuals +
      (A.register h.feasible U).allowance ≤
      markBill (C := C) X + 14 * C.release.card + ∑ j, (A.row j).role.rate := by
  have hh := (A.register h.feasible U).net_budget h
  rw [A.rate_sum h.feasible U] at hh
  linarith only [hh,A.net_bound h U X hd hx]

theorem settle (Y : C.MarkBuy) (hy : markBill (C := C) Y ≤
    (A.register h.feasible U).individuals + (A.register h.feasible U).allowance) :
    markBill (C := C) (fun b σ c => A.finish h U X b σ c ∪ Y b σ c) ≤
      markBill (C := C) X + 14 * C.release.card + ∑ j, (A.row j).role.rate := by
  exact (MarkBuy.union_bound _ _).trans (by linarith only [A.cost h U X hd hx,hy])

end TicketSheet


end
end Tuza.ColorPlan

