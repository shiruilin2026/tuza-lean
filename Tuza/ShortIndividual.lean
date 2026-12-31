import Tuza.ShortBundle

/-! # Jointly paying the short mark, long duty and regular orders at K (§15) -/

namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

abbrev PageDraw (V : Type*) := PageGroup (Sym2 V) → Bool

namespace KMember
variable (A : C.KMember S f e m a r i) (K : C.BlockKit)
    (X : C.RegularIndex) (P : X.Plans)
include A h hinj

theorem base_bill (pre : Prop) :
    (𝔼 π : PageDraw V, C.shortBill X P S f e a r h.feasible (¬pre ∧ shortPage i a π)) +
      ((if C.OriginalShort S f e then 0 else 11/3 : ℚ) : ℝ) ≤
      86 + (if pre then (C.priceK S f e : ℝ) else 0) := by
  by_cases hp : pre
  · simp only [hp,not_true_eq_false,false_and,Fintype.expect_const,↓reduceIte,priceK]
    have hh := A.toShortSpoke.prepaid h hinj X P
    split <;> norm_num <;> linarith only [hh]
  simp only [hp,not_false_eq_true,true_and,↓reduceIte,add_zero]
  by_cases ho : C.OriginalShort S f e
  · simpa [ho] using A.toShortSpoke.bill h hinj X P false (by simp)
  have hg : ∃ m, C.Giant S f e m a r i := by
    obtain ⟨b,d,s,J,_⟩ := A.extra.resolve_left fun hh => ho hh.1
    exact ⟨_,A.toShortSpoke.added_giant h A.face A.gap A.second A.diff.symm ⟨_,J.member⟩⟩
  simpa [ho] using A.toShortSpoke.bill h hinj X P true (fun _ => hg)

theorem individual_payment (pre : Prop) :
    ∃ (Y : PageDraw V → C.MarkBuy) (Q : PageDraw V → X.Orders),
      (𝔼 π, ((markBill (C := C) (Y π) : ℝ) + X.totalOrders P (Q π))) ≤
        86 + (if pre then (C.priceK S f e : ℝ) else 0) ∧
      ∀ π coin σ c T g k, C.Incidence S T g k → ¬K.secured coin σ c T →
        Disjoint T (Y π coin σ c) →
        g = f ∧ coin = true ∧ ¬pre ∧ shortPage i a π ∧ T ∉ C.longObligations f r ∧
        (∃ U b t, C.PriorityJoin S U f b t ∧ T = {f,b,t}) ∧
        ∀ z b t, C.PriorityJoin S (X.single z) f b t → T = {f,b,t} →
          ∀ w, f ∈ (Q π w z b).heads := by
  obtain ⟨B,hb,hcov⟩ := A.mark_payment h K false
  let sel := fun π : PageDraw V => ¬pre ∧ shortPage i a π
  let H : PageDraw V → C.MarkBuy := fun π coin _ => C.shortLong f e a r coin (sel π)
  let Y : PageDraw V → C.MarkBuy := fun π coin σ c => H π coin σ c ∪ B coin σ c
  let Q := fun π => X.shortOrders S f r h.feasible (sel π)
  refine ⟨Y,Q,?_,?_⟩
  · have hh (π) : (markBill (C := C) (Y π) : ℝ) + X.totalOrders P (Q π) ≤
        C.shortBill X P S f e a r h.feasible (sel π) +
        ((if C.OriginalShort S f e then 0 else 11/3 : ℚ) : ℝ) := by
      have hc := (Rat.cast_le (K := ℝ)).mpr
        ((MarkBuy.union_bound (H π) B).trans (add_le_add le_rfl hb))
      simp only [markBill,H,Fintype.expect_const,Bool.false_eq_true,↓reduceIte,Rat.cast_add] at hc
      unfold Y H Q shortBill markBill
      simp only [Fintype.expect_const,Rat.cast_add]
      linarith only [hc]
    refine (expect_le_expect (fun π _ => hh π)).trans ?_
    rw [expect_add_distrib,Fintype.expect_const]
    exact A.base_bill h hinj X P pre
  intro π coin σ c T g k Ht hu hd
  have hg := Ht.2.2.1
  obtain ⟨ht,_,_,_,b,hblue,t,hr,_,he⟩ := Ht
  have hT := C.mem_fullTriangles.mpr ⟨ht,b,hblue,t,hr,he⟩
  rw [A.face,mem_insert,mem_insert,mem_singleton] at hg
  have hgf : g = f := by
    rcases hg with hgf|rfl|rfl
    · exact hgf
    · refine False.elim (hcov coin σ c T hT hu (H π coin σ c)
        (shortLong_act c (sel π) coin) ?_ hd)
      intro _ hy ha
      exact mem_union_left _ (by simp [ha,hy])
    rw [A.empty] at hT
    exact False.elim (notMem_empty _ hT)
  subst g
  obtain ⟨hb,hs,hn,hU⟩ := A.toShortSpoke.missed_long h K hT hu
    (show Disjoint T (C.shortLong f e a r coin (sel π) c) from hd.mono_right subset_union_left)
  refine ⟨rfl,hb,hs.1,hs.2,hn,hU,?_⟩
  intro z b t J he w
  have hz : z ∈ X.nonObligationNeighbors S f r :=
    mem_filter.mpr ⟨mem_univ _,b,t,J.common h.feasible,J.outer,he ▸ hn⟩
  unfold Q RegularIndex.shortOrders RegularIndex.headOrders
  rw [ite_eq_left hs,dite_eq_left ⟨hz,t,J.common h.feasible⟩]
  exact mem_singleton_self _

end KMember
end
end Tuza.ColorPlan
