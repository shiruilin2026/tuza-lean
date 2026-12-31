import Tuza.TicketIndividual

/-! # The quarter saving for each individual request

Flipping the request tip towards inactivity can only help the union
of other requirements. The activation bit itself is independent.
-/
namespace Tuza
open Finset Tickets
open Credits (PricedBase)
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {a y : V} {t : Bool} {D : Tickets.Tests V} {L M B A S I : Finset V}

namespace Tickets.Tests
variable (D)

omit [Fintype V] in
theorem pay_fixed (hl : a ≠ D.b) (hr : a ≠ D.x) (ha : a ∉ S) (hb : a ∉ A)
    (he : ∀ u ∈ S, D.tip u ≠ a) : Fixed a (D.pay S A) := by
  intro c
  refine and_congr (spin_fixed hl hr c) (or_congr ?_ ?_)
  · refine exists_congr fun u => and_congr_right fun hu => ?_
    exact and_congr (spin_fixed hl (ne_of_mem_of_not_mem hu ha).symm c)
      (spin_fixed hl (he u hu).symm c)
  exact exists_congr fun u => and_congr_right fun hu =>
    spin_fixed hl (ne_of_mem_of_not_mem hu hb).symm c

omit [Fintype V] in
theorem pay_favored (hl : y ≠ D.b) (hr : y ≠ D.x) (ha : y ∉ S) (hb : y ∉ A)
    (he : ∀ u ∈ S, D.tip u = y → D.want u = t) : Favored (D.pay S A) (spin D.b y t) y := by
  rintro c ⟨hc,hu⟩ hn
  refine ⟨(spin_fixed hl hr c).mpr hc,?_⟩
  rcases hu with ⟨u,hm,hact,hq⟩|⟨u,hm,hact⟩
  · have hne : y ≠ D.tip u := by
      intro hh
      unfold extra at hq
      rw [he u hm hh.symm,← hh] at hq
      exact hn hq
    exact .inl ⟨u,hm,(spin_fixed hl (ne_of_mem_of_not_mem hm ha).symm c).mpr hact,
      (spin_fixed hl hne c).mpr hq⟩
  exact .inr ⟨u,hm,(spin_fixed hl (ne_of_mem_of_not_mem hm hb).symm c).mpr hact⟩

def cancel (S A : Finset V) (a y : V) (t : Bool) (c : V → Bool) :=
  D.pay S A c ∧ D.active a c ∧ spin D.b y t c

theorem quarter (hp : Fixed a (D.pay S A)) (hh : Favored (D.pay S A) (spin D.b y t) y)
    (ha : a ≠ D.b) (hy : y ≠ D.b) (hne : y ≠ a) :
    mass (D.pay S A) / 4 ≤ mass (D.cancel S A a y t) := by
  have hg := favored_half hh (spin_flip hy)
  have hf := spin_half (hp.and (show Fixed a (spin D.b y t) from spin_fixed ha hne.symm))
    ha (D.side a)
  have he : D.cancel S A a y t =
      fun c => (D.pay S A c ∧ spin D.b y t c) ∧ spin D.b a (D.side a) c := by
    ext c
    unfold cancel active
    tauto
  rw [he,hf]
  linarith only [hg]

def saved (L M B : Finset V) (a y : V) (t : Bool) :=
  72 * mass (D.cancel (L ∪ M) (∅ ∪ B) a y t) + 44 * mass (D.cancel L ∅ a y t)

def individualCost (L M B I : Finset V) (Y : V → V) (T : V → Bool) : ℚ :=
  D.weight L M B ∅ + ∑ a ∈ I, (261/8 - D.saved L M B a (Y a) (T a))

end Tickets.Tests

namespace ColorPlan

theorem IndividualOn.quarter (P : C.IndividualOn D a y t) (h : IsOptimal (triangles G) F)
    (H : ∀ u ∈ S, C.ProbeOn D u) (K : ∀ u ∈ A, C.FreeUse D u)
    (ha : a ∉ S) (hb : a ∉ A) :
    mass (D.pay S A) / 4 ≤ mass (D.cancel S A a y t) := by
  obtain ⟨hl,hr⟩ := P.use.away h.feasible
  obtain ⟨hy,hy',hne⟩ := P.distinct h.feasible
  have hu : y ∉ S := fun hm => P.off_use h (H y hm).use
  have hv : y ∉ A := fun hm => P.off_use h (K y hm).use
  have ht (u) (hu : u ∈ S) : D.tip u ≠ a :=
    fun he => (H u hu).free (he.symm ▸ P.toFreeUse) h
  exact D.quarter (D.pay_fixed hl hr ha hb ht)
    (D.pay_favored hy hy' hu hv fun _ hu => P.agrees h (H _ hu)) hl hy hne

namespace TicketGroup
variable (J : C.TicketGroup D L M B) (h : IsOptimal (triangles G) F)
include J h

theorem saving (P : C.IndividualOn D a y t) (ha : a ∉ L ∪ M ∪ B) :
    D.weight L M B ∅ / 4 ≤ D.saved L M B a y t := by
  have hs : a ∉ L ∪ M := fun hh => ha (mem_union_left _ hh)
  have hb : a ∉ B := fun hh => ha (mem_union_right _ hh)
  have h₁ := P.quarter h J.probe J.light hs hb
  have h₂ := P.quarter h (S := L) (A := ∅) (fun _ hu => J.probe _ (mem_union_left _ hu))
    (by simp) (fun hh => hs (mem_union_left _ hh)) (by simp)
  unfold Tickets.Tests.weight Tickets.Tests.saved
  rw [empty_union]
  linarith only [h₁,h₂]

theorem individual_quote (Y : V → V) (T : V → Bool)
    (H : ∀ a ∈ I, C.IndividualOn D a (Y a) (T a)) (hd : Disjoint (L ∪ M ∪ B) I)
    (h₁ : 1 ≤ I.card) (h₂ : I.card ≤ 2) :
    PricedBase (D.individualCost L M B I Y T)
      ((Credits.C L.card M.card B.card + 28 * I.card : ℚ) : ℝ) := by
  refine ⟨_,_,.individual _ _ _ _ h₁ h₂,Rat.cast_le.mpr ?_,le_rfl⟩
  have hh := sum_le_sum (s := I) (fun a ha =>
    sub_le_sub_left (J.saving h (H a ha) (disjoint_right.mp hd ha)) (261/8))
  rw [sum_const,nsmul_eq_mul] at hh
  have hn : 0 ≤ 1 - (I.card : ℚ) / 4 := by
    have : (I.card : ℚ) ≤ 2 := by exact_mod_cast h₂
    linarith
  unfold Tickets.Tests.individualCost
  linarith only [hh,mul_le_mul_of_nonneg_left (J.basic h) hn]

end TicketGroup
end ColorPlan
end
end Tuza
