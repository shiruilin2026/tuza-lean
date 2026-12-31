import Tuza.LateSmallClass
import Tuza.ScarceTail

/-! # Tail purchases for a set of incidences (§§3, 21)

A budget specifies a family of incidences, their actual purchases
when still unsecured, and their total scaled expectation. -/
namespace Tuza.ColorPlan.BlockKit
open Finset Sym2
open Credits (bit)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k r s t a b p q d l j m : Sym2 V}
    {u v w x y z α : V} (h : IsFeasible (triangles G) F) (K : C.BlockKit)


abbrev Selects (V : Type*) := Sym2 V → Sym2 V → Finset (Sym2 V) → Prop

def TailBudget (K : C.BlockKit) (S : Finset (Sym2 V)) (P : Selects V) (p : ℚ) : Prop :=
  ∃ B : C.TailRule, (∀ c σ T e k, C.Incidence S T e k → P e k T →
    ¬ K.secured false σ c T → ¬ Disjoint T (B c σ)) ∧
    44 * (𝔼 c, 𝔼 σ, ((B c σ).card : ℚ)) ≤ p

namespace TailBudget
variable {K} {P Q : Selects V} {i j : ℚ}

theorem union (H : K.TailBudget S P i) (J : K.TailBudget S Q j) :
    K.TailBudget S (fun e k T => P e k T ∨ Q e k T) (i+j) := by
  obtain ⟨A, ha, hc⟩ := H
  obtain ⟨B, hb, hd⟩ := J
  refine ⟨fun c σ => A c σ ∪ B c σ, ?_, ?_⟩
  · intro c σ T e k I hp hn hu
    obtain ⟨hl, hr⟩ := disjoint_union_right.mp hu
    exact hp.elim (fun h => ha c σ T e k I h hn hl) (fun h => hb c σ T e k I h hn hr)
  have hu : (𝔼 c, 𝔼 σ, ((A c σ ∪ B c σ).card : ℚ)) ≤
      (𝔼 c, 𝔼 σ, ((A c σ).card : ℚ)) + (𝔼 c, 𝔼 σ, ((B c σ).card : ℚ)) := by
    rw [← expect_add_distrib]
    refine expect_le_expect fun c _ => ?_
    rw [← expect_add_distrib]
    exact expect_le_expect fun σ _ => by exact_mod_cast card_union_le _ _
  linarith only [hc, hd, hu]

theorem mono (H : K.TailBudget S P i) (hq : ∀ T e k, C.Incidence S T e k → Q e k T → P e k T)
    (hc : i ≤ j) : K.TailBudget S Q j := by
  obtain ⟨A, ha, hd⟩ := H
  exact ⟨A, fun c σ T e k I h => ha c σ T e k I (hq T e k I h), hd.trans hc⟩

theorem all (H : K.TailBudget S P i) (hq : ∀ T e k, C.Incidence S T e k → P e k T)
    (hc : i ≤ j) : K.TailCost S S j := by
  obtain ⟨A, ha, hd⟩ := H
  exact ⟨A, fun c σ T e k _ I => ha c σ T e k I (hq T e k I), hd.trans hc⟩

theorem sum {J : Type*} (U : Finset J) (R : J → Selects V)
    (H : ∀ j ∈ U, K.TailBudget S (R j) i) :
    K.TailBudget S (fun e k T => ∃ j ∈ U, R j e k T) (U.card*i) := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨fun _ _ => ∅, by simp, by simp⟩
  | @insert j U hj ih =>
    have hh := (H j (mem_insert_self _ _)).union (ih (fun a ha => H a (mem_insert_of_mem ha)))
    apply hh.mono
    · rintro T e k _ ⟨a, ha, hr⟩
      rcases mem_insert.mp ha with rfl|ha
      · exact .inl hr
      exact .inr ⟨_, ha, hr⟩
    rw [card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

end TailBudget

theorem one_demand (he : e ∈ G.edgeSet) : K.TailBudget S (fun f _ _ => f = e) 22 := by
  obtain ⟨B, hb, hc⟩ := tail_crossing K S he
  exact ⟨B, fun c σ T f k I he => hb c σ T f k (mem_singleton.mpr he) I, hc⟩

include h in
theorem one_mark (I : C.Incidence S T e k) (hk : k ∈ extended G F) :
    K.TailBudget S (fun f _ U => f = e ∧ U = T) (11/2) := by
  classical
  obtain ⟨ht, _, _, _, p, hp, r, hr, htg, rfl⟩ := I
  have hm : r ∈ C.marks := hr.resolve_left fun he => (by
    rcases htg with ⟨_, rfl⟩|⟨i, hi, rfl, hb⟩
    · exact he hk
    exact he (C.block_subset_extended hi hb))
  refine ⟨fun c σ => if K.missed e {e, p, r} c σ then {e} else ∅, ?_, ?_⟩
  · rintro c σ _ _ _ I ⟨rfl, rfl⟩ hn
    have hu : K.missed _ _ c σ := ⟨(I.unpaid hn).1, hn⟩
    exact not_disjoint_iff.mpr ⟨_, I.demand_mem, by simp [hu]⟩
  have hh (c σ) :
      ((if K.missed e {e, p, r} c σ then ({e} : Finset _) else ∅).card : ℚ) =
        bit (K.missed e {e, p, r} c σ) := by
    by_cases hm : K.missed e {e, p, r} c σ <;> simp [hm]
  simp_rw [hh]
  linarith only [K.marked_cost h hp ht hm]

include h in
theorem small_class (hk : k ∈ extended G F) (hc : (C.colorLoad S k).card ≤ 2) :
    K.TailBudget S (fun _ a _ => a = k) 11 := by
  have hh := TailBudget.sum (K := K) (S := S) (i := 11/2) (C.colorLoad S k)
    (fun p e _ T => e = p.1 ∧ T = p.2) (by
      rintro ⟨p, T⟩ hp
      exact one_mark h K (mem_colorLoad.mp hp) hk)
  refine hh.mono ?_ ?_
  · rintro T e _ I rfl
    exact ⟨(e, T), mem_colorLoad.mpr I, rfl, rfl⟩
  have hh : ((C.colorLoad S k).card : ℚ) ≤ 2 := by exact_mod_cast hc
  linarith only [hh]

end
end Tuza.ColorPlan.BlockKit
