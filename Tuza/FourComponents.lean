import Tuza.FlexBound
import Tuza.AnchorResults

/-! # Applying the deficit bound separately to triangle components

The division is in the natural numbers. Rounding each component before
addition can save a unit even when rounding the global bound cannot.
-/
namespace Tuza
open Finset Components
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {J : PageGroup (Sym2 V)}

namespace Components

def rounded170127 (J : PageGroup (Sym2 V)) : ℕ := (170127 * nu J - 56937 * deficit J) / 68600

theorem tau_le_rounded170127 (hj : J ∈ parts (triangles G)) : tau J ≤ rounded170127 J := by
  have h := bound170127_deficit (graphOf J)
  rw [coveringNumber,packingNumber,component_triangles hj] at h
  rw [rounded170127,Nat.le_div_iff_mul_le (by decide)]
  omega

omit [Fintype V] in
theorem rounded170127_small (hn : nu J ≤ 10) :
    20 * rounded170127 J ≤ 49 * nu J := by
  have h := Nat.div_mul_le_self (170127 * nu J - 56937 * deficit J) 68600
  change rounded170127 J * 68600 ≤ _ at h
  have h' : rounded170127 J * 68600 ≤ 170127 * nu J := h.trans (Nat.sub_le _ _)
  generalize rounded170127 J = t at *
  generalize nu J = n at *
  interval_cases n <;> omega

omit [Fintype V] in
theorem rounded170127_deficit (hd : 2057 * nu J ≤ 56937 * deficit J) :
    20 * rounded170127 J ≤ 49 * nu J := by
  have h := Nat.div_mul_le_self (170127 * nu J - 56937 * deficit J) 68600
  change rounded170127 J * 68600 ≤ _ at h
  omega

end Components

theorem component_bound170127 (G : SimpleGraph V) :
    coveringNumber G ≤ ∑ J ∈ parts (triangles G), rounded170127 J := by
  rw [coveringNumber,(decomposition (triangles G)).tau_sum (triangles_triple G)]
  exact sum_le_sum fun _ h => tau_le_rounded170127 h

/-- Integer rounding and the structural case can be used on different components. -/
theorem component_bound49_rounded
    (H : ∀ J ∈ parts (triangles G), (∀ f d, ¬AnchoredBook (graphOf J) f d) ∨
      20 * rounded170127 J ≤ 49 * nu J) : Bound49 G := by
  have d := decomposition (triangles G)
  rw [Bound49,coveringNumber,packingNumber,d.tau_sum (triangles_triple G),
    d.nu_sum (triangles_triple G),mul_sum,mul_sum]
  refine sum_le_sum fun J hj => ?_
  rcases H J hj with h|h
  · have ht := without_anchored_book h
    rw [coveringNumber,packingNumber,component_triangles hj] at ht
    omega
  exact (Nat.mul_le_mul_left 20 (tau_le_rounded170127 hj)).trans h

/-- No restriction on the number of components or on the global packing number. -/
theorem component_bound49
    (H : ∀ J ∈ parts (triangles G), (∀ f d, ¬AnchoredBook (graphOf J) f d) ∨
      nu J ≤ 10 ∨ 2057 * nu J ≤ 56937 * deficit J) : Bound49 G := by
  apply component_bound49_rounded
  intro J hj
  exact (H J hj).imp_right fun h => h.elim rounded170127_small rounded170127_deficit

/-- Components failing the structural condition may instead use a strict
integer saving that includes all sixteen units of the deficit correction. -/
def Strict170127 (J : PageGroup (Sym2 V)) : Prop :=
  (∀ f d, ¬AnchoredBook (graphOf J) f d) ∨
    20 * rounded170127 J + 16 * deficit J < 49 * nu J

theorem component_strict170127 (hj : J ∈ parts (triangles G)) (h : Strict170127 J) :
    20 * tau J + 16 * deficit J + 1 ≤ 49 * nu J := by
  rcases h with h|h
  · have hp : 0 < packingNumber (graphOf J) := by
      obtain ⟨t,ht⟩ := (decomposition (triangles G)).nonempty J hj
      have hpack : IsPacking J {t} := by simp [IsPacking,ht]
      rw [packingNumber,component_triangles hj]
      exact (show 1 ≤ nu J by simpa using hpack.card_le)
    simpa only [coveringNumber,packingNumber,component_triangles hj] using no_anchor_strict h hp
  have := tau_le_rounded170127 hj
  omega

theorem component_correction170127 (H : ∀ J ∈ parts (triangles G), Strict170127 J) :
    20 * coveringNumber G + 16 * deficit (triangles G) + kappa G ≤ 49 * packingNumber G := by
  obtain ⟨F,hF⟩ := exists_optimal (triangles G)
  rw [deficit_eq hF]
  exact component_saving hF (fun J hj => component_strict170127 hj (H J hj))

end
end Tuza


