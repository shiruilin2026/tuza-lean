import Tuza.TicketTotals

/-! # Combining prescriptions for the exceptional ticket events -/
namespace Tuza.Tickets.Tests
open Finset
open Tuza.Credits (halfPow)
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] (D : Tests V)
    {A W : Finset V}

def prescribed (A : Finset V) (u : V → Bool) (c : V → Bool) :=
  D.cross c ∧ ∀ a ∈ A, spin D.b a (u a) c

theorem prescribed_mass (u : V → Bool) (hl : D.b ∉ A) (hr : D.x ∉ A) :
    mass (D.prescribed A u) = halfPow (A.card + 1) := by
  have hf (a) (ha : a ∈ A) : Fixed a D.cross :=
    spin_fixed (ne_of_mem_of_not_mem ha hl) (ne_of_mem_of_not_mem ha hr)
  unfold prescribed
  rw [spins D.b A u hl hf,D.crossing_mass,Credits.halfPow_succ]
  ring

theorem combine (u v : V → Bool) (hl : D.b ∉ A) (hr : D.x ∉ A)
    (hl' : D.b ∉ W) (hr' : D.x ∉ W) (hd : Disjoint A W) :
    mass (fun c => D.prescribed A u c ∧ ∀ a ∈ W, spin D.b a (v a) c) =
      halfPow (A.card + W.card + 1) := by
  let t := fun a => if a ∈ W then v a else u a
  have he : (fun c => D.prescribed A u c ∧ ∀ a ∈ W, spin D.b a (v a) c) =
      D.prescribed (A ∪ W) t := by
    ext c
    constructor
    · rintro ⟨⟨hc,ha⟩,hw⟩
      refine ⟨hc,fun a h => ?_⟩
      rcases mem_union.mp h with h|h
      · simpa [t,disjoint_left.mp hd h] using ha a h
      simpa [t,h] using hw a h
    rintro ⟨hc,ht⟩
    exact ⟨⟨hc,fun a ha => by simpa [t,disjoint_left.mp hd ha] using ht a (mem_union_left _ ha)⟩,
      fun a ha => by simpa [t,ha] using ht a (mem_union_right _ ha)⟩
  rw [he,D.prescribed_mass t (by simp [hl,hl']) (by simp [hr,hr']),card_union_of_disjoint hd]

/-- A simultaneous activation, with at most one extra test. -/
def bonus (A W : Finset V) (v : V → Bool) (c : V → Bool) :=
  D.prescribed A D.side c ∧ ∀ a ∈ W, spin D.b a (v a) c

theorem bonus_mass (v : V → Bool) (hl : D.b ∉ A) (hr : D.x ∉ A)
    (hl' : D.b ∉ W) (hr' : D.x ∉ W) (hd : Disjoint A W)
    (ha : A.card ≤ 3) (hw : W.card ≤ 1) :
    halfPow 5 ≤ mass (D.bonus A W v) := by
  unfold bonus
  rw [D.combine D.side v hl hr hl' hr' hd]
  exact Credits.halfPow_anti (by omega)

end
end Tuza.Tickets.Tests
