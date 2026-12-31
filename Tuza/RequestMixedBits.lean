import Tuza.RequestGeometry

/-! # When short and base purchases can be merged (§19) -/
namespace Tuza.Requests
open Finset Sym2 Tickets ColorPlan
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {b x a y z : V}
  {e f r : Sym2 V} {side : Bool}

/-- A light contact on bx with its orientation recorded. -/
def Light (C : ColorPlan G F) (b x z : V) (side : Bool) :=
  if side then C.TicketUse x b z else C.TicketUse b x z

def lightOn (b x z : V) (side : Bool) : Event V :=
  if side then joint x z b else joint b z x

def overlap (b x a : V) (e f : Sym2 V) : Event V :=
  fun c => joint b a x c ∧ act e f c

def quiet (b x a z : V) (e f : Sym2 V) (side : Bool) : Event V :=
  fun c => overlap b x a e f c ∧ ¬ lightOn b x z side c

theorem Light.distinct (L : Light C b x z side) (h : IsFeasible (triangles G) F) :
    z ≠ b ∧ z ≠ x := by
  unfold Light at L
  split at L
  · exact (L.distinct h).symm
  exact L.distinct h

theorem Light.mass_light (L : Light C b x z side) (h : IsFeasible (triangles G) F) :
    mass (lightOn b x z side) = 1/4 := by
  unfold Light at L
  unfold lightOn
  split_ifs at *
  · exact joint_mass (L.distinct h).1 (L.base.adj h).ne.symm (L.distinct h).2
  exact joint_mass (L.distinct h).1 (L.base.adj h).ne.symm (L.distinct h).2

omit [DecidableEq V] [Fintype V] in
theorem light_test (side : Bool) (c : V → Bool) (hc : joint b a x c) :
    lightOn b x z side c ↔ spin b z side c := by
  rw [joint_spin] at hc
  unfold spin at hc
  cases side <;> simp only [lightOn, Bool.false_eq_true, ↓reduceIte, joint_spin, spin] <;>
    cases hb : c b <;> cases hx : c x <;> cases c z <;> simp [hb, hx] at hc ⊢

variable (J : C.TicketUse b x a) (L : Light C b x z side) (h : IsFeasible (triangles G) F)
include J h

theorem base_mass : mass (joint b a x) = 1/4 :=
  joint_mass (J.distinct h).1 (J.base.adj h).ne.symm (J.distinct h).2

include L in
theorem union_mass (hz : z ≠ a) :
    mass (fun c => joint b a x c ∨ lightOn b x z side c) = 3/8 := by
  obtain ⟨hzb, hzx⟩ := L.distinct h
  have he : (fun c => (joint b a x c ∨ lightOn b x z side c) ∧ ¬ lightOn b x z side c) =
      fun c => joint b a x c ∧ spin b z (!side) c := by
    ext c
    rw [neg_spin]
    by_cases hc : joint b a x c
    · simp [hc, light_test side c hc]
    simp [hc]
  have hh := partition (fun c => joint b a x c ∨ lightOn b x z side c) (lightOn b x z side)
  rw [he, show (fun c => (joint b a x c ∨ lightOn b x z side c) ∧ lightOn b x z side c) =
      lightOn b x z side by ext c; tauto, spin_half (joint_fixed hzb hz hzx) hzb,
    L.mass_light h, base_mass J h] at hh
  linarith only [hh]

omit J h
variable (D : C.ShortMixed b x a y e f r)
include D

/-- The fourth activation test on a request sharing the demand or red. -/
theorem extra_test :
    ∃ t, overlap b x a e f = fun c => joint b a x c ∧ spin b y t c := by
  rcases D.row with ⟨rfl, rfl, _⟩|⟨rfl, rfl, _⟩|⟨rfl, rfl, _⟩
  · refine ⟨false, ?_⟩
    ext c
    simp only [overlap, act, joint, Simultaneous, Cut.same_mk, spin]
    cases c b <;> cases c a <;> cases c x <;> cases c y <;> decide
  · refine ⟨true, ?_⟩
    ext c
    simp only [overlap, act, joint, Simultaneous, Cut.same_mk, spin]
    cases c b <;> cases c a <;> cases c x <;> cases c y <;> decide
  refine ⟨true, ?_⟩
  ext c
  simp only [overlap, act, joint, Simultaneous, Cut.same_mk, spin]
  cases c b <;> cases c a <;> cases c x <;> cases c y <;> decide

include h

theorem overlap_mass : mass (overlap b x a e f) = 1/8 := by
  obtain ⟨hyb, hyx, hya⟩ := D.distinct h
  obtain ⟨t, he⟩ := extra_test D
  rw [he, spin_half (joint_fixed hyb hya hyx) hyb, base_mass D.toTicketUse h]
  norm_num

include L in
theorem quiet_mass (hz : z ≠ a) (hy : z ≠ y) :
    mass (quiet b x a z e f side) = 1/16 := by
  obtain ⟨hzb, hzx⟩ := L.distinct h
  have hf : Fixed z (overlap b x a e f) := by
    obtain ⟨_, he⟩ := extra_test D
    rw [he]
    exact (joint_fixed hzb hz hzx).and (fun c => spin_fixed hzb hy c)
  have he : quiet b x a z e f side =
      fun c => overlap b x a e f c ∧ spin b z (!side) c := by
    ext c
    rw [quiet, neg_spin]
    exact and_congr_right fun hc => not_congr (light_test side c hc.1)
  rw [he, spin_half hf hzb, overlap_mass h D]
  norm_num

end Tuza.Requests
