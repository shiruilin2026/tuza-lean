import Tuza.RequestDraw
import Tuza.TicketActivation

/-! # Vertex-bit prices for short requests (§19)

Condition on the colors at the ends of a common exterior red. The two
other vertices are different, so the union and both sole-activation
prices follow without a graph independence assumption. -/
namespace Tuza.Requests
open Finset Sym2 Tickets ColorPlan
open Credits (bit)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {a b x y : V} {e f g l r : Sym2 V}

def crossing (e : Sym2 V) : Event V := fun c => Cut.same c e = false

def act (e f : Sym2 V) : Event V := fun c => Simultaneous c e f

/-- The first two vertices are ends of the red edge. -/
def onRed (a x b : V) : Event V := fun c => spin a x true c ∧ spin a b false c

omit [DecidableEq V] [Fintype V] in
theorem act_label (a x b : V) : act s(b,a) s(b,x) = onRed a x b := by
  ext c
  simp only [act, Simultaneous, Cut.same_mk, onRed, spin]
  cases c b <;> cases c a <;> cases c x <;> decide

omit [DecidableEq V] [Fintype V] in
theorem onRed_comm (a x b : V) : onRed a x b = onRed x a b := by
  ext c
  simp only [onRed, spin]
  cases c b <;> cases c a <;> cases c x <;> decide

omit [DecidableEq V] [Fintype V] in
theorem onRed_same (c : V → Bool) : onRed a x b c → Cut.same c s(a,x) = true := by
  simp only [onRed, spin, Cut.same_mk]
  cases c b <;> cases c a <;> cases c x <;> decide

theorem red_same (ht : {e, f, r} ∈ triangles G) (c : V → Bool) (ha : act e f c) :
    Cut.same c r = true := by
  obtain ⟨b, a, x, rfl, rfl, rfl, _⟩ := named_contact ht rfl
  exact onRed_same c (b := b) (act_label a x b ▸ ha)

theorem spin_mean (hx : x ≠ a) (t : Bool) : mass (spin a x t) = 1 / 2 := by
  have h := spin_half (P := fun (_ : V → Bool) => True) (fun _ => Iff.rfl) hx t
  simpa [mass] using h

theorem cross_mean (hx : x ≠ a) : mass (crossing s(a,x)) = 1 / 2 := by
  rw [show crossing s(a,x) = spin a x false by
    ext c
    simp [crossing, spin, ne_comm]]
  exact spin_mean hx _

theorem onRed_mean (hx : x ≠ a) (hb : b ≠ a) (hb' : b ≠ x) :
    mass (onRed a x b) = 1 / 4 := by
  unfold onRed
  rw [spin_half (fun c => spin_fixed hb hb' c) hb, spin_mean hx]
  norm_num

theorem activation (ht : {e, f, r} ∈ triangles G) : mass (act e f) = 1 / 4 := by
  obtain ⟨b, a, x, rfl, rfl, rfl, hh⟩ := named_contact ht rfl
  rw [hh] at ht
  obtain ⟨hba, hax, hxb⟩ := tri_distinct ht
  rw [act_label]
  exact onRed_mean hax.symm hba hxb.symm

/-- Align any contact relative to a prelabelled red edge. -/
theorem align_red (ht : {g, l, s(a,x)} ∈ triangles G) :
    ∃ y, y ≠ a ∧ y ≠ x ∧ {g, l, s(a,x)} = tri y a x ∧ act g l = onRed a x y := by
  obtain ⟨y, u, v, rfl, rfl, hu, ht'⟩ := named_contact ht rfl
  rw [ht'] at ht
  obtain ⟨hyu, _, hvy⟩ := tri_distinct ht
  rw [Sym2.eq_iff] at hu
  rcases hu with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact ⟨y, hyu, hvy.symm, ht', act_label _ _ _⟩
  exact ⟨y, hvy.symm, hyu, ht'.trans (by
    rw [book_sides, book_sides, eq_swap (a := x) (b := a), insert_comm]),
    (act_label _ _ _).trans (onRed_comm _ _ _)⟩

theorem together (ht : {e, f, r} ∈ triangles G) (hu : {g, l, r} ∈ triangles G)
    (hn : ({e, f, r} : Finset _) ≠ {g, l, r}) :
    mass (fun c => act e f c ∧ act g l c) = 1 / 8 := by
  obtain ⟨b, a, x, rfl, rfl, rfl, hh⟩ := named_contact ht rfl
  obtain ⟨y, hya, hyx, hu', hE⟩ := align_red hu
  have hyb : y ≠ b := fun hy => hn (by rw [hu', hy, hh])
  rw [hh] at ht
  obtain ⟨hba, hax, hxb⟩ := tri_distinct ht
  have fixed : Fixed y (onRed a x b) := fun c =>
    and_congr (spin_fixed hya hyx c) (spin_fixed hya hyb c)
  rw [act_label, hE, show (fun c => onRed a x b c ∧ onRed a x y c) =
    fun c => onRed a x b c ∧ spin a y false c by ext c; unfold onRed; tauto,
    spin_half fixed hya, onRed_mean hax.symm hba hxb.symm]
  norm_num

theorem sole (ht : {e, f, r} ∈ triangles G) (hu : {g, l, r} ∈ triangles G)
    (hn : ({e, f, r} : Finset _) ≠ {g, l, r}) :
    mass (fun c => act e f c ∧ ¬ act g l c) = 1 / 8 := by
  linarith only [partition (act e f) (act g l), together ht hu hn, activation ht]

theorem either (ht : {e, f, r} ∈ triangles G) (hu : {g, l, r} ∈ triangles G)
    (hn : ({e, f, r} : Finset _) ≠ {g, l, r}) :
    mass (fun c => act e f c ∨ act g l c) = 3 / 8 := by
  have h := partition (fun c => act e f c ∨ act g l c) (act e f)
  rw [show (fun c => (act e f c ∨ act g l c) ∧ act e f c) = act e f by ext c; tauto,
      show (fun c => (act e f c ∨ act g l c) ∧ ¬ act e f c) =
        fun c => act g l c ∧ ¬ act e f c by ext c; tauto, activation ht, sole hu ht hn.symm] at h
  linarith only [h]

end
end Tuza.Requests
