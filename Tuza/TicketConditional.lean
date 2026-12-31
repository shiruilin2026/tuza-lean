import Tuza.TicketBits

/-! # Tests at shared and reciprocal ticket tips

After fixing the bit at b, the base crosses exactly when the relative
bit at x is false. A conditional use needs payment when its own
activation and the named extra condition both hold. Equal extra
vertices test in a consistent direction.
-/
namespace Tuza.Tickets
open Finset
open scoped Classical
noncomputable section

structure Tests (V : Type*) where
  b : V
  x : V
  diff : x ≠ b
  side : V → Bool
  tip : V → V
  want : V → Bool

namespace Tests
variable {V : Type*} (D : Tests V) {S T : Finset V} {a y : V}

def cross (c : V → Bool) := spin D.b D.x false c
def active (a : V) (c : V → Bool) := spin D.b a (D.side a) c
def extra (a : V) (c : V → Bool) := spin D.b (D.tip a) (D.want a) c
def need (a : V) (c : V → Bool) := D.active a c ∧ D.extra a c
def quiet (S : Finset V) (c : V → Bool) := D.cross c ∧ ∀ a ∈ S, ¬D.need a c

structure Valid (S : Finset V) : Prop where
  left : ∀ a ∈ S, a ≠ D.b
  right : ∀ a ∈ S, a ≠ D.x
  fresh : ∀ a ∈ S, D.tip a ≠ a
  offLeft : ∀ a ∈ S, D.tip a ≠ D.b
  offRight : ∀ a ∈ S, D.tip a ≠ D.x
  same : ∀ a ∈ S, ∀ y ∈ S, D.tip a = D.tip y → D.want a = D.want y
  pair : ∀ a ∈ S, D.tip a ∈ S → D.tip (D.tip a) = a ∧ D.want a = !D.side (D.tip a)

variable {D}
theorem Valid.mono (H : D.Valid S) (hs : T ⊆ S) : D.Valid T :=
  ⟨fun _ h => H.left _ (hs h),fun _ h => H.right _ (hs h),fun _ h => H.fresh _ (hs h),
    fun _ h => H.offLeft _ (hs h),fun _ h => H.offRight _ (hs h),
    fun _ h _ k => H.same _ (hs h) _ (hs k),fun _ h k => H.pair _ (hs h) (hs k)⟩

variable [DecidableEq V] (D)
theorem quiet_fixed (hb : a ≠ D.b) (hx : a ≠ D.x) (ha : a ∉ S)
    (ht : ∀ y ∈ S, D.tip y ≠ a) : Fixed a (D.quiet S) := by
  intro c
  refine and_congr (spin_fixed hb hx c) (forall_congr' fun y => forall_congr' fun hy => ?_)
  exact not_congr (and_congr (spin_fixed hb (ne_of_mem_of_not_mem hy ha).symm c)
    (spin_fixed hb (ht y hy).symm c))

theorem shared (H : D.Valid (insert a S)) (hy : D.tip a ∉ S) :
    Favored (D.quiet S) (fun c => ¬D.extra a c) (D.tip a) := by
  intro c hc he
  have hi : a ∈ insert a S := mem_insert_self _ _
  have hl := H.offLeft a hi
  refine ⟨(spin_fixed hl (H.offRight a hi) c).mpr hc.1,?_⟩
  rintro y h ⟨ha',hq⟩
  have hn := (spin_fixed hl (ne_of_mem_of_not_mem h hy).symm c).mp ha'
  by_cases heq : D.tip a = D.tip y
  · have hw := H.same a hi y (mem_insert_of_mem h) heq
    unfold extra at hq
    rw [← heq,← hw] at hq
    exact he ((spin_flip hl c).mp hq)
  exact hc.2 y h ⟨hn,(spin_fixed hl heq c).mp hq⟩

variable [Fintype V]

theorem crossing_mass : mass D.cross = 1/2 := by
  have hh := spin_half (P := fun _ => True) (fun _ => Iff.rfl) D.diff false
  simpa [cross,mass] using hh

theorem single (H : D.Valid (insert a S)) (ha : a ∉ S) (hy : D.tip a ∉ S) :
    3/4 * mass (D.quiet S) ≤ mass (D.quiet (insert a S)) := by
  have hi : a ∈ insert a S := mem_insert_self _ _
  have hf : Fixed a (D.quiet S) := by
    apply D.quiet_fixed (H.left a hi) (H.right a hi) ha
    intro y h he
    have hp := (H.pair y (mem_insert_of_mem h) (he.symm ▸ hi)).1
    rw [he] at hp
    exact hy (hp.symm ▸ h)
  have hg : Fixed a (D.extra a) := spin_fixed (H.left a hi) (H.fresh a hi).symm
  have hl := favored_half (D.shared H hy) (fun c => not_congr (spin_flip (H.offLeft a hi) c))
  have hu := partition (D.quiet S) (D.extra a)
  have hm := spin_half (hf.and hg) (H.left a hi) (D.side a)
  have hp := partition (D.quiet S) (D.need a)
  have he : (fun c => D.quiet S c ∧ D.need a c) =
      (fun c => (D.quiet S c ∧ D.extra a c) ∧ spin D.b a (D.side a) c) := by
    ext c
    unfold need active
    tauto
  have hq : D.quiet (insert a S) = (fun c => D.quiet S c ∧ ¬D.need a c) := by
    ext c
    simp only [quiet,forall_mem_insert]
    tauto
  rw [he] at hp
  rw [hq]
  linarith only [hl,hu,hm,hp]

theorem reciprocal (H : D.Valid (insert a (insert y S))) (ha : a ∉ S) (hy : y ∉ S)
    (ht : D.tip a = y) :
    mass (D.quiet (insert a (insert y S))) = mass (D.quiet S) / 2 := by
  have hi : a ∈ insert a (insert y S) := mem_insert_self _ _
  have hj : y ∈ insert a (insert y S) := by simp
  obtain ⟨he,hw⟩ := H.pair a hi (ht.symm ▸ hj)
  rw [ht] at he hw
  have hw' := (H.pair y hj (he.symm ▸ hi)).2
  rw [he] at hw'
  have hn : a ≠ y := (ht ▸ H.fresh a hi : y ≠ a).symm
  have hf : Fixed a (D.quiet S) := by
    apply D.quiet_fixed (H.left a hi) (H.right a hi) ha
    intro v hv hq
    have hp := (H.pair v (by simp [hv]) (hq.symm ▸ hi)).1
    rw [hq,ht] at hp
    exact hy (hp.symm ▸ hv)
  have hq : D.quiet (insert a (insert y S)) =
      fun c => D.quiet S c ∧ (D.active a c ↔ D.active y c) := by
    ext c
    simp only [quiet,forall_mem_insert,need,active,extra,ht,he,hw,hw',neg_spin]
    tauto
  rw [hq]
  refine exact_half hf ?_
  intro c
  unfold active
  rw [spin_flip (H.left a hi),spin_fixed (H.left a hi) hn]
  tauto

end Tests
end
end Tuza.Tickets
