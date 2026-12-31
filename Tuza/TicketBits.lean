import Tuza.RegularBits
import Tuza.CreditsTickets

/-! # Finite bit estimates for a ticket (§18)

A bit is measured relative to one end of the base. In particular the
crossing test is a single independent fair relative bit. The following
involution handles repeated tests of the same bit, including cancellations.
-/
namespace Tuza.Tickets
open Finset
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] {b v y : V} {t : Bool}

abbrev Event (V : Type*) := (V → Bool) → Prop

def flip (v : V) (c : V → Bool) (x : V) := if x = v then !c x else c x

theorem involutive (v : V) : Function.Involutive (flip v) := by
  intro c
  ext x
  by_cases h : x = v <;> simp [flip,h]

def spin (b v : V) (t : Bool) (c : V → Bool) := (c v == c b) = t

omit [DecidableEq V] in
theorem neg_spin (c : V → Bool) : spin b v (!t) c ↔ ¬ spin b v t c := by
  unfold spin
  cases c v <;> cases c b <;> cases t <;> decide

theorem spin_flip (hv : v ≠ b) (c : V → Bool) : spin b v t (flip v c) ↔ ¬ spin b v t c := by
  simp only [spin,flip,↓reduceIte,ite_eq_right hv.symm]
  cases c v <;> cases c b <;> cases t <;> decide

theorem spin_fixed (hv : v ≠ b) (hy : v ≠ y) (c : V → Bool) :
    spin b y t (flip v c) ↔ spin b y t c := by simp [spin,flip,hv.symm,hy.symm]

def Fixed (v : V) (P : Event V) := ∀ c, P (flip v c) ↔ P c

def Favored (P E : Event V) (v : V) := ∀ c, P c → ¬ E c → P (flip v c)

variable {P E Q : Event V}

theorem Fixed.and (hp : Fixed v P) (hq : Fixed v Q) :
    Fixed v (fun c => P c ∧ Q c) := fun c => and_congr (hp c) (hq c)

variable [Fintype V]

def mass (P : Event V) : ℚ := 𝔼 c, bit (P c)

theorem mass_le (h : ∀ c, P c → Q c) : mass P ≤ mass Q :=
  expect_le_expect fun c _ => Credits.bit_le (h c)

theorem mass_nonneg (P : Event V) : 0 ≤ mass P :=
  expect_nonneg fun _ _ => Credits.bit_nonneg _

theorem partition (P E : Event V) :
    mass (fun c => P c ∧ E c) + mass (fun c => P c ∧ ¬ E c) = mass P := by
  unfold mass
  rw [← expect_add_distrib]
  refine expect_congr rfl fun c _ => ?_
  by_cases h : E c <;> simp [h,bit]

theorem flip_mass (v : V) (P : Event V) : mass (fun c => P (flip v c)) = mass P :=
  Fintype.expect_bijective _ (involutive v).bijective _ _ fun _ => rfl

theorem favored_half (hf : Favored P E v) (he : ∀ c, E (flip v c) ↔ ¬ E c) :
    mass P / 2 ≤ mass (fun c => P c ∧ E c) := by
  have h : mass (fun c => P c ∧ ¬ E c) ≤ mass (fun c => P c ∧ E c) := by
    rw [← flip_mass v (fun c => P c ∧ E c)]
    exact mass_le fun c hc => ⟨hf c hc.1 hc.2,(he c).mpr hc.2⟩
  linarith only [h,partition P E]

theorem exact_half (hp : Fixed v P) (he : ∀ c, E (flip v c) ↔ ¬ E c) :
    mass (fun c => P c ∧ E c) = mass P / 2 := by
  have h : mass (fun c => P c ∧ E c) = mass (fun c => P c ∧ ¬ E c) := by
    rw [← flip_mass v (fun c => P c ∧ E c)]
    simp only [hp _,he _]
  linarith only [h,partition P E]

theorem spin_half (hp : Fixed v P) (hv : v ≠ b) (t : Bool) :
    mass (fun c => P c ∧ spin b v t c) = mass P / 2 :=
  exact_half hp (spin_flip hv)

/-- Simultaneously prescribe any finite set of relative bits. -/
theorem spins (b : V) (A : Finset V) (u : V → Bool) (hb : b ∉ A)
    (hp : ∀ v ∈ A, Fixed v P) :
    mass (fun c => P c ∧ ∀ v ∈ A, spin b v (u v) c) = halfPow A.card * mass P := by
  induction A using Finset.induction_on with
  | empty => simp [halfPow]
  | @insert v A hv ih =>
    obtain ⟨hne,hb⟩ := (show b ≠ v ∧ b ∉ A by simpa using hb)
    have hf : Fixed v (fun c => P c ∧ ∀ a ∈ A, spin b a (u a) c) := by
      refine (hp v (mem_insert_self _ _)).and (fun c => ?_)
      exact forall_congr' fun a => forall_congr' fun ha =>
        spin_fixed hne.symm (ne_of_mem_of_not_mem ha hv).symm c
    have he : (fun c => P c ∧ ∀ a ∈ insert v A, spin b a (u a) c) =
        fun c => (P c ∧ ∀ a ∈ A, spin b a (u a) c) ∧ spin b v (u v) c := by
      ext c
      simp only [forall_mem_insert]
      tauto
    rw [he,spin_half hf hne.symm,ih hb (fun a ha => hp a (mem_insert_of_mem ha)),
      card_insert_of_notMem hv,Credits.halfPow_succ]
    ring

theorem all_spins (b : V) (A : Finset V) (u : V → Bool) (hb : b ∉ A) :
    mass (fun c => ∀ v ∈ A, spin b v (u v) c) = halfPow A.card := by
  simpa [mass] using spins (P := fun _ => True) b A u hb (fun _ _ _ => Iff.rfl)

end
end Tuza.Tickets
