import Tuza.DoubleGrant

/-! # Both additions marked and the short red issued on the long edge (§15)

Use the short red itself. Its activation substitutes for a fair
permission independent of the other long tip, as witnessed by the
two exact joint-event calculations. -/

namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)


def issuedNeed (f p q e a : Sym2 V) (permit : Prop) : Event V := fun c =>
  (act f p c ∧ ¬act e a c) ∨ (¬permit ∧ act f q c)

def issuedBuy (f p q e a r : Sym2 V) (permit : Prop) (c : V → Bool) : Finset (Sym2 V) :=
  (if act e a c then {r} else ∅) ∪
  (if issuedNeed f p q e a permit c then {f} else ∅)

omit [Fintype V] in
theorem issuedBuy_hits (permit : Prop) (c : V → Bool) :
    (act e a c → r ∈ issuedBuy f p q e a r permit c) ∧
    (act f p c → ¬Disjoint {f,p,r} (issuedBuy f p q e a r permit c)) ∧
    (act f q c → ¬permit → f ∈ issuedBuy f p q e a r permit c) := by
  have h₁ (ha : act e a c) : r ∈ issuedBuy f p q e a r permit c :=
    mem_union_left _ (by simp [ha])
  refine ⟨h₁,?_,?_⟩
  · intro hp
    by_cases ha : act e a c
    · exact not_disjoint_iff.mpr ⟨_,by simp,h₁ ha⟩
    exact not_disjoint_iff.mpr ⟨f,by simp,mem_union_right _ (by simp [issuedNeed,hp,ha])⟩
  intro hq hn
  exact mem_union_right _ (by simp [issuedNeed,hq,hn])

namespace ShortSpoke
variable (A : C.ShortSpoke S f e a r i)
    (W : C.CommonContact S T f p r)
    (Y : C.CommonContact S R f q t) (ht : t ∉ extended G F) (hn : r ≠ t)
include h A W Y ht hn

theorem issued_event (permit : Prop) :
    mass (issuedNeed f p q e a permit) = 5/16 - (3/16)*bit permit := by
  let B := fun c => act f p c ∧ ¬act e a c
  have hp : mass B = 1/8 := by
    apply Tuza.Requests.sole W.triad A.triangle
    intro he
    have hm : f ∈ ({e,a,r} : Finset _) := by rw [← he]; simp
    rw [mem_insert,mem_insert,mem_singleton] at hm
    rcases hm with he|hf|hf
    · exact A.diff he
    · exact A.side_contact.miss h.feasible A.single A.first hf
    exact A.outer (mem_union_left _ (hf ▸ IsFeasible.single_sub A.single A.first))
  by_cases hq : permit
  · have he : issuedNeed f p q e a permit = B := by ext; simp [issuedNeed,B,hq]
    rw [he,hp,Credits.bit_yes hq]
    norm_num
  have h₁ := (two_and_extra h A.single A.first A.second A.diff W.triad A.triangle
    Y.triad A.tag (.inl ⟨ht,rfl⟩) hn).1
  have h₂ := partition B (act f q)
  rw [hp, show (fun c => B c ∧ act f q c) =
    fun c => act f p c ∧ act f q c ∧ ¬act e a c by ext; unfold B; tauto,h₁] at h₂
  have h₃ := partition (issuedNeed f p q e a permit) (act f q)
  rw [show (fun c => issuedNeed f p q e a permit c ∧ act f q c) = act f q by
        ext; unfold issuedNeed; tauto,
    show (fun c => issuedNeed f p q e a permit c ∧ ¬act f q c) =
      fun c => B c ∧ ¬act f q c by ext; unfold B issuedNeed; tauto,
    Tuza.Requests.activation Y.triad] at h₃
  rw [Credits.bit_no hq]
  linarith only [h₂,h₃]

theorem issued_price {Ω : Type*} [Fintype Ω] [Nonempty Ω] (permit : Ω → Prop)
    (paid : Bool) (hp : grantFloor paid ≤ 𝔼 ω, bit (permit ω)) :
    22 + 77/4 + 72 * (𝔼 ω, 𝔼 c, ((issuedBuy f p q e a r (permit ω) c).card : ℚ)) +
      grantFee paid ≤ 85 := by
  have h₁ (ω) : (𝔼 c, ((issuedBuy f p q e a r (permit ω) c).card : ℚ)) ≤
      mass (act e a) + mass (issuedNeed f p q e a (permit ω)) := by
    rw [mass,mass,← expect_add_distrib]
    apply expect_le_expect
    intro c _
    refine le_trans (Nat.cast_le (α := ℚ) |>.mpr (card_union_le _ _)) ?_
    rw [Nat.cast_add]
    by_cases h₁ : act e a c <;>
      by_cases h₂ : issuedNeed f p q e a (permit ω) c <;> simp [h₁,h₂]
  have hb := expect_le_expect (s := univ) fun ω _ => h₁ ω
  simp_rw [Tuza.Requests.activation A.triangle,A.issued_event h W Y ht hn] at hb
  rw [expect_add_distrib,expect_sub_distrib,Fintype.expect_const,Fintype.expect_const,
    ← mul_expect] at hb
  cases paid <;> norm_num [grantFloor,grantFee] at hp ⊢ <;> linarith only [hp,hb]

end ShortSpoke
end
end Tuza.ColorPlan
