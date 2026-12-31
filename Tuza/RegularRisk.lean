import Tuza.RegularProtection

/-! # Exact finite probability estimates for the three demand rows -/
namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Credits (bit halfPow Row)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {e f r : Sym2 V} {A T : Finset (Sym2 V)} {i : C.B} {a : Row}

/-- Regular priorities and requests are always for single partners.
This is why their prescribed bits cannot include the tip of a marked
spoke contact on this demand. -/
structure SingleTests (C : ColorPlan G F) (e : Sym2 V) (A : Finset (Sym2 V)) : Prop where
  trial : C.Tests e A
  single : ∀ f ∈ A, ∃ S, {S} ∈ F ∧ f ∈ S

theorem SingleTests.union {B : Finset (Sym2 V)} (H : C.SingleTests e A) (D : C.SingleTests e B) :
    C.SingleTests e (A ∪ B) :=
  ⟨H.trial.union D.trial,fun f hf => (mem_union.mp hf).elim (H.single f) (D.single f)⟩

theorem SingleTests.sub {B : Finset (Sym2 V)} (H : C.SingleTests e A) (hs : B ⊆ A) :
    C.SingleTests e B := ⟨fun f hf => H.trial f (hs hf),fun f hf => H.single f (hs hf)⟩

namespace BlockKit
variable (K : C.BlockKit) (h : IsFeasible (triangles G) F)
    (H : C.SingleTests e A) (he : e ∈ G.edgeSet)
include h H he

theorem mark_tail (B : C.OneBook e) (ht : C.BookContact e {e,f,r})
    (htri : {e,f,r} ∈ triangles G) (hf : C.OrdinarySpoke f) (hm : r ∈ C.marks) :
    3/4 * halfPow (A.card + 1) ≤ K.chance false e A := by
  obtain ⟨b,hb,hz⟩ := C.inBlock _ hm
  have hr : r ∈ C.zone b := by rw [zone,ite_eq_left hb]; exact hz
  let i : C.B := ⟨b,hb⟩
  have hout : f ∉ A := by
    intro hmem
    obtain ⟨_,hs,hf'⟩ := H.single f hmem
    exact hf.off_single hs hf'
  have h₁ := H.trial.chance h he
  have h₂ := Pass.insert_chance H.trial (show C.Trial e f from ⟨hf.blue,_,.inr hm,htri⟩) h he
  have h₃ := mark_chance H.trial h htri (i := i) hr hout
  have hu := expect_le_expect (s := univ)
    (fun c _ => K.mark_point (i := i) (A := A) h B ht htri hf.blue hr c)
  rw [expect_add_distrib,expect_add_distrib,← mul_expect,← mul_expect,← mul_expect] at hu
  rw [Credits.halfPow_succ (A.card + 1)] at h₂
  rw [Credits.halfPow_succ (A.card + 3),Credits.halfPow_succ (A.card + 2),
    Credits.halfPow_succ (A.card + 1)] at h₃
  exact le_trans (by linarith only [h₁,h₂,h₃]) hu

theorem plain_bound (coin : Bool) (hp : ∀ T, ¬C.BookContact e T) :
    halfPow (A.card + 1) ≤ K.chance coin e A :=
  K.pass_bound (H.trial.chance h he) fun _ hc _ => ⟨hc,fun _ hT => (hp _ hT).elim⟩

theorem marked_bound (hblue : e ∈ C.blue) (hm : C.MarkedOnly e)
    (hmany : ¬C.OneBook e → C.PaidMarks e) :
    3/4 * halfPow (A.card + 1) ≤ K.chance false e A := by
  have hw : 3/4 * halfPow (A.card + 1) ≤ halfPow (A.card + 1) := by
    linarith [Credits.halfPow_nonneg (A.card + 1)]
  by_cases h₁ : C.OneBook e
  case neg => exact hw.trans (K.marks_paid h H.trial he hblue (hmany h₁) false)
  by_cases ht : ∃ T, C.BookContact e T
  · obtain ⟨T,hT⟩ := ht
    obtain ⟨htri,f,r,hf,hr,rfl⟩ := hm T hT
    exact K.mark_tail h H he h₁ hT htri hf hr
  exact hw.trans (K.plain_bound h H he false (fun T hT => ht ⟨T,hT⟩))

theorem row_head (D : C.Risk e a) :
    a.a / 2 * halfPow (A.card + 1) ≤ K.chance true e A := by
  cases D with
  | plain hn => simpa [Row.a] using K.plain_bound h H he true hn
  | exterior hb =>
    have hu := K.exterior_bound h true H.trial he hb
    rw [Credits.halfPow_succ (A.card + 1)] at hu
    unfold Row.a
    linarith
  | marked hm _ => simpa [Row.a] using K.marks_head h H.trial he hm

theorem row_tail (D : C.Risk e a) (hblue : e ∈ C.blue) (m : ℕ) :
    a.b m / 2 * halfPow (A.card + 1) ≤ K.chance false e A := by
  cases D with
  | plain hn => simpa [Row.b] using K.plain_bound h H he false hn
  | exterior hb =>
    have hu := K.exterior_bound h false H.trial he hb
    rw [Credits.halfPow_succ (A.card + 1)] at hu
    unfold Row.b
    linarith
  | marked hm hmany =>
    have hu := K.marked_bound h H he hblue hm hmany
    simp only [Row.b]
    split <;> linarith only [hu,Credits.halfPow_nonneg (A.card + 1)]

end BlockKit
end
end Tuza.ColorPlan
