import Tuza.LocalRequests
import Tuza.MultipleBills
import Tuza.YPayment
import Tuza.ThirdPurchases

/-! # Capped long payments, and the joint purchase at two additions (§23) -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open Tuza.Requests (act act_local crossing)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o u v w x y z : V}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

theorem Tests.take_local (D : C.Tests e T) : Cut.Reads (T.card + 2) (longTake e T) := by
  obtain ⟨W, hw, H⟩ := tests_local_bits D
  have hh (c : V → Bool) : longTake e T c ↔ Cut.same c e = false ∧ ¬Pass e T c := by
    constructor
    · rintro ⟨f, hf, hx, hy⟩
      exact ⟨hx, fun h => Bool.false_ne_true (hy.symm.trans (h.2 f hf))⟩
    rintro ⟨hx, hn⟩
    by_contra hm
    exact hn ⟨hx, fun f hf => Bool.eq_true_of_not_eq_false fun hh => hm ⟨f, hf, hx, hh⟩⟩
  exact ⟨W, hw, fun c t ht => propext (by rw [hh, hh, (H c t ht).1, (H c t ht).2])⟩

theorem yTest_local (D : C.Tests e T) : Cut.Reads 4 (yTest true e T) := by
  unfold yTest
  split
  · exact ((Cut.Reads.same e).map (· = false)).mono (by decide)
  rename_i h
  exact D.take_local.mono (by simp at h; omega)

theorem yLong_local (D : C.Tests e T) : Cut.Reads 4 (yLong true e T true) := by
  classical
  exact (yTest_local D).by_one _ (fun _ _ hh => by simp [yLong, hh])

omit [DecidableEq V] [Fintype V] in
theorem pairedRed_local (e p g q r : Sym2 V) : Cut.Reads 8 (pairedRed e p g q r) := by
  classical
  exact (act_local e p).by_two (act_local g q) _ (fun _ _ ha hb => by simp [pairedRed, ha, hb])

theorem buyY_local (D : C.Tests s(x, y) R) :
    Cut.Reads 12 (buyY o x y u true R true) :=
  (pairedRed_local _ _ _ _ _).binary (yLong_local D)

theorem yTest_cost (D : C.Tests e T) (hf : IsFeasible (triangles G) F)
    (he : e ∈ G.edgeSet) (c : ℚ) :
    72 * mass (yTest true e T) - c * T.card ≤ Credits.boundedNet 1 c T.card := by
  by_cases hc : 3 ≤ T.card
  · simp [yTest, hc, Credits.boundedNet, Tuza.Requests.cross_price he]
    <;> norm_num
  have hh := longTake_bound hf he D
  rw [Credits.halfPow_succ] at hh
  simp only [yTest, true_and, hc, ↓reduceIte, Credits.boundedNet, Credits.requestNet]
  linarith only [hh]

/-- The same cap covers any larger test list that is a subset of crossings.
The small case uses the actual permission event. -/
def capped (e : Sym2 V) (T : Finset (Sym2 V)) (A : Event V) : Event V :=
  if 3 ≤ T.card then crossing e else A

omit [DecidableEq V] [Fintype V] in
theorem capped_local {A : Event V} {d : ℕ} (hd : 2 ≤ d)
    (hl : T.card ≤ 2 → Cut.Reads d A) :
    Cut.Reads d (capped e T A) := by
  unfold capped
  split
  · exact ((Cut.Reads.same e).map (· = false)).mono hd
  exact hl (by omega)

omit [DecidableEq V] [Fintype V] in
theorem capped_hit {A : Event V} {c : V → Bool} (ha : A c) (he : crossing e c) :
    capped e T A c := by unfold capped; split <;> assumption

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

omit [Fintype Ω] [Nonempty Ω] in
theorem permitted_local (D : C.Tests e T) (L : C.Trial e f) (permit : Ω → Prop) (ω : Ω) :
    Cut.Reads 5 (capped e T (permittedTake e f T permit ω)) := by
  apply capped_local (by decide)
  intro hc
  unfold permittedTake
  split
  · exact D.take_local.mono (by omega)
  exact (D.insert L).take_local.mono (by have := card_insert_le f T; omega)

theorem permitted_local_net (hf : IsFeasible (triangles G) F) (he : e ∈ G.edgeSet)
    (D : C.Tests e T) (L : C.Trial e f) (permit : Ω → Prop)
    (hp : 1 / 2 ≤ 𝔼 ω, Credits.bit (permit ω)) :
    72 * (𝔼 ω, mass (capped e T (permittedTake e f T permit ω))) - 39 / 4 * T.card ≤ 51 / 4 := by
  by_cases hc : 3 ≤ T.card
  · simp only [capped, hc, ↓reduceIte, Fintype.expect_const, Tuza.Requests.cross_price he]
    linarith only [show (3 : ℚ) ≤ T.card by exact_mod_cast hc]
  simpa only [capped, hc, ↓reduceIte] using permittedTake_net hf he D L permit hp

omit [Fintype V] in
theorem shortSpoke_local (e a f b p r : Sym2 V) :
    Cut.Reads 12 (shortSpoke e a f b p r) := by
  classical
  apply ((act_local e a).pair (act_local e p) Prod.mk).by_two (act_local f b)
  intro c t h₁ h₂
  obtain ⟨ha, hp⟩ := Prod.mk.inj h₁
  simp [shortSpoke, ha, hp, h₂]

theorem takeOuter_local (C : ColorPlan G F) (e : Sym2 V) :
    Cut.Reads ((C.basicTriangles e).card + (C.exteriorBases e).card + 2) (C.takeOuter e) := by
  classical
  refine ((C.outerTests_spec e).take_local.by_one _ (fun c t h => ?_)).mono
    (Nat.add_le_add_right (C.outerTests_card e) _)
  simp [takeOuter, h]

/-- Agreeing on the crossing statuses of these partners is enough
to replay the entire outer coverage obligation. -/
def partnerTrace (C : ColorPlan G F) (e : Sym2 V) (c : V → Bool) :=
  (Cut.same c e, fun a : C.outerTests e => Cut.same c a)

theorem partner_local (C : ColorPlan G F) (e : Sym2 V) :
    Cut.Reads (2 + (C.outerTests e).card * 2) (C.partnerTrace e) := by
  have hh : Cut.Reads ((C.outerTests e).card * 2)
      (fun c => fun a : C.outerTests e => Cut.same c a) :=
    Cut.Reads.over (C.outerTests e) (fun r c => Cut.same c r)
      (fun r _ => Cut.Reads.same r) _ (fun _ _ h => funext fun i => h i i.property)
  exact (Cut.Reads.same e).pair hh Prod.mk

theorem outer_replay {c t : V → Bool} (hc : C.partnerTrace e t = C.partnerTrace e c)
    (H : C.outerCovered e t S) : C.outerCovered e c S := by
  intro a ha r hr ht h
  have hm : a ∈ C.outerTests e := mem_filter.mpr ⟨ha, r, hr, ht⟩
  obtain ⟨he, hf⟩ := Prod.mk.inj hc
  exact H a ha r hr ht ⟨he.trans h.1, (congrFun hf ⟨a, hm⟩).trans h.2⟩

include h hi in
theorem MultipleLengths.local_two (A : C.MultipleLengths u v x)
    (hb : (C.baseTriangles s(u, x)).card = 2) (hx : 2 ≤ (C.exteriorBases s(v, x)).card) :
    ∃ buy : Cut.Trader V (Sym2 V), Cut.Reads 18 buy ∧
      (∀ c, C.outerCovered s(u, x) c (buy c) ∧ C.outerCovered s(v, x) c (buy c)) ∧
      22 + 77 / 4 + 72 * (𝔼 c, ((buy c).card : ℚ)) - 2 * (39 / 4) ≤ 86 := by
  obtain ⟨B, hh, hc⟩ := A.both_requested h hi hb hx
  obtain ⟨Q, hQ, hq⟩ := ((C.partner_local s(u, x)).pair (C.partner_local s(v, x)) Prod.mk).cheapest B
  refine ⟨Q, hQ.mono ?_, fun c => ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := A.counts h hi
    have := A.two
    have := A.short
    have := C.outerTests_card s(u, x)
    have := C.outerTests_card s(v, x)
    omega
  · obtain ⟨t, ht, he⟩ := (hq c).2
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj ht
    rw [he]
    exact ⟨outer_replay h₁ (hh t).1, outer_replay h₂ (hh t).2⟩
  have hh : (𝔼 c, ((Q c).card : ℚ)) ≤ 𝔼 c, ((B c).card : ℚ) :=
    expect_le_expect fun c _ => Nat.cast_le.mpr (hq c).1
  linarith only [hc, hh]

end
end Tuza.ColorPlan
