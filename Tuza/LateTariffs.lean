import Tuza.LateEmpty

/-! # The head splits and local accounts of §21

An offer designates the part paid by the invoking endpoint. The
complement uses the same draw and the opposite inequality. External
ticket charges below are debits, not additional independent purchases.
-/
namespace Tuza.Requests
open Finset Sym2
noncomputable section
variable {I V : Type*} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {e f r : Sym2 V}

inductive Offer
  | standard | relaxed | large | doubled | dispensableX | dispensableF
  deriving DecidableEq

namespace Offer

def units : Offer → ℕ
  | standard => 36
  | relaxed => 48
  | large => 24
  | doubled => 30
  | dispensableX => 43
  | dispensableF => 39

def price (x : Offer) := (x.units : ℚ)/4

def policy (x : Offer) := Policy.portion x.units (by cases x <;> decide)

def own (x : Offer) (i : I) (e f : Sym2 V) : Purchase I V :=
  buy (take x.policy i (act e f)) e

def other (x : Offer) (i : I) (e f : Sym2 V) : Purchase I V :=
  buy (fun b s c => b = true ∧ ¬x.policy.granted b (s i) ∧ act e f c) f

theorem split (x : Offer) (i : I) (ht : {e, f, r} ∈ triangles G) :
    bill (x.own i e f) = x.price ∧ bill (x.other i e f) = 18-x.price ∧
    ∀ s c, act e f c →
      Hits (x.own i e f true s c ∪ x.other i e f true s c) {e, f, r} ∧
      (x.own i e f true s c = ∅ ∨ x.other i e f true s c = ∅) := by
  rw [own, other, bill_buy, bill_buy]
  have hh := split_cost ht i x.units x.policy.valid
  refine ⟨hh.1, hh.2, ?_⟩
  intro s c ha
  by_cases h : x.policy.granted true (s i)
  · exact ⟨⟨e, mem_union_left _ (mem_buy ⟨h, ha⟩), by simp⟩, .inr (by simp [buy, h])⟩
  exact ⟨⟨f, mem_union_right _ (mem_buy ⟨rfl, h, ha⟩), by simp⟩,
    .inl (by simp [buy, take, h])⟩

theorem menu :
    standard.price = 9 ∧ relaxed.price = 12 ∧
    18 - doubled.price = 21/2 ∧ 18 - large.price = relaxed.price ∧
    dispensableX.price = 43/4 ∧ dispensableF.price = 39/4 := by decide +kernel

theorem bounded (x : Offer) : x.price ≤ 12 := by cases x <;> decide +kernel

end Offer

inductive Vacant
  | noOptions | oneSingle | oneSpoke | twoOneSide | large
  | twoSingles | twoWithSpoke | three | four
  deriving DecidableEq

namespace Vacant

def head : Vacant → ℚ
  | noOptions => 36
  | oneSingle => 27 + Offer.relaxed.price
  | oneSpoke => 2*18 + 5
  | twoOneSide => 63/2 + Offer.standard.price
  | large => 36 + Offer.large.price
  | twoSingles => 2 * Offer.relaxed.price + 2 * (27/4)
  | twoWithSpoke => 2*5 + 18 + Offer.standard.price + 72/16
  | three => 2 * Offer.dispensableX.price + 3 * (27/4)
  | four => 2 * Offer.doubled.price + 4 * (27/4)

theorem bound (x : Vacant) : 44 + x.head ≤ 86 := by cases x <;> decide +kernel

end Vacant
end
end Tuza.Requests

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k r s t a b p q d l j m : Sym2 V}
    {u v w x y z α : V} (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open Tuza.Requests

def OnlySingles (C : ColorPlan G F) (S : Finset (Sym2 V)) (e : Sym2 V) : Prop :=
  ∀ T ∈ C.basicTriangles e, SinglePartner F S T

def SpokeSide (C : ColorPlan G F) (S : Finset (Sym2 V)) (e f : Sym2 V) : Prop :=
  C.OnlySingles S e ∧ ∃ T, C.BasicSpoke f T

/-- These alternatives include the graph premises distinguishing
the light and the two conditional ticket prices. -/
inductive EmptyQuote (C : ColorPlan G F) (S : Finset (Sym2 V)) (e f : Sym2 V) :
    Vacant → Prop
  | zero (he : (C.exteriorBases e).card = 0) (hf : (C.exteriorBases f).card = 0) :
      EmptyQuote C S e f .noOptions
  | oneSingle (he : (C.exteriorBases e).card = 1) (hf : (C.exteriorBases f).card = 0)
      (H : C.OnlySingles S f) : EmptyQuote C S e f .oneSingle
  | oneSpoke (he : (C.exteriorBases e).card = 1) (hf : (C.exteriorBases f).card = 0)
      (H : C.SpokeSide S e f) : EmptyQuote C S e f .oneSpoke
  | two (he : (C.exteriorBases e).card = 2) (hf : (C.exteriorBases f).card = 0)
      (H : C.OnlySingles S f) : EmptyQuote C S e f .twoOneSide
  | large (he : 3 ≤ (C.exteriorBases e).card) (hf : (C.exteriorBases f).card = 0)
      (H : C.OnlySingles S f) : EmptyQuote C S e f .large
  | light (he : (C.exteriorBases e).card = 1) (hf : (C.exteriorBases f).card = 1)
      (H : C.OnlySingles S e) (J : C.OnlySingles S f) : EmptyQuote C S e f .twoSingles
  | conditional (he : (C.exteriorBases e).card = 1) (hf : (C.exteriorBases f).card = 1)
      (H : C.SpokeSide S e f ∨ C.SpokeSide S f e) : EmptyQuote C S e f .twoWithSpoke
  | three (he : (C.exteriorBases e).card = 2) (hf : (C.exteriorBases f).card = 1)
      (H : C.OnlySingles S e) (J : C.OnlySingles S f)
      (L : C.exteriorOptions f ⊆ C.exteriorOptions e) : EmptyQuote C S e f .three
  | four (he : (C.exteriorBases e).card = 2) (hf : (C.exteriorBases f).card = 2)
      (H : C.OnlySingles S e) (J : C.OnlySingles S f)
      (L : ∃ α x y u v, S = tri α x y ∧ e = s(α, x) ∧ f = s(α, y) ∧ C.DoubleOption α x y u v) :
      EmptyQuote C S e f .four

namespace ShortDuo
variable (D : C.ShortDuo S e f g r s)
include D h

theorem with_one (he : (C.exteriorBases e).card = 1) :
    C.OnlySingles S f ∨ C.SpokeSide S e f := by
  by_cases hf : C.OnlySingles S f
  · exact .inl hf
  unfold OnlySingles at hf
  push Not at hf
  obtain ⟨T, ht, hn⟩ := hf
  have hb := (spoke_or_partner h D.single D.right ht).resolve_right hn
  rw [←card_exteriorOptions D.single D.left] at he
  obtain ⟨_, ha⟩ := card_pos.mp (show 0 < (C.exteriorOptions e).card by omega)
  exact .inr ⟨fun _ hu => D.only_one_spoke h hu hb (mem_exteriorOptions.mp ha), _, hb⟩

include hinj
theorem empty_quote (K : C.BlockKit) (hg : C.fullTriangles g = ∅)
    (ho : (C.exteriorBases f).card ≤ (C.exteriorBases e).card) :
    ∃ q, C.EmptyQuote S e f q ∧ K.TailCost S S 44 ∧ 44 + q.head ≤ 86 := by
  suffices ∃ q, C.EmptyQuote S e f q by
    obtain ⟨q, hq⟩ := this
    exact ⟨q, hq, D.empty_tail h K hg, q.bound⟩
  by_cases he : (C.exteriorBases e).card = 0
  · exact ⟨_, .zero he (by omega)⟩
  by_cases hj : (C.exteriorBases e).card = 1
  · by_cases hf : (C.exteriorBases f).card = 0
    · rcases D.with_one h hj with H|H
      · exact ⟨_, .oneSingle hj hf H⟩
      exact ⟨_, .oneSpoke hj hf H⟩
    have hf' : (C.exteriorBases f).card = 1 := by omega
    rcases D.with_one h hj with H|H
    · rcases D.swap.with_one h hf' with J|J
      · exact ⟨_, .light hj hf' J H⟩
      exact ⟨_, .conditional hj hf' (.inr J)⟩
    exact ⟨_, .conditional hj hf' (.inl H)⟩
  have hh : 2 ≤ (C.exteriorBases e).card := by omega
  by_cases hf : (C.exteriorBases f).card = 0
  · have H := fun T ht => D.multi_second (T := T) h hh ht
    by_cases hi : (C.exteriorBases e).card = 2
    · exact ⟨_, .two hi hf H⟩
    exact ⟨_, .large (by omega) hf H⟩
  obtain ⟨hi, L, H, J⟩ := D.both_grow h hinj hh (by omega)
  by_cases hk : (C.exteriorBases f).card = 1
  · exact ⟨_, .three hi hk H J L⟩
  obtain ⟨α, x, y, u, v, h₁, h₂, h₃, _, M⟩ := D.equal_two h hinj hh (by omega)
  exact ⟨_, .four hi (by omega) H J ⟨_, _, _, _, _, h₁, h₂, h₃, M⟩⟩

end ShortDuo
end Tuza.ColorPlan
