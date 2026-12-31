import Tuza.HeadScreen

/-! # Local payments at all three ordinary designated patterns (§23)

The payment at P always takes the crossing long edge. It screens only
the remaining pair. For O and M there are at most four heads obligations.
-/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T U W Z : Edges V}
  {e f r : Sym2 V} (h : IsOptimal (triangles G) F)
  {I : Type*} [Fintype I] [DecidableEq I] {A : Consent I V} {p : ℚ} {D : ℕ}

theorem LocalConsent.weaken {q : ℚ} (H : C.LocalConsent S A p D) (hp : p ≤ q) :
    C.LocalConsent S A q D := by
  obtain ⟨P, hp', hP, H⟩ := H
  exact ⟨P, hp'.trans hp, hP, H⟩

open Credits (Permission)
theorem PatternP.local_pay (B : C.PatternP S T U) (A : Consent I V)
    (P Q : Permission) (u v : Bool) {i j : I} (hne : i ≠ j)
    (ha : A T = issued P u i) (hb : A U = issued Q v j) :
    C.LocalConsent S A (86 - P.fee - Q.fee) 12 := by
  obtain ⟨e, r, he, ⟨X, Y, H⟩, hh⟩ := B.rules
  let L := Tuza.Requests.long I e
  let R := cancelPair (A T) (A U) X Y r
  choose M hM hm using fun s => (trace_local G {T, U}).cheapest (R true s)
  let J : Purchase I V := fun b => if b then M else R false
  refine ⟨fun b s c => L b s c ∪ J b s c, ?_, ?_, ?_⟩
  · have hl : bill L = 58 := long_edge_bill I he
    have hr : 58 + bill R + P.fee + Q.fee ≤ 86 := by
      unfold R
      rw [ha, hb]
      exact H.rates.ordinary P Q u v hne r
    have hj : bill J ≤ bill R := by
      apply price_mono
      rintro (_|_) s c
      · exact le_rfl
      exact Nat.cast_le.mpr (hm s c).1
    linarith only [bill_union L J, hl, hr, hj]
  · intro s
    have hl : Cut.Reads 2 (L true s) := by
      obtain ⟨W, hw, hW⟩ := Cut.Reads.same e
      exact ⟨W, hw, fun c t h => by simp [L, Tuza.Requests.long, buy, crossing, hW c t h]⟩
    have h₂ : ({T, U} : Finset _).card ≤ 2 := card_le_two
    exact (hl.binary (hM s)).mono (by omega)
  intro K b σ c s W g k J' hn hd
  obtain ⟨hl, hr⟩ := disjoint_union_right.mp hd
  rcases hh J' with hge|hw
  · subst g
    exact False.elim (disjoint_left.mp hl J'.demand_mem (mem_buy (J'.unpaid hn).1))
  have hr' : ∃ t, ¬K.secured b σ t W ∧ Disjoint W (R b s t) := by
    cases b
    · exact ⟨c, hn, hr⟩
    obtain ⟨t, ht, hq⟩ := (hm s c).2
    have hy : W ∈ ({T, U} : Finset _) := by simpa using hw
    exact ⟨t, fun H => hn ((trace_secured J'.1 hy ht K σ).mp H),
      hq ▸ (show Disjoint W (M s c) from hr)⟩
  obtain ⟨t, hn', hr'⟩ := hr'
  have hp := H.protects (A T) (A U) K b σ t s
  rcases hw with rfl|rfl
  · exact ⟨B.first, hp.1 hn' hr'⟩
  exact ⟨B.second, hp.2 hn' hr'⟩

theorem PatternO.local_pay (B : C.PatternO S T) (A : Consent I V)
    {u : ℚ} (hq : 11 / 2 ≤ units (A T) / 8 - u) :
    C.LocalConsent S A (163/2 - u) 12 := by
  obtain ⟨_, _, P, W, Z, _, _, hh⟩ := B.rules
  refine (B.pay A hq).on_list (U := {T, P, W, Z}) ?_ ?_
  · intro K σ c R g k E _
    simpa using hh E
  have h₁ := card_insert_le T ({P, W, Z} : Finset _)
  have h₂ := card_insert_le P ({W, Z} : Finset _)
  have h₃ : ({W, Z} : Finset _).card ≤ 2 := card_le_two
  omega

include h
theorem PatternM.named (B : C.PatternM S T U W Z e r) :
    C.NamedHeads S {T, U, W, Z} := by
  intro K σ c R g k E hn
  rcases B.paid E with rfl|rfl|rfl
  · simp
  · simp
  have hm := no_base_head h B.base E hn
  rw [B.lists] at hm
  exact mem_insert_of_mem (mem_insert_of_mem hm)

theorem Designations.local_split (B : C.Designations S) (d : ContactIndex V → Bool) :
    C.LocalConsent S (splitRule d) 86 12 := by
  rcases B with ⟨T, U, B⟩|⟨T, B⟩|⟨T, U, W, Z, e, r, B⟩
  · obtain ⟨_, _, _, ⟨_, _, H⟩, _⟩ := B.rules
    exact (B.local_pay (splitRule d) .mutual .mutual (d T) (d U) H.distinct rfl rfl).weaken
      (by norm_num [Permission.fee])
  · exact (B.local_pay (splitRule d) (u := 0) (by rw [split_units]; norm_num)).weaken
      (by norm_num)
  refine (B.split h d).on_list (B.named h) ?_
  have h₁ := card_insert_le T ({U, W, Z} : Finset _)
  have h₂ := card_insert_le U ({W, Z} : Finset _)
  have h₃ : ({W, Z} : Finset _).card ≤ 2 := card_le_two
  omega

end
end Tuza.ColorPlan
