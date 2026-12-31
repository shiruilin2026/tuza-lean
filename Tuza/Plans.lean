import Tuza.Hall

/-! # Aggregating the two correction choices over all singles (§3) -/

namespace Tuza
open Finset

/-- Take the union of the selected demands and classes. Counting each
selection separately already costs at most two per single. -/
theorem all_choices {E : Type*} [DecidableEq E] [Finite E]
    {F : GroupFamily E} {H : Finset (Finset E)}
    (hf : IsFeasible H F) (h3 : TripleSystem H) (R : Finset E → E → E → Prop)
    (hn : ∀ S : Finset E, {S} ∈ F → ¬ ∃ f : S → E, Function.Injective f ∧ ∀ i, R S i.val (f i)) :
    ∃ L B : Finset E, L.card + B.card + 2 * (books F).card ≤ 2 * F.card ∧
      ∀ S : Finset E, {S} ∈ F → ∀ e ∈ S, ∀ r, R S e r → e ∈ L ∨ r ∈ B := by
  classical
  let T := H.filter fun S => {S} ∈ F
  have ht {S : Finset E} : S ∈ T ↔ {S} ∈ F := by
    refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
    exact (hf.valid _ h).subset (mem_singleton_self S)
  have hcard : T.card + (books F).card ≤ F.card := by
    have hs : allSingles T ⊆ F \ books F := by
      intro A hA
      obtain ⟨S,hS,rfl⟩ := mem_image.mp hA
      exact mem_sdiff.mpr ⟨ht.mp hS, by simp [books]⟩
    have hc := card_le_card hs
    rw [allSingles, card_image_of_injective _ singleton_injective] at hc
    have := card_sdiff_add_card_eq_card (show books F ⊆ F from filter_subset _ _)
    omega
  have hp (S : Finset E) : ∃ p : Finset E × Finset E, S ∈ T →
      p.1.card + p.2.card ≤ 2 ∧ ∀ e ∈ S, ∀ r, R S e r → e ∈ p.1 ∨ r ∈ p.2 := by
    by_cases hS : S ∈ T
    · obtain ⟨L, B, h, _, _, hc⟩ :=
        two_choices (h3 S (mem_filter.mp hS).1) (R S) (hn S (ht.mp hS))
      exact ⟨(L,B), fun _ => ⟨h,hc⟩⟩
    exact ⟨(∅,∅), fun hm => False.elim (hS hm)⟩
  obtain ⟨p,hp⟩ := Classical.axiomOfChoice hp
  let L := T.biUnion fun S => (p S).1
  let B := T.biUnion fun S => (p S).2
  refine ⟨L, B, ?_, ?_⟩
  · have hsum : L.card + B.card ≤ 2 * T.card := by
      calc
        _ ≤ (∑ S ∈ T, (p S).1.card) + ∑ S ∈ T, (p S).2.card :=
          Nat.add_le_add card_biUnion_le card_biUnion_le
        _ = ∑ S ∈ T, ((p S).1.card + (p S).2.card) := sum_add_distrib.symm
        _ ≤ ∑ _S ∈ T, 2 := sum_le_sum fun S hS => (hp S hS).1
        _ = _ := by simp [Nat.mul_comm]
    omega
  · intro S hS e he r her
    have hST := ht.mpr hS
    rcases (hp S hST).2 e he r her with hl | hb
    · exact .inl (mem_biUnion.mpr ⟨S,hST,hl⟩)
    · exact .inr (mem_biUnion.mpr ⟨S,hST,hb⟩)

end Tuza
