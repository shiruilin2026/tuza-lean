import Tuza.TicketSwitch

/-! # Joint ticket cost with the reciprocal exchanges made on the graph

The input on heads is the set of short purchases before the exchanges.
The hypothesis on assignments is uniqueness of the added base per
affected short demand. The substitution has no independence requirement
between the switches at different bases.
-/
namespace Tuza.ColorPlan.Register
open Finset Sym2 Tickets
open Credits (bit)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    (R : C.Register) (h : IsOptimal (triangles G) F)
    {i : C.release} {a : V} {c : V → Bool}

def Unique : Prop :=
  ∀ i j, (R.portfolio i).rebate → (R.portfolio j).rebate →
    ∀ a ∈ (R.portfolio i).L, ∀ y ∈ (R.portfolio j).L,
      demandAt (R.data i) a = demandAt (R.data j) y → i = j

def remove (c : V → Bool) := univ.biUnion fun i => (R.portfolio i).remove c

def insertSpokes (c : V → Bool) := univ.biUnion fun i => (R.portfolio i).insertSpoke c

def substitute (A : Finset (Sym2 V)) (c : V → Bool) :=
  ((A \ R.remove c) ∪ R.insertSpokes c) ∪ R.edges true c

def individuals : ℚ := ∑ i, (R.portfolio i).individualDebit

theorem debit_eq :
    R.debit = R.individuals - 72 * ∑ i, mass (R.portfolio i).switch := by
  simp_rw [debit,TicketPortfolio.net,sum_sub_distrib,← mul_sum,individuals]

theorem removed {e : Sym2 V} (he : e ∈ R.remove c) :
    ∃ i, (R.portfolio i).switch c ∧ ∃ a ∈ (R.portfolio i).L, demandAt (R.data i) a = e := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
  unfold TicketPortfolio.remove at hi
  split at hi
  · exact ⟨i,by assumption,mem_image.mp hi⟩
  simp at hi

include h

theorem replacement {A : Finset (Sym2 V)}
    (hs : (R.portfolio i).switch c) (ha : a ∈ (R.portfolio i).L) :
    R.edge i ∈ R.substitute A c ∧
    ∀ T, C.BasicSpoke (demandAt (R.data i) a) T → ¬Disjoint T (R.substitute A c) := by
  obtain ⟨hp,_,_,hh⟩ := (R.portfolio i).switched h hs ha
  refine ⟨mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,hp⟩),?_⟩
  intro T ht
  obtain ⟨e,he,hf⟩ := not_disjoint_iff.mp (hh T ht)
  exact not_disjoint_iff.mpr ⟨_,he,mem_union_left _
    (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,hf⟩))⟩

theorem removable {A : Finset (Sym2 V)}
    (ha : ∀ i, (R.portfolio i).rebate → ∀ a ∈ (R.portfolio i).L,
      ∀ f r, C.NamedSpoke (demandAt (R.data i) a) f r →
      Simultaneous c (demandAt (R.data i) a) f →
      Simultaneous c (demandAt (R.data i) a) (R.edge i) →
      demandAt (R.data i) a ∈ A) : R.remove c ⊆ A := by
  intro e he
  obtain ⟨i,hs,a,hu,rfl⟩ := R.removed he
  obtain ⟨_,hb,⟨f,r,H,hf,_⟩,_⟩ := (R.portfolio i).switched h hs hu
  exact ha i hs.1 a hu f r H hf hb

theorem preserves_spoke {A T : Finset (Sym2 V)} {e : Sym2 V} (he : e ∈ A)
    (ht : C.BasicSpoke e T) : ¬Disjoint T (R.substitute A c) := by
  by_cases hm : e ∈ R.remove c
  · obtain ⟨i,hs,a,hu,rfl⟩ := R.removed hm
    exact (R.replacement h hs hu).2 T ht
  obtain ⟨_,_,_,_,_,rfl⟩ := ht
  exact not_disjoint_iff.mpr ⟨e,by simp,mem_union_left _ (mem_union_left _
    (mem_sdiff.mpr ⟨he,hm⟩))⟩

theorem remove_card (hu : R.Unique) (c : V → Bool) :
    ((R.remove c).card : ℚ) = 2 * ∑ i, bit ((R.portfolio i).switch c) := by
  unfold remove
  rw [card_biUnion]
  · simp only [Nat.cast_sum,TicketPortfolio.removed _ h,← mul_sum]
  intro i _ j _ hij
  refine disjoint_left.mpr ?_
  intro e he hf
  simp only [TicketPortfolio.remove] at he hf
  split at he <;> [skip; simp at he]
  split at hf <;> [skip; simp at hf]
  rename_i hi hj
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  obtain ⟨y,hy,he⟩ := mem_image.mp hf
  exact hij (hu i j hi.1 hj.1 _ ha _ hy he.symm)

theorem insert_card (c : V → Bool) :
    ((R.insertSpokes c).card : ℚ) ≤ ∑ i, bit ((R.portfolio i).switch c) := by
  simp_rw [← TicketPortfolio.inserted _ h,← Nat.cast_sum]
  exact_mod_cast (show (R.insertSpokes c).card ≤ ∑ i, ((R.portfolio i).insertSpoke c).card from
    card_biUnion_le)

theorem substitute_card (hu : R.Unique) (A : Finset (Sym2 V)) (ha : R.remove c ⊆ A) :
    ((R.substitute A c).card : ℚ) + ∑ i, bit ((R.portfolio i).switch c) ≤
      A.card + ((R.edges true c).card : ℚ) := by
  have h₁ : ((R.substitute A c).card : ℚ) ≤
      ((A \ R.remove c).card : ℚ) + (R.insertSpokes c).card + (R.edges true c).card := by
    unfold substitute
    exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have h₂ : ((A \ R.remove c).card : ℚ) + (R.remove c).card = A.card := by
    exact_mod_cast card_sdiff_add_card_eq_card ha
  rw [R.remove_card h hu] at h₂
  linarith only [h₁,h₂,R.insert_card h c]

/-- Only the actual retained and inserted edges are charged on heads.
The tails payment at these bases is unchanged. -/
theorem substitute_budget (hu : R.Unique) (A : (V → Bool) → Finset (Sym2 V))
    (ha : ∀ c, R.remove c ⊆ A c) :
    72 * (𝔼 c, ((R.substitute (A c) c).card : ℚ)) +
      44 * (𝔼 c, ((R.edges false c).card : ℚ)) + R.individuals ≤
    72 * (𝔼 c, ((A c).card : ℚ)) + 14 * C.release.card + R.charge := by
  have hs := expect_le_expect (s := univ) fun c _ => R.substitute_card h hu (A c) (ha c)
  rw [expect_add_distrib,expect_add_distrib,expect_sum_comm] at hs
  have hb := R.budget h
  rw [outlay,R.debit_eq] at hb
  unfold mass at hb
  linarith only [hs,hb]

end
end Tuza.ColorPlan.Register
