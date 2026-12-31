import Tuza.Joint18Merge

/-! # All D′ pairs, other uses and prior bills on the same released bases -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open FullCut
namespace PrimeBatch
variable (B : C.PrimeBatch J) (h : IsOptimal (triangles G) F) {i j k : J}

variable {M : Type*} [Fintype M] (A : C.TicketSheet M)
    (hn : ∀ j, (A.row j).role ≠ .prime)
    (hd : ∀ i j, B.contact i ≠ (A.row j).contact)
    {X : C.MarkBuy}

include h hn hd

set_option maxHeartbeats 570000 in
theorem merged_payment {d : ℕ} {n : ℝ} {x : C.MarkTally} (hs : A.Separate)
    (hx : A.ready A.plain X) (hl : C.MarkBound X x d n) :
    ∃ (Y : C.MarkBuy) (t : C.MarkTally),
      C.MarkBound Y t (max d 21) (n + C.release.card + 3 * B.pairs.card) ∧
      C.tallyWeight t + ((∑ i ∈ B.singlesLeft, (B.merge h A hd).unpairedRate (.inl i) : ℚ) : ℝ)
        ≤ C.tallyWeight x + 14 * C.release.card + 28 * Fintype.card J +
          ((∑ j, (A.row j).role.rate : ℚ) : ℝ) ∧
      (∀ b σ c T, A.safe A.plain X b σ c T → ¬Disjoint T (Y b σ c)) ∧
      (∀ b σ c j, (A.row j).required b c → ¬Disjoint (A.row j).contact (Y b σ c)) ∧
      (∀ (K : C.BlockKit) b σ c i, B.request i ∈ B.pairs →
        ¬K.secured b σ c (B.request i) → ¬Disjoint (B.request i) (Y b σ c)) ∧
      ∀ (K : C.BlockKit) b σ c i, ¬K.secured b σ c (B.contact i) →
        ¬Disjoint (B.contact i) (Y b σ c) := by
  let L := B.merge h A hd
  obtain ⟨P,hp⟩ := B.merge_pairing h A hn hd
  obtain ⟨Y,t,hb,hw,hf,h₁,h₂⟩ := P.pay L.plain h
    (B.merge_separate h A hd hs) (B.merge_ready h A hd hx) hl
  rw [hp] at h₁
  refine ⟨Y,t,by simpa using hb,?_,?_,?_,?_,?_⟩
  · rw [B.merge_left h A hn hd,sum_image Sum.inl_injective.injOn,Fintype.sum_sum_type] at hw
    have he : (∑ i : J, (L.row (.inl i)).role.rate) = Fintype.card J * (28 : ℚ) := by
      change (∑ i : J, (B.row h i).role.rate) = _
      simp [B.row_prime,TicketRole.rate]
    change (∑ i : J, ((B.merge h A hd).row (.inl i)).role.rate) = _ at he
    rw [he,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat,
      mul_comm (Fintype.card J : ℝ),← add_assoc] at hw
    exact hw
  · intro b σ c T hs' hg
    exact L.retained h L.plain X (B.merge_safe h A hd hs') (hg.mono_right (hf b σ c))
  · intro b σ c j hj hg
    exact L.requested h (.inr j) L.plain X σ hj (fun hn' => hn j hn'.1)
      (hg.mono_right (hf b σ c))
  · exact fun K b σ c i hi => h₁ K b σ c ⟨_,hi⟩
  intro K b σ c i
  have hi : Sum.inl i ∈ L.primes := mem_filter.mpr ⟨mem_univ _,B.row_prime h i⟩
  rw [← B.row_contact h i]
  exact h₂ K b σ c _ hi

end PrimeBatch

end
end Tuza.ColorPlan

