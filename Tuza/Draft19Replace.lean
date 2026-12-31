import Tuza.Draft19Survive

/-! ## Joint accounting for ordinary §18 and restricted §19 payments

The old account includes neither of the payments canceled at a sole C
request. Its safe purchases at the light user remain available throughout.
The cost of the replacement after removing 38 per base is at most 93.5,
4.5 less for a coincident tip. This is below 86 + 10.75. -/
namespace Tuza.ColorPlan.Draft19.Batch
open Finset Sym2 FullCut RegularIndex
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J] {B : Batch C J} {h : IsOptimal (triangles G) F}
    {E : Finset (Edges V)} {P : ∀ i : E, C.TicketSite i.val}
    {T S : Edges V} {p q r : Sym2 V}
namespace Setup
variable {R : B.Setup h P} {X : C.RegularIndex} {K : C.BlockKit}
    {hi : C.DistinctInputs} {Y : C.ScarceTable}
    {Q : C.scarceSites → Finset (Sym2 V)} {U : C.MarkBuy}

namespace Affected
variable (A : R.Affected Y Q)

set_option maxHeartbeats 1200000 in
theorem replacements {x : C.MarkTally} {d : ℕ} {n : ℝ} (ho : ∀ j, B.single j ∉ E)
    (hh : R.lightHeads X K hi Y Q U)
    (hs : ∀ j, (R.A.row j).role = .both → (R.A.row j).local18 U)
    (hx : C.MarkBound U x d n) :
    ∃ (W : C.MarkBuy) (u : C.MarkTally),
      C.MarkBound W u (max d 21)
        (n + C.release.card + R.assembly.terms + A.senders.card) ∧
      C.tallyWeight u + 9/2 * A.coincident.card ≤ C.tallyWeight x +
        14 * C.release.card + Draft22.input18 R.assembly + 187/2 * A.senders.card ∧
      (∀ i, A.protectedAt W i) ∧
      ∀ b σ c (K : C.BlockKit) T, ¬ K.secured b σ c T →
        R.handled hi U b σ c T → ¬Disjoint T (W b σ c) := by
  let D := R.A.guard18 h hi
  obtain ⟨L,hL⟩ := R.assembly.grouped D h
  have hb := A.bound D hx (R.A.ready_guard18 h hi hs)
  let V₀ : C.MarkBuy := fun b σ c => A.finish D U b σ c ∪ L.edges b σ c
  have hk : ∀ σ c T, R.A.safe D U true σ c T → ¬Disjoint T (V₀ true σ c) :=
    fun _ _ _ hs hd => A.survives D hs (hd.mono_right subset_union_left)
  obtain ⟨W,u,hW,hu,hp⟩ := A.swapped ho hh hk
  have he : A.other.card + A.senders.card = C.release.card := by
    rw [other,←A.count,card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_coe]
  refine ⟨fun b σ c => V₀ b σ c ∪ W b σ c,_,((hb.union L.bound).union hW).relax
    (by omega) ?_,?_,hp,?_⟩
  · have h' : (A.other.card : ℝ) + A.senders.card = C.release.card := by exact_mod_cast he
    linarith only [h',Nat.cast_le (α := ℝ) |>.mpr hL.terms]
  · rw [C.tally_add,C.tally_add,C.tally_add,A.mean]
    have hc := (Rat.cast_le (K := ℝ)).mpr (A.cap D)
    have hq := (Rat.cast_le (K := ℝ)).mpr hL.price
    unfold Draft22.input18
    simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast] at hc hq
    linarith only [hc,hq,L.paid,hu]
  intro b σ c K T hn hm hd
  have hd' := (disjoint_union_right.mp hd).1
  rcases hm with hs|⟨j,rfl,hj⟩|⟨i,rfl⟩
  · exact A.survives D hs (hd'.mono_right subset_union_left)
  · by_cases hm : (R.A.row j).book ∈ A.canceled
    · obtain ⟨i,_,he⟩ := mem_image.mp hm
      exact (A.service hp i K b σ c).1 j he.symm hj hn hd
    exact A.row D hL j (mem_sdiff.mpr ⟨mem_univ _,hm⟩) hj hd'
  exact hL.request K b σ c i hn (hd'.mono_right subset_union_right)

end Affected

end Setup
end
end Tuza.ColorPlan.Draft19.Batch
