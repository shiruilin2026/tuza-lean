import Tuza.Direct19Withheld

/-! ## §§18–19. Common sheet before the three exceptional purchases.

A surviving nomination on a withheld base is returned with the index
of its unique sender. All other surviving obligations are identified
with the actual list of unpaired requests. -/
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


namespace Withheld
variable (A : R.Withheld)

def missing (b : Bool) (c : V → Bool) (T : Edges V) :=
  ∃ i : A.senders, ∃ j, T = (R.A.row j).contact ∧
    (R.A.row j).book = A.book i ∧ (R.A.row j).required b c

structure Basis (hi : C.DistinctInputs) (U W : C.MarkBuy) : Prop where
  kept : ∀ b σ c T, R.A.safe (R.A.guard18 h hi) U b σ c T → ¬Disjoint T (W b σ c)
  missed : ∀ b σ c (K : C.BlockKit) T, ¬ K.secured b σ c T → Disjoint T (W b σ c) →
    A.missing b c T ∨ ¬ R.handled hi U b σ c T ∧ (∀ i, ¬ (P i).Due T b c) ∧
      ∀ j p q, C.Incidence (B.single j) T p q → j ∈ B.singlesLeft ∧ T = B.request j

set_option maxHeartbeats 1500000 in
theorem open_sheet (hi : C.DistinctInputs) {x : C.MarkTally} {d : ℕ} {n : ℝ}
    (ho : ∀ j, B.single j ∉ E)
    (hs : ∀ i j, ((P i).request j).role = .both → ((P i).request j).local18 U)
    (hx : C.MarkBound U x d n) :
    ∃ (W : C.MarkBuy) (u : C.MarkTally),
      C.MarkBound W u (max d 21)
        (n + Fintype.card J + C.release.card + R.assembly.terms) ∧
      C.tallyWeight u + ((∑ j ∈ B.singlesLeft, R.tariff j : ℚ) : ℝ) +
        38 * A.senders.card ≤
        C.tallyWeight x + 14 * C.release.card + 86 * Fintype.card J +
          ((∑ i, (P i).fee : ℚ) : ℝ) ∧
      A.Basis hi U W := by
  obtain ⟨Z,z,hZ,hz,hB⟩ := R.prepayments hi ho
  let H : C.MarkBuy := fun b σ c => U b σ c ∪ Z b σ c
  have hs' := R.local_guard (Y := H) (fun _ _ => subset_union_left) hs
  let D := R.A.guard18 h hi
  obtain ⟨L,hL⟩ := R.assembly.grouped D h
  have hb := A.bound D (hx.union hZ) (R.A.ready_guard18 h hi hs')
  let W : C.MarkBuy := fun b σ c => A.finish D H b σ c ∪ L.edges b σ c
  refine ⟨W,_,(hb.union L.bound).relax (by omega) ?_,?_,?_,?_⟩
  · have he : A.other.card + A.senders.card = C.release.card := by
      rw [other,←A.count,card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_coe]
    have h' : (A.other.card : ℝ) + A.senders.card = C.release.card := by exact_mod_cast he
    linarith only [h',Nat.cast_le (α := ℝ) |>.mpr hL.terms,Nat.cast_nonneg (α := ℝ) A.senders.card]
  · rw [C.tally_add,C.tally_add,C.tally_add,A.mean]
    have hc := (Rat.cast_le (K := ℝ)).mpr (A.cap D)
    have hq := (Rat.cast_le (K := ℝ)).mpr hL.price
    unfold Draft22.input18 at hz
    simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast] at hc hq
    linarith only [hc,hq,L.paid,hz]
  · intro b σ c T ht hd
    apply A.survives D (U := H) _ (hd.mono_right subset_union_left)
    cases b
    · exact fun hd => ht (hd.mono_right subset_union_left)
    obtain ⟨e,he,hx',hf⟩ := ht
    exact ⟨e,he,mem_union_left _ hx',hf⟩
  intro b σ c K T hn hd
  by_cases ha : A.missing b c T
  · exact .inl ha
  have hm : ¬R.handled hi H b σ c T := by
    rintro (ht|⟨j,rfl,hj⟩|⟨i,rfl⟩)
    · exact A.survives D ht (hd.mono_right subset_union_left)
    · by_cases hw : (R.A.row j).book ∈ A.canceled
      · obtain ⟨i,_,he⟩ := mem_image.mp hw
        exact ha ⟨i,j,rfl,he.symm,hj⟩
      exact A.row D hL j (mem_sdiff.mpr ⟨mem_univ _,hw⟩) hj hd
    exact hL.request K b σ c i hn (hd.mono_right subset_union_right)
  refine .inr ⟨fun ht => hm (R.handled_mono hi ht subset_union_left),?_,?_⟩
  · rintro i ⟨j,rfl,hj⟩
    apply hm
    refine .inr (.inl ⟨.inr ⟨i,j⟩,?_⟩)
    rw [R.other]
    exact ⟨rfl,hj⟩
  intro j p q I
  exact (hB K b σ c j T p q I hn).resolve_left
    (fun ht => hm (R.handled_mono hi ht subset_union_right))

end Withheld
end Setup
end
end Tuza.ColorPlan.Draft19.Batch
