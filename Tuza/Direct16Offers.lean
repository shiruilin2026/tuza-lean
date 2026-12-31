import Tuza.Direct16Events

/-! ## §16. Permission alternatives at a designated contact

The gate denotes our own obligation. An opposite permission of 39/72
therefore leaves a local gate of at most 33/72. We allow arbitrary
subsets of the 72 outcomes, and any further reductions of the gate. -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {e f g k r p q d t : Sym2 V} {u v x y z : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

namespace RegularIndex
open Tuza.Requests
open Draft14 (Coin)
variable {X : C.RegularIndex} {i : Fin (singleCount F)}
    (A : X.MultipleRow i) (K : C.BlockKit) (P : X.Plans)

namespace MultipleRow


open Credits (bit)
open Credits.Priority

variable {E H L M : Test16 V} {u₀ v₀ : ℚ}

/-- Two random tests are of the same type as the tests on the two
basic contacts of the long arm in the one-two case. -/
inductive Trial16 (T : Edges V) (f : Sym2 V) (E : Test16 V) : Prop
  | priority (p : Sym2 V) (hne : p ≠ f) (ht : ∀ w s, E w s → key w.1 p < key w.1 f)
  | subset (Q : Fin 72 → Prop) (hq : (𝔼 t, bit (Q t)) ≤ 11/24)
      (ht : ∀ w s, E w s → Q (s T))

namespace Trial16

theorem half (D : Trial16 T f E) : chance16 E ≤ 1/2 := by
  cases D with
  | priority p hne ht =>
    exact (monotone16 (H := compare16 f p) ht).trans (compare_price16 hne).le
  | subset Q hq ht =>
    apply (monotone16 (H := subset16 T Q) ht).trans
    rw [subset_mean16]
    linarith only [hq]

theorem one_subset (Q : Fin 72 → Prop) (hq : (𝔼 t, bit (Q t)) ≤ 11/24)
    (ht : ∀ w s, E w s → Q (s T)) (F : Trial16 R f H) (hne : T ≠ R) :
    jointPrice16 E H ≤ 243/16 := by
  have hp : chance16 (subset16 T Q) ≤ 11/24 := by rw [subset_mean16]; exact hq
  cases F with
  | priority p hn hR =>
    refine (joint_mono16 (L := subset16 T Q) (M := compare16 f p) ht hR).trans
      (subset_joint16 hp (compare_price16 hn).le (independent16 _ _ _ ?_))
    intro w s t _
    rfl
  | subset W hw hR =>
    refine (joint_mono16 (L := subset16 T Q) (M := subset16 R W) ht hR).trans
      (subset_joint16 hp ?_ (independent16 _ _ _ ?_))
    · rw [subset_mean16]
      linarith only [hw]
    intro w s t hh
    simp [subset16,hh R hne.symm]

theorem two (D : Trial16 T f E) (F : Trial16 R f H) (hne : T ≠ R) :
    jointPrice16 E H ≤ 31/2 := by
  cases D with
  | subset Q hq ht => exact (one_subset Q hq ht F hne).trans (by norm_num)
  | priority p hp ht =>
    cases F with
    | subset W hw hR =>
      rw [joint_swap16]
      exact (one_subset W hw hR (.priority p hp ht) hne.symm).trans (by norm_num)
    | priority q hq hR =>
      apply (joint_mono16 (L := compare16 f p) (M := compare16 f q) ht hR).trans
      rw [jointPrice16,compare_price16 hp,compare_price16 hq]
      linarith only [priority_joint16 hp hq]

end Trial16

def demand16 (T : Edges V) :=
  if T ∈ C.basicTriangles A.long then A.long else A.short

def paired16 (T : Edges V) := A.joint16 ∧ T ∈ C.basicTriangles A.long

theorem nine16 (T : Edges V) : 9 ≤ A.limit16 T := by
  unfold limit16
  split_ifs <;> norm_num

variable (gates : Head16 V) (debit : Edges V → ℚ)
inductive Offer16 (T : Edges V) : Prop
  | paid (cost : tariff16 debit X i T ≤ 5) (full : ∀ w s, ¬gates T w s)
  | test (cost : tariff16 debit X i T ≤ 0) (guarded : Trial16 T (A.demand16 T) (gates T))
  | single (hn : ¬A.paired16 T) (price : individual16 gates debit X i T ≤ A.limit16 T)

variable {A gates debit} {I : Finset (Edges V)}
namespace Offer16

theorem price (D : A.Offer16 gates debit T) :
    individual16 gates debit X i T ≤ A.limit16 T := by
  change tariff16 debit X i T + 18 * chance16 (gates T) ≤ _
  cases D with
  | paid hq hh =>
    rw [noGate16 hh]
    linarith only [hq,A.nine16 T]
  | test hq ht => linarith only [hq,ht.half,A.nine16 T]
  | single _ hp => exact hp

theorem restricted (D : A.Offer16 gates debit T) (hp : A.paired16 T) :
    individual16 gates debit X i T ≤ 9 ∧
      (individual16 gates debit X i T ≤ 5 ∨
        tariff16 debit X i T ≤ 0 ∧ Trial16 T A.long (gates T)) := by
  change tariff16 debit X i T + 18 * chance16 (gates T) ≤ 9 ∧
    (tariff16 debit X i T + 18 * chance16 (gates T) ≤ 5 ∨ _)
  cases D with
  | paid hq hh =>
    rw [noGate16 hh]
    exact ⟨by linarith only [hq],.inl (by linarith only [hq])⟩
  | test hq ht =>
    rw [demand16,ite_eq_left hp.2] at ht
    exact ⟨by linarith only [hq,ht.half],.inr ⟨hq,ht⟩⟩
  | single hn _ => exact (hn hp).elim

theorem pair (D : A.Offer16 gates debit T) (J : A.Offer16 gates debit R)
    (hp : A.paired16 T) (hq : A.paired16 R) (hn : T ≠ R) :
    together16 gates debit X i T R ≤ 31/2 := by
  have ht := D.restricted hp
  have hr := J.restricted hq
  have hh := nonnegative16 (fun w s => gates T w s ∧ gates R w s)
  unfold together16
  rcases ht.2 with ht'|⟨ht',T'⟩
  · linarith only [ht',hr.1,hh]
  rcases hr.2 with hr'|⟨hr',R'⟩
  · linarith only [hr',ht.1,hh]
  have hp := T'.two R' hn
  unfold jointPrice16 at hp
  change tariff16 debit X i T + 18 * chance16 (gates T) +
    (tariff16 debit X i R + 18 * chance16 (gates R)) - _ ≤ _
  linarith only [ht',hr',hp]

include h hi in
theorem terms (he₀ : A.eligible16) (hI : I ⊆ A.receive16) (D : ∀ T ∈ A.ask16, A.Offer16 gates debit T) :
    A.Terms16 gates debit I := by
  refine ⟨hI,fun T ht => (D T ht).price,?_⟩
  intro hj T R hn he
  have hl : ¬A.Linked := by change ¬2 ≤ A.x16; rw [hj.1]; decide
  have hh : ¬A.High := by change ¬3 ≤ A.y16; rw [hj.2]; decide
  have hsub : C.basicTriangles A.long ⊆ A.ask16 := by
    have hs : A.single16 := he₀ (A.two16 h hi hj.1.ge)
    unfold ask16
    rw [ite_eq_right hl,ite_eq_right hh]
    rw [ite_eq_left hs]
    exact subset_union_left
  have ht : T ∈ C.basicTriangles A.long := by rw [he]; simp
  have hr : R ∈ C.basicTriangles A.long := by rw [he]; simp
  exact (D T (hsub ht)).pair (D R (hsub hr)) ⟨hj,ht⟩ ⟨hj,hr⟩ hn

end Offer16


end MultipleRow
end RegularIndex

end
end Tuza.ColorPlan
