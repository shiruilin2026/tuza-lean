import Tuza.Late21Partition

/-! # One base budget for §§20 and 21

The light nominations from a weak batch and the late nominations from
a disjoint collection of G/Z sites can coexist at the same base. The
corrections include the register on tails too. The price counts a base
only once, and the local tally uses at most one term per released base. -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open Tuza.Requests (act buy mem_buy Gpayment Gsecond twoRed)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {e f g r t k l p q : Sym2 V}
    {a x y u v w z : V} {K : C.BlockKit} {b : Bool} {c : V → Bool} {σ : C.B → Fin 3}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


namespace LatePair
variable {E U : Finset (Edges V)} {q n : ℝ}

def RequestAccount (C : ColorPlan G F) (E U : Finset (Edges V)) (q n : ℝ) : Prop :=
  ∃ (P : ∀ i : E, C.TicketSite i.val) (Y : C.MarkBuy) (u : C.MarkTally),
    (∀ i j, ((P i).request j).role = .late ∧ ((P i).request j).paired = false) ∧
    C.MarkBound Y u 8 n ∧
    C.tallyWeight u + (∑ i, (P i).fee : ℚ) ≤ q ∧
    ∀ (K : C.BlockKit) b σ c (i : E) T f k, C.Incidence i.val T f k →
      ¬ K.secured b σ c T → Disjoint T (Y b σ c) → (P i).Due T b c ∨ T ∈ U

theorem Account.closed (W : Account C E) :
    RequestAccount C E ∅ (86 * E.card) (3/2 * E.card) := by
  obtain ⟨P,Y,u,hP,hY,hu,hc⟩ := W
  exact ⟨P,Y,u,hP,hY,hu,fun K b σ c i T f k I hn hd => .inl (hc K b σ c i T f k I hn hd)⟩

include h

theorem unpaired_outlay {J : Type*} [Fintype J] (A : C.TicketSheet J) (H : A.Unpaired) :
    (A.register h.feasible A.plain).outlay ≤ (A.register h.feasible A.plain).netCost := by
  let X : C.MarkBuy := fun _ _ _ => ∅
  let Y := A.finish h A.plain X
  let R := A.register h.feasible A.plain
  have hh := A.net_bound h A.plain X H.separate (H.ready X)
  rw [show markBill (C := C) X = 0 by simp [markBill,X],zero_add] at hh
  refine le_trans ?_ hh
  have hc (b : Bool) : (𝔼 c, ((R.edges b c).card : ℚ)) ≤
      𝔼 c, 𝔼 σ, ((Y b σ c).card : ℚ) := by
    refine expect_le_expect fun c _ => ?_
    rw [← Fintype.expect_const (ι := C.B → Fin 3) ((R.edges b c).card : ℚ)]
    exact expect_le_expect fun σ _ => by exact_mod_cast card_le_card (A.keeps h A.plain X b σ c)
  exact add_le_add (mul_le_mul_of_nonneg_left (hc true) (by norm_num))
    (mul_le_mul_of_nonneg_left (hc false) (by norm_num))

theorem RequestAccount.with_batch (W : RequestAccount C E U q n)
    (B : WeakBatch K) (hd : Disjoint E B.sites) :
    ∃ (Y : Order V → C.MarkBuy) (u : Order V → C.MarkTally),
      (∀ π, C.MarkBound (Y π) (u π) 19 (packingNumber G + n)) ∧
      (𝔼 π, C.tallyWeight (u π)) ≤ (∑ i, (B.price i : ℝ)) + 14 * C.release.card + q ∧
      (∀ π b σ c, ∀ S ∈ E, ∀ T f k, C.Incidence S T f k → ¬K.secured b σ c T →
        Disjoint T (Y π b σ c) → T ∈ U) ∧
      (∀ π σ c (i : B.sites) T f k, C.Incidence i.val T f k →
        (f = B.edge i → C.BasicKey f k → B.duty i π T k) → ¬K.secured true σ c T →
        ¬Disjoint T (Y π true σ c)) ∧
      ∀ π σ c, B.tails c σ ⊆ Y π false σ c := by
  obtain ⟨P,D,v,hP,hD,hv,hcov⟩ := W
  obtain ⟨A,_,hr,hl⟩ := B.with_sites h.feasible P hd
  have H : A.Unpaired := by
    constructor
    · rintro (i|j)
      · rw [hr,TicketSite.row,(hP i.1 i.2).1]; simp
      simp [(hl j).2]
    rintro (i|j)
    · rw [hr]; exact fun _ => (hP i.1 i.2).2
    simp [(hl j).2]
  let R := A.register h.feasible A.plain
  have hL : ∀ T ∈ B.lights, R.HasLight T := by
    intro T hT
    let i : B.lights := ⟨T,hT⟩
    change R.HasLight i.val
    rw [← (hl i).1]
    exact A.light (.inr i) h.feasible A.plain (hl i).2
  let Z : Order V → C.MarkBuy := fun π b σ c => B.own π b σ c ∪ R.edges b c
  have hz (π) : C.MarkBound (Z π) (fun b σ c => (Z π b σ c).card) 19 (packingNumber G) :=
    ⟨fun _ _ _ => le_rfl,fun _ => B.heads_with_register h R π⟩
  refine ⟨_,_,fun π => (hz π).union hD,?_,?_,?_,fun _ _ _ =>
    subset_union_left.trans subset_union_left⟩
  · have hh := B.net_receipt h A A.plain hl
    rw [H.zero h.feasible,add_zero] at hh
    simp_rw [hr] at hh
    rw [TicketSite.charge] at hh
    have hc : (𝔼 π, markBill (C := C) (Z π)) ≤
        (∑ i, B.price i) + 14 * C.release.card + (∑ i, (P i).fee : ℚ) := by
      have ht (π) : markBill (C := C) (Z π) ≤ markBill (C := C) (B.own π) + R.outlay := by
        have he : markBill (C := C) (fun b _ => R.edges b) = R.outlay :=
          by simp [markBill,Register.outlay]
        rw [← he]
        exact MarkBuy.union_bound _ _
      have hp := expect_le_expect (s := univ) fun π _ => ht π
      rw [expect_add_distrib,B.own_mean,Fintype.expect_const] at hp
      refine hp.trans ((add_le_add le_rfl (unpaired_outlay h A H)).trans ?_)
      exact (le_add_of_nonneg_right R.allowance_nonneg).trans hh
    have hw := (Rat.cast_le (K := ℝ)).mpr hc
    simp only [C.tally_add,C.tally_exact,expect_add_distrib,Fintype.expect_const]
    simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_sum,
      Fintype.expect_eq_sum_div_card,Rat.cast_div] at hw hv ⊢
    linarith only [hw,hv]
  · intro π b σ c S hs T f k I hn hx
    obtain ⟨ha,hb⟩ := disjoint_union_right.mp hx
    rcases hcov K b σ c ⟨S,hs⟩ T f k I hn hb with ⟨j,rfl,hj⟩|hu
    · let i : TicketSite.Slots P := ⟨⟨S,hs⟩,j⟩
      have hit := A.hits (.inl i) h.feasible A.plain (coin := b) (c := c)
        (by rw [hr]; exact hj) (H.none_alone h.feasible _)
      rw [hr] at hit
      exact (hit (ha.mono_right subset_union_right)).elim
    exact hu
  intro π σ c i T f k I hh hn hx
  exact B.head_hit π c σ R hL h.feasible i I hh hn (hx.mono_right subset_union_left)

end LatePair
end
end Tuza.ColorPlan
