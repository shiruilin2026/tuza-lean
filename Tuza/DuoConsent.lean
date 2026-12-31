import Tuza.DuoRestricted
import Tuza.ShortConsent

/-! # Using both branches for one short contact with a light ticket -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


namespace RegularIndex
open Tuza.Requests
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V)
include h hi

theorem claim_one_basic (B : C.Primary e p r) (he : e ∈ X.entry i)
    (hp : SinglePartner F (X.entry i) {e,p,r}) (R : C.TicketSite (X.entry i))
    (hR : R.DuoRoles) (A : C.MarkBuy) {q : ℚ} (hq : markBill (C := C) A + R.fee + 18 ≤ q)
    (hA : ∀ b σ c T a k, C.Incidence (X.entry i) T a k → ¬ C.Dispensable (X.entry i) T →
      ¬K.secured b σ c T → Disjoint T (A b σ c) → R.Due T b c ∨ T = {e,p,r})
    (hr : ∀ ⦃a k⦄, C.Incidence (X.entry i) {e,p,r} a k → ¬ C.Dispensable (X.entry i) {e,p,r} →
      ∀ ⦃j⦄, X.BasicOpposite i {e,p,r} j → X.entry j ∈ C.scarceSites) :
    X.MarkClaim K P D L i q := by
  obtain ⟨Q,Y,hq',hY⟩ := X.basic_order h hi P D B he
  let W (s : Draw (ContactIndex V)) : C.MarkBuy := fun b σ c => A b σ c ∪ Y b s c
  refine ⟨R,fun _ => Q,fun _ => W,?_,?_,hR.safe⟩
  · have hu := expect_le_expect (s := univ) fun s _ =>
      MarkBuy.union_bound (C := C) A (fun b _ c => Y b s c)
    rw [expect_add_distrib,Fintype.expect_const,mark_splits (C := C)] at hu
    have hu' := (Rat.cast_le (K := ℝ)).mpr hu
    have hh := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at hu' hh
    rw [Fintype.expect_const]
    unfold W
    linarith only [hu',hh,hq']
  intro w b σ c s T a k I hd hu hh
  rcases hA b σ c T a k I hd hu (hh.mono_right subset_union_left) with H|rfl
  · exact .inr (.inl H)
  have hy := hY K b σ c s hu (hh.mono_right subset_union_right)
  rcases X.outer_obligation h D L (w := w) I hp (.inl hy) with ⟨rfl,j,J⟩|H
  · exact .inl ⟨rfl,⟨_,hr I hd J⟩,J.2.2.2⟩
  exact .inr (.inr H)

theorem duo_short_prime (A : C.ShortDuo (X.entry i) e f g r s)
    (H : C.BaseKey g r) (he : C.fullTriangles e = C.basicTriangles e)
    (hg : (C.fullTriangles g).card ≤ 1) (W : C.CommonContact (X.entry i) T e p r)
    (hr : ∀ ⦃a k⦄, C.Incidence (X.entry i) {e,p,r} a k → ¬ C.Dispensable (X.entry i) {e,p,r} →
      ∀ ⦃j⦄, X.BasicOpposite i {e,p,r} j → X.entry j ∈ C.scarceSites) :
    X.MarkClaim K P D L i (339/4) := by
  have B : C.Primary e p r :=
    ⟨W.triad,C.single_nonbase h.feasible W.second W.right,A.first.basic.1⟩
  have hp : SinglePartner F (X.entry i) {e,p,r} :=
    ⟨_,W.second,W.ne.symm,not_disjoint_iff.mpr ⟨_,by simp,W.right⟩⟩
  obtain ⟨Z,_,hz,hc⟩ := A.swap.duo_head h.feasible
  have hcost : 72 * (𝔼 c, ((Z c).card : ℚ)) ≤ 27 := by
    have hh := duo_rate (Nat.add_le_add_left (A.prime_limit h hi H) 1)
    have hb : 72 * rate (1+1) = 27 := by decide +kernel
    exact hz.trans ((mul_le_mul_of_nonneg_left hh (by norm_num)).trans hb.le)
  have hf := K.one_demand (S := X.entry i) (h.feasible.occupied_edges
    (IsFeasible.single_sub A.single A.right))
  obtain ⟨Y,hy,hY⟩ := hf.union (K.by_length h.feasible A.single A.third hg)
  have G' := A.gap_lights h hg
  obtain ⟨R,_,hR,hq,hd⟩ := TicketSite.light_receipt h.feasible A.single G'.1
  let M : C.MarkBuy := fun b σ c => if b then Z c else Y c σ
  have hh : X.MarkClaim K P D L i (((339/4 : ℚ)) : ℝ) := by
    refine X.claim_one_basic h hi K P D L B A.left hp R hR M ?_ ?_ hr
    · have ht : Credits.halfPow 1 = 1/2 := by decide +kernel
      rw [ht] at hY
      simp only [M,markBill,↓reduceIte,Bool.false_eq_true,Fintype.expect_const]
      have hs := G'.2
      rw [Nat.cast_one] at hs
      linarith only [hcost,hY,hq,hs]
    intro b σ c U a k I _ hn hs
    have ha := I.2.2.1
    rw [A.different_face h,mem_insert,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact .inr (B.singleton A.count_first (he ▸ I.full))
    · cases b
      · exact False.elim (hy c σ U a k I (.inl rfl) hn hs)
      exact False.elim (hc K σ c U k I hn hs)
    cases b
    · exact False.elim (hy c σ U a k I (.inr rfl) hn hs)
    exact .inl (hd K σ c U (A.duo_gap h.feasible I hn) hn)
  push_cast at hh
  exact hh

theorem duo_prime_claim (A : C.DuoPrime (X.entry i)) (hr : X.ScarceOpposite i) :
    X.MarkClaim K P D L i 86 := by
  obtain ⟨_,_,_,_,_,A,H,he,hg,_,_,W,_⟩ := A
  obtain ⟨R,Q,B,hq,hB,hR⟩ := X.duo_short_prime h hi K P D L A H he hg W
    (fun _ _ I hd _ J => hr I hd J)
  exact ⟨R,Q,B,hq.trans (by norm_num),hB,hR⟩

end RegularIndex
end
end Tuza.ColorPlan
