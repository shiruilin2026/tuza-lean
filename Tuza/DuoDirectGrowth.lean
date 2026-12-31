import Tuza.DuoSplit

/-! # Direct cost for distinct old reds with a nonempty third list -/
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
open Credits (bit)
open scoped Classical
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans)
  (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

include h

theorem duo_changed_direct {z : ℚ} {n m : ℕ} (A : C.ShortDuo (X.entry i) e f g r s)
    (H : K.HomeCost (X.entry i) z) (hg : (C.fullTriangles g).card ≤ n)
    (he : (C.fullTriangles e).card ≤ m) (hf : C.exteriorBases f = ∅)
    (hp : 72 * rate m + z + n * (27/4) + 18 ≤ 361/4) : X.MarkClaim K P D L i (361/4) := by
  obtain ⟨q,Q⟩ := A.second.basic.primary
  obtain ⟨Z,hl,hz,hc⟩ := duo_purchase h.feasible A.single A.left (Subset.refl (C.fullTriangles e))
  have hz' := hz.trans (mul_le_mul_of_nonneg_left (duo_rate he) (by norm_num : (0:ℚ) ≤ 72))
  have hh : K.DuoPlan (X.entry i) (halfRequest {f,q,s}) (55/4) := by
    refine BlockKit.DuoPlan.lights h.feasible A.single H (A.gap_lights h hg) Z hl hz' ?_
      (by linarith only [hp])
    intro σ c T t k I _ hn hh
    have ht := I.2.2.1
    rw [A.different_face h,mem_insert,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact False.elim (hc K σ c T I.full hn hh)
    · exact .inr ⟨rfl,A.duo_right h.feasible I hn Q (by rw [hf,card_empty])⟩
    exact .inl (A.duo_gap h.feasible I hn)
  exact X.duo_finish_at K P D L hh (X.duo_any_full h K P D L Q.basic A.right) (by norm_num)

include hi

theorem duo_different_direct (A : C.ShortDuo (X.entry i) e f g r s)
    (H : C.BaseKey g r) (hn : ¬C.IndependentList (X.entry i)) :
    X.MarkClaim K P D L i 92 := by
  rcases A.oriented_cases h hi K H with ⟨J,_⟩ | ⟨k,Q,hf,he,_⟩ | ⟨he,hg,hsp|pr⟩
  · have hd := A.no_same h H
    have he := (A.both_third h hi hd H J).1
    have hf := (A.swap.both_third h hi hd.symm J H).1
    refine X.duo_claim_mono K P D L ?_ (show (361:ℝ)/4 ≤ 92 by norm_num)
    exact X.duo_changed_direct h K P D L A (A.two_ends h hi K H J).home_at
      (A.third_lists h hd).2.2 (m := 1) (by rw [he,A.count_first])
      (no_exterior_full h A.single A.right hf) (by decide +kernel)
  · have hf' : C.exteriorBases f = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun T hT => notMem_empty _ (hf ▸ (mem_exteriorBases.mp hT).1)
    refine X.duo_claim_mono K P D L ?_ (show (361:ℝ)/4 ≤ 92 by norm_num)
    exact X.duo_changed_direct h K P D L A (A.block_tail h hi K H Q)
      (A.unique_third h hi H Q).2 he hf' (by decide +kernel)
  · obtain ⟨T,B⟩ := hsp
    exact False.elim (hn (.spoke A H he B))
  have M : C.DuoPrime (X.entry i) := ⟨_,_,_,_,_,A,H,he,hg,pr⟩
  obtain ⟨T,E,R⟩ := M.light h hi K
  obtain ⟨d,hd,ht,_⟩ := E.basic
  exact X.duo_finish_at K P D L R (X.duo_any_full h K P D L ht hd)
    (by norm_num [Offer.price,Offer.units])

end RegularIndex
end
end Tuza.ColorPlan
