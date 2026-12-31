import Tuza.TeamEstimate
import Tuza.LateI
import Tuza.LateDPrime
import Tuza.LateClosed

/-! # Short lists paid without an external request or ticket (§§19,21) -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k l m r : Sym2 V} {a x y z u v w : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (K : C.BlockKit) {p q : ℚ}

/-- The statement permits a block draw even for a branch whose purchases
can in fact be chosen independently of the blocks. -/
def SelfPaid (K : C.BlockKit) (S : Finset (Sym2 V)) (p : ℝ) :=
  ∃ Y : C.MarkBuy, (markBill (C := C) Y : ℝ) ≤ p ∧
    ∀ b σ c T e k, C.Incidence S T e k → ¬C.Dispensable S T → ¬K.secured b σ c T →
      ¬Disjoint T (Y b σ c)

theorem scaled_independent (H : K.Scaled S (fun _ _ _ => False) p) (hp : p ≤ 86) :
    SelfPaid K S 86 := by
  obtain ⟨A,ha,hq⟩ := H
  refine ⟨fun b σ c => A b c σ,?_,?_⟩
  · change ((72 * _ + 44 * _ : ℚ) : ℝ) ≤ _
    exact_mod_cast hq.trans hp
  intro b σ c T e k I _ hn
  exact (ha b c σ T e k I hn).resolve_right (fun h => h.2)

inductive IndependentList (C : ColorPlan G F) (S : Finset (Sym2 V)) : Prop where
  | three {e f g r t : Sym2 V} {T : Finset (Sym2 V)} (A : C.TripleOne S e f g r t)
      (hf : C.fullTriangles f = C.basicTriangles f)
      (hg : C.fullTriangles g = C.basicTriangles g)
      (ht : T ∈ C.basicTriangles f) (hn : ¬SinglePartner F S T)
  | spoke {e f g r k : Sym2 V} {T : Finset (Sym2 V)} (D : C.ShortDuo S e f g r k) (hb : C.BaseKey g r)
      (he : C.fullTriangles e = C.basicTriangles e) (hs : C.BasicSpoke e T)
  | empty {e f g r k : Sym2 V} (D : C.ShortDuo S e f g r k) (hg : C.fullTriangles g = ∅)
      (ho : ∀ p ∈ S, ∀ a, ¬C.ExteriorOption p a)
  | common {e f g r : Sym2 V} (D : C.ShortDuo S e f g r r)
      (ho : ∀ p ∈ S, ∀ a, ¬C.ExteriorOption p a)

namespace RegularIndex
variable (X : C.RegularIndex) {i : Fin (singleCount F)}

theorem independent_site {q : ℝ} (A : X.CanPay {i} q) : SelfPaid K (X.entry i) q := by
  obtain ⟨Y,hY,hq⟩ := A
  refine ⟨fun b _ => Y b,?_,fun b σ c => hY K b σ c i (mem_singleton_self _)⟩
  simpa [markBill,Fintype.expect_eq_sum_div_card] using hq

include h hi in
theorem pay_independent (H : C.IndependentList (X.entry i)) : SelfPaid K (X.entry i) 86 := by
  cases H with
  | three A hf hg ht hn => exact X.independent_site K (X.class_I h A hf hg ht hn)
  | spoke D hb he hs =>
    exact X.independent_site K ((X.duo_spoke h D hb he hs).weaken (by norm_num))
  | empty D hg ho => exact scaled_independent K (D.zero_options h K hg ho) (by norm_num)
  | common D ho => exact scaled_independent K (D.closed_total h hi K ho) (by norm_num)

end RegularIndex
end
end Tuza.ColorPlan
