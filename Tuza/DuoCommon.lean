import Tuza.DuoFour

/-! # Simultaneous full designations with all common option tickets -/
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


namespace ShortDuo
variable (A : C.ShortDuo S e f g r r) (H : C.ExteriorOption g k) (B : C.BaseKey e a)
  (K : C.BlockKit)
include h hi A H B

theorem surplus_tail :
    K.TailBudget S (fun p t _ => p = g ∨ p = e ∧ t ≠ r)
      (58 - ((C.exteriorOptions e).card + ((C.exteriorOptions g).card : ℚ)) * (27/4)) := by
  let n := (C.exteriorOptions e).card + (C.exteriorOptions g).card
  rw [← Nat.cast_add]
  by_cases h₄ : 4 ≤ n
  · obtain ⟨_,_,he,hg⟩ := A.limits h hi H B
    have hn : n = 4 := by unfold n at *; omega
    apply (A.restrictions_four h hi K H B h₄).mono (fun _ _ _ _ hh => hh)
    rw [show (C.exteriorOptions e).card + (C.exteriorOptions g).card = 4 from hn]
    norm_num
  by_cases h₃ : 3 ≤ n
  · have hn : n = 3 := by omega
    obtain ⟨hg,he,_⟩ := A.extra_length h hi H B (by omega : 2 ≤ n)
    have hh := (K.by_length h.feasible A.single A.third hg).union
      (K.by_length h.feasible A.single A.left he)
    apply hh.mono (fun _ _ _ _ ha => ha.imp_right And.left)
    rw [show (C.exteriorOptions e).card + (C.exteriorOptions g).card = 3 from hn]
    decide +kernel
  have hn : (n : ℚ) ≤ 2 := by exact_mod_cast (show n ≤ 2 by omega)
  have hh := (K.one_demand (S := S) (h.feasible.occupied_edges (IsFeasible.single_sub
    A.single A.third))).union (K.one_demand (h.feasible.occupied_edges (IsFeasible.single_sub
      A.single A.left)))
  apply hh.mono (fun _ _ _ _ ha => ha.imp_right And.left)
  unfold n at hn
  linarith only [hn]

end ShortDuo

namespace RegularIndex
open Tuza.Requests
open Credits (bit)
open scoped Classical
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans)
  (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

include h hi

theorem duo_match (A : C.PayTogether T R r) (hT : SinglePartner F (X.entry i) T)
    (hR : SinglePartner F (X.entry i) R) (ht : OpenTriad G F T) (hr : OpenTriad G F R)
    (H : X.ScarceOpposite i) (M : C.MarkBuy) (Y : C.TicketSite (X.entry i))
    (hy : Y.DuoRoles) (hm : markBill (C := C) M + Y.fee ≤ 58)
    (hc : ∀ b σ c W a k, C.Incidence (X.entry i) W a k → ¬K.secured b σ c W →
      Disjoint W (M b σ c) → Y.Due W b c ∨ W = T ∨ W = R) :
    X.MarkClaim K P D L i 86 := by
  obtain ⟨E,F',B⟩ := A
  obtain ⟨Q,hQ,hT',hR'⟩ := X.route_pair h hi P i T R true true
  let G' := X.outerConsent D i Q
  let Z := cancelPair (G' T) (G' R) E F' r
  let U (s : Draw (ContactIndex V)) : C.MarkBuy := fun b σ c => M b σ c ∪ Z b s c
  refine ⟨Y,fun _ => Q,fun _ => U,?_,?_,hy.safe⟩
  · have hz : 58 + Tuza.Requests.bill Z + X.designationFee i T true +
        X.designationFee i R true ≤ 86 := by
      unfold Z G'
      rw [X.outer_full D Q ht (fun b => hT' b (.inl rfl)),
        X.outer_full D Q hr (fun b => hR' b (.inl rfl)),← X.outer_fee D,← X.outer_fee D]
      exact B.rates.ordinary _ _ _ _ B.distinct _
    have hu := expect_le_expect (s := univ) fun s _ =>
      MarkBuy.union_bound (C := C) M (fun b _ c => Z b s c)
    rw [expect_add_distrib,Fintype.expect_const,mark_splits (C := C)] at hu
    have hu' := (Rat.cast_le (K := ℝ)).mpr hu
    have hz' := (Rat.cast_le (K := ℝ)).mpr hz
    have hm' := (Rat.cast_le (K := ℝ)).mpr hm
    push_cast at hu' hz' hm' hQ
    rw [Fintype.expect_const]
    unfold U
    linarith only [hu',hz',hm',hQ]
  intro w b σ c s W a k I hd hn hh
  obtain ⟨hM,hZ⟩ := disjoint_union_right.mp hh
  have hB := B.protects (G' T) (G' R) K b σ c s
  rcases hc b σ c W a k I hn hM with H'|rfl|rfl
  · exact .inr (.inl H')
  · rcases X.outer_obligation h D L (Q := Q) (w := w) (s := s) I hT (.inl (hB.1 hn hZ))
      with ⟨rfl,j,J⟩|H'
    · exact .inl ⟨rfl,⟨_,H I hd J⟩,J.2.2.2⟩
    exact .inr (.inr H')
  rcases X.outer_obligation h D L (Q := Q) (w := w) (s := s) I hR (.inl (hB.2 hn hZ))
    with ⟨rfl,j,J⟩|H'
  · exact .inl ⟨rfl,⟨_,H I hd J⟩,J.2.2.2⟩
  exact .inr (.inr H')

end RegularIndex
end
end Tuza.ColorPlan
