import Tuza.DuoThinSame

/-! # Two light tickets and one guarded basic contact -/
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

include h hi

theorem duo_two_common (A : C.ShortDuo (X.entry i) e f g r r)
    (H : C.ExteriorOption g k)
    (he : (C.exteriorOptions e).card = 1) (hg : (C.exteriorOptions g).card = 1) :
    X.MarkClaim K P D L i 86 := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (C.exteriorOptions e).card by omega)
  have B := (mem_exteriorOptions.mp ha).2
  obtain ⟨q,E⟩ := A.second.basic.primary
  obtain ⟨hl,hr,_⟩ := A.extra_length h hi H B (by omega)
  have hs : C.OnlySingles (X.entry i) e := fun _ ht => A.basic_common h H ht
  have hh := (all_lights A.single A.left (hs.free h.feasible A.single A.left)).union
    (all_lights A.single A.third A.gap_free)
  obtain ⟨R,_,hR,hq,hc⟩ := TicketSite.light_receipt h.feasible A.single hh.1
  obtain ⟨W,hW,hw⟩ := (K.by_length h.feasible A.single A.left hr).union
    (K.by_length h.feasible A.single A.third hl)
  obtain ⟨Z,_,hz,hZ⟩ := duo_purchase h.feasible A.single A.left (C.basic_sub_full _)
  let M : C.MarkBuy := fun b σ c => if b then Z c else W c σ
  have hM : markBill (C := C) M + R.fee + 18 ≤ 86 := by
    have hc' := hh.2
    rw [he,hg,Nat.cast_one] at hc'
    rw [A.count_first,show 72 * rate 1 = 18 by decide +kernel] at hz
    rw [show Credits.halfPow 3 = 1/8 by decide +kernel,show Credits.halfPow 2 = 1/4 by decide +kernel] at hw
    simp only [M,markBill,↓reduceIte,Bool.false_eq_true,Fintype.expect_const]
    linarith only [hc',hq,hz,hw]
  rw [←show ((86 : ℚ) : ℝ) = 86 by norm_num]
  refine X.claim_one_basic h hi K P D L E A.right (A.swap.basic_common h H E.basic) R hR M hM ?_ ?_
  · intro b σ c T d t I _ hn hu
    have hd := I.2.2.1
    rw [A.different_face h,mem_insert,mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl
    · cases b
      · exact False.elim (hW c σ T d t I (.inl rfl) hn hu)
      rcases (I.at_outer h.feasible hn).1 with ht|ht
      · exact False.elim (hZ K σ c T (I.basic ht) hn hu)
      exact .inl (hc K σ c T (mem_union_left _ (I.option ht)) hn)
    · exact .inr (E.singleton A.swap.count_first ((A.fixed_second h hi H B) ▸ I.full))
    cases b
    · exact False.elim (hW c σ T d t I (.inr rfl) hn hu)
    exact .inl (hc K σ c T (mem_union_right _ (A.duo_gap h.feasible I hn)) hn)
  intro d t I hd j J
  have hu := X.basic_guarded h (i := i) rfl A.right
    (fun _ _ _ W ht => A.swap.guard_first h hi W ht H (.inr (.inr he.ge)))
  have hn := hu _ E.basic I hd (X.duo_opposite_basic h I J).2
  simp [Near] at hn

end RegularIndex
end
end Tuza.ColorPlan
