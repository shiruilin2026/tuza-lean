import Tuza.DuoMarkStop

/-! # Full payment at common old colors and a growing third list -/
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

theorem duo_shared_claim (A : C.ShortDuo (X.entry i) e f g r r)
    (H : C.ExteriorOption g k) (B : C.BaseKey e a) (hr : X.ScarceOpposite i) :
    X.MarkClaim K P D L i 86 := by
  obtain ⟨p,E⟩ := A.first.basic.primary
  obtain ⟨q,F'⟩ := A.second.basic.primary
  have hs : C.OnlySingles (X.entry i) e := fun _ ht => A.basic_common h H ht
  have hl := (all_lights A.single A.left (hs.free h.feasible A.single A.left)).union
    (all_lights A.single A.third A.gap_free)
  obtain ⟨Y,_,hy,hY,hc⟩ := TicketSite.light_receipt h.feasible A.single hl.1
  obtain ⟨W,hW,hz⟩ := A.surplus_tail h hi H B K
  let M : C.MarkBuy := fun b σ c => if b then ∅ else W c σ
  refine X.duo_match h hi K P D L ⟨_,_,E.payment h F' A.single A.left A.right A.ef⟩
    (hs _ E.basic) (A.swap.basic_common h H F'.basic)
    E.open_triad F'.open_triad hr M Y hy ?_ ?_
  · simp only [M,markBill,↓reduceIte,Bool.false_eq_true,card_empty,Nat.cast_zero,
      Fintype.expect_const,mul_zero,zero_add]
    linarith only [hY,hz,hl.2]
  intro b σ c T d t I hn hu
  have hd := I.2.2.1
  rw [A.different_face h,mem_insert,mem_insert,mem_singleton] at hd
  rcases hd with rfl|rfl|rfl
  · cases b
    · by_cases he : t = r
      · subst t
        exact .inr (.inl (I.at_given E.outer E.triangle))
      exact False.elim (hW c σ T d t I (.inr ⟨rfl,he⟩) hn hu)
    rcases A.duo_old h.feasible I hn E with he|ht
    · exact .inr (.inl he)
    exact .inl (hc K σ c T (mem_union_left _ ht) hn)
  · exact .inr (.inr (F'.singleton A.swap.count_first ((A.fixed_second h hi H B) ▸ I.full)))
  cases b
  · exact False.elim (hW c σ T d t I (.inl rfl) hn hu)
  exact .inl (hc K σ c T (mem_union_right _ (A.duo_gap h.feasible I hn)) hn)

theorem duo_equal_growth (A : C.ShortDuo (X.entry i) e f g r r)
    (hg : (C.fullTriangles g).Nonempty)
    (hn : ¬ C.IndependentList (X.entry i)) (hr : X.ScarceOpposite i) :
    X.MarkClaim K P D L i 86 := by
  by_cases hE : ∃ k, C.ExteriorOption g k
  · obtain ⟨k,H⟩ := hE
    by_cases he : ∃ a, C.BaseKey e a
    · obtain ⟨a,B⟩ := he
      exact X.duo_shared_claim h hi K P D L A H B hr
    by_cases hf : ∃ a, C.BaseKey f a
    · obtain ⟨a,B⟩ := hf
      exact X.duo_shared_claim h hi K P D L A.swap H B hr
    obtain ⟨_,_,J,hT,hR⟩ := A.outer_pattern h H (A.unchanged h H he) (A.swap.unchanged h H hf)
    exact X.outer_mark h K P D L (X.outer_P h hi P D L J hT hR) hr
  have ho : ∀ k, ¬C.ExteriorOption g k := fun _ H => hE ⟨_,H⟩
  exact X.duo_finish_at K P D L (A.duo_marks_stop h hi K hg ho hn)
    (X.empty_bill K P D L i) (by norm_num)

end RegularIndex
end
end Tuza.ColorPlan
