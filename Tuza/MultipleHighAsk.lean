import Tuza.MultipleTwoOrders

/-! # The activation charge for a subset of two requested contacts (§16) -/
namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {o u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open FullCut
variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
  {U : Bool → Edges V → Prop} {P Q : ℚ} {N M : ℕ}


namespace RegularIndex
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) {i : Fin (singleCount F)} {E : Finset (Edges V)}


variable (M : Contract C)

def requestedPrice (i : Fin (singleCount F)) (f : Sym2 V) : ℝ :=
  (39/4) * (X.askedBasics M i f).card

def HighOrders (_X : C.RegularIndex) (M : Contract C) (i : Fin (singleCount F)) (f : Sym2 V) :=
  ∀ w s b c T, M i w s b c T → b = true ∧ T ∈ C.basicTriangles f

theorem request_price (i : Fin (singleCount F)) (hf : (C.basicTriangles f).card ≤ 2) :
    ((72 * rate (X.askedBasics M i f).card : ℚ) : ℝ) ≤ 33/4 + X.requestedPrice M i f := by
  have hc := (card_le_card (show X.askedBasics M i f ⊆ C.basicTriangles f
    from filter_subset ..)).trans hf
  have hh (n : ℕ) (hn : n ≤ 2) : 72 * rate n ≤ 33/4 + 39/4 * (n : ℚ) := by
    interval_cases n <;> decide +kernel
  unfold requestedPrice
  have := (Rat.cast_le (K := ℝ)).mpr (hh _ hc)
  push_cast at this ⊢
  exact this

include h in
theorem wide_purchases (he : X.entry i = S) (hf : f ∈ S) (hg : g ∈ S)
    (hm : X.LinkedOrders M i f g) :
    ∃ Z : (V → Bool) → Edges V,
      (∀ w s b c T, M i w s b c T → ∀ σ, ¬ K.secured b σ c T →
        b = true ∧ ¬Disjoint T (Z c)) ∧
      (∀ σ c T, T ∈ X.askedBasics M i f → ¬K.secured true σ c T → ¬Disjoint T (Z c)) ∧
      (∀ σ c T, T ∈ C.basicTriangles g ∪ C.exteriorBases g →
        ¬K.secured true σ c T → ¬Disjoint T (Z c)) ∧
      72 * (𝔼 c, ((Z c).card : ℚ)) ≤
        72 * rate (X.askedBasics M i f).card +
        72 * rate ((C.basicTriangles g).card + (C.exteriorBases g).card) := by
  have hS : {S} ∈ F := he ▸ X.entry_single i
  have hv : C.basicTriangles g ∪ C.exteriorBases g ⊆ C.fullTriangles g :=
    union_subset (C.basic_sub_full _) (fun _ ht => base_sub_full h.feasible C _ (mem_exteriorBases.mp ht).1)
  have hw : X.askedBasics M i f ⊆ C.fullTriangles f := (filter_subset ..).trans (C.basic_sub_full _)
  obtain ⟨Y,_,hc,hY⟩ := duo_purchase h.feasible hS hf hw
  obtain ⟨Z,_,hd,hZ⟩ := duo_purchase h.feasible hS hg hv
  refine ⟨fun c => Y c ∪ Z c,?_,?_,?_,?_⟩
  · intro w s b c T hT σ hu
    obtain ⟨rfl,ht⟩ := hm w s b c T hT
    refine ⟨rfl,?_⟩
    rcases mem_union.mp ht with ht|ht
    · exact fun hb => hY K σ c _ (mem_filter.mpr ⟨ht,w,s,c,hT⟩) hu
        (hb.mono_right subset_union_left)
    exact fun hb => hZ K σ c _ (mem_union_left _ ht) hu (hb.mono_right subset_union_right)
  · exact fun σ c T ht hu hb => hY K σ c _ ht hu (hb.mono_right subset_union_left)
  · exact fun σ c T ht hu hb => hZ K σ c _ ht hu (hb.mono_right subset_union_right)
  have hd' := hd.trans (mul_le_mul_of_nonneg_left (duo_rate (card_union_le _ _)) (by norm_num))
  refine le_trans ?_ (add_le_add hc hd')
  rw [←mul_add,←expect_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact expect_le_expect fun c _ => by exact_mod_cast card_union_le _ _

include h in
theorem two_purchases (he : X.entry i = S) (hf : f ∈ S) (hg : g ∈ S)
    (hm : X.HighOrders M i f) :
    ∃ Z : (V → Bool) → Edges V,
      (∀ w s b c T, M i w s b c T → ∀ σ, ¬ K.secured b σ c T →
        b = true ∧ ¬Disjoint T (Z c)) ∧
      (∀ σ c T, T ∈ X.askedBasics M i f → ¬K.secured true σ c T → ¬Disjoint T (Z c)) ∧
      (∀ σ c T, T ∈ C.basicTriangles g ∪ C.exteriorBases g →
        ¬K.secured true σ c T → ¬Disjoint T (Z c)) ∧
      72 * (𝔼 c, ((Z c).card : ℚ)) ≤
        72 * rate (X.askedBasics M i f).card +
        72 * rate ((C.basicTriangles g).card + (C.exteriorBases g).card) := by
  refine X.wide_purchases h K M he hf hg ?_
  intro w s b c T hT
  exact (hm w s b c T hT).imp_right (fun ht => mem_union_left _ ht)

end RegularIndex
end
end Tuza.ColorPlan
