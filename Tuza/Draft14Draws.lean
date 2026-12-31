import Tuza.Draft14Balance
import Tuza.PageHalf

/-! # §14. Pricing long M assignments over the common priority and page draw -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (K : C.BlockKit) (P : X.Plans)

namespace Draft14
open Tuza.Requests
open Tuza.Credits (Permission bit)
variable (D : Finset (Fin (singleCount F))) {i j : Fin (singleCount F)}
    {T R W Z : Edges V} {e f r k : Sym2 V}

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω] (U : Ω → Supply F)


def MeanSupply : Prop :=
  ∀ i ∈ D, ¬ isP X i → ∀ e, C.AtM (X.entry i) e →
    ∀ T ∈ C.basicTriangles e, ¬ X.ToRegular i T →
      ¬ beside X D i T True → ¬ beside X D i T False →
        36 ≤ 𝔼 w, units (onHeads (U w i T))

theorem saved (hu : MeanSupply X D U) (hd : i ∈ D) (hp : ¬ isP X i)
    (A : C.AtM (X.entry i) e) (ht : T ∈ C.basicTriangles e) :
    HeadSaving (fun w => longGate X D (U w) i T) (X.designationFee i T false) := by
  unfold HeadSaving longGate
  by_cases hn : X.ToRegular i T ∨ beside X D i T True
  · have he : onHeads (fun b (_ : Coin V) => b = true) =
        (fun b _ => b = true) := by funext b s; simp [onHeads]
    simp only [ite_eq_left hn,he,head_full,Fintype.expect_const]
    unfold designationFee
    split <;> norm_num
  simp only [ite_eq_right hn]
  push Not at hn
  by_cases ho : beside X D i T False
  · simp only [ite_eq_left ho,split_heads,Fintype.expect_const]
    norm_num [designationFee,hn.1]
  simp only [ite_eq_right ho,designationFee,ite_eq_right hn.1]
  linarith only [hu i hd hp e A T ht hn.1 hn.2 ho]

def MeanRow (i : Fin (singleCount F)) : Prop :=
  ∃ (Q : Ω → X.Orders) (p : Ω → ℚ),
    (𝔼 w, (X.totalOrders P (Q w) + (p w : ℝ))) ≤ 86 ∧
    ∀ w, C.LocalConsent (X.entry i) (consent X D (U w) i (Q w)) (p w) 12

theorem every (hr : ∀ w, Row X P D (U w) i) : MeanRow X P D U i := by
  unfold Row at hr
  choose Q p hc hp using hr
  exact ⟨Q,p,by simpa using expect_le_expect (s := univ) (fun w _ => hc w),hp⟩

include h hi in
theorem meanM (hu : MeanSupply X D U) (hd : i ∈ D) (hp : ¬ isP X i)
    (M : C.PatternM (X.entry i) T R W Z e r) (A : C.AtM (X.entry i) e)
    (ht : OpenTriad G F T) : MeanRow X P D U i := by
  have hw : W ∈ C.basicTriangles e := by rw [M.lists]; simp
  have hz : Z ∈ C.basicTriangles e := by rw [M.lists]; simp
  have hn : ({T,R,W,Z} : Finset _).card * 3 ≤ 12 := by
    have := card_insert_le T ({R,W,Z} : Finset _)
    have := card_insert_le R ({W,Z} : Finset _)
    have : ({W,Z} : Finset _).card ≤ 2 := card_le_two
    omega
  have make (Q : X.Orders) (Y : Ω → SplitPurchase V)
      (hc : ∀ w (K : C.BlockKit) coin σ c s T e k, C.Incidence (X.entry i) T e k →
        ¬ K.secured coin σ c T → Disjoint T (Y w coin s c) →
        SinglePartner F (X.entry i) T ∧ consent X D (U w) i Q T coin s)
      (hh : X.totalOrders P Q + ((𝔼 w, Tuza.Requests.bill (Y w)) : ℚ) ≤ 86) :
      MeanRow X P D U i := by
    refine ⟨fun _ => Q,fun w => Tuza.Requests.bill (Y w),?_,?_⟩
    · rw [expect_add_distrib,Fintype.expect_const]
      simpa only [Fintype.expect_eq_sum_div_card,Rat.cast_div,Rat.cast_sum,
        Rat.cast_natCast] using hh
    intro w
    have hy : C.WithConsent (X.entry i) (consent X D (U w) i Q)
        (Tuza.Requests.bill (Y w)) := ⟨_,le_rfl,hc w⟩
    exact hy.on_list (M.named h) hn
  rcases M.designation.2 with hZ|hT
  · obtain ⟨Q,hQ,hW,hZ'⟩ := X.route_pair h hi P i W Z false false
    obtain ⟨Y,hy,hc⟩ := M.two_long h (fun w => consent X D (U w) i Q)
      (fun w => longGate X D (U w) i W) (fun w => longGate X D (U w) i Z) hZ
      (fun w => long_consent X D (U w) hp A hw (hW true (.inr rfl)))
      (fun w => long_consent X D (U w) hp A hz (hZ' true (.inr rfl)))
      (saved X D U hu hd hp A hw) (saved X D U hu hd hp A hz)
    apply make Q Y hc
    have hh := Rat.cast_le (K := ℝ) |>.mpr hy
    push_cast at hQ hh ⊢
    linarith only [hQ,hh]
  obtain ⟨Q,hQ,hT',hW⟩ := X.route_pair h hi P i T W true false
  obtain ⟨Y,hy,hc⟩ := M.one_long h (fun w => consent X D (U w) i Q)
    (fun _ => short X D i T) (fun w => longGate X D (U w) i W)
    (α := X.designationFee i T true) hT
    (fun _ b _ hh => ⟨hT' b (.inl rfl),ht,.inl hh⟩)
    (fun w => long_consent X D (U w) hp A hw (hW true (.inr rfl)))
    (by rw [Fintype.expect_const]; exact short_gain X D i T) (saved X D U hu hd hp A hw)
  apply make Q Y hc
  have hh := Rat.cast_le (K := ℝ) |>.mpr hy
  push_cast at hQ hh ⊢
  linarith only [hQ,hh]

include h hi in
theorem mean (hu : MeanSupply X D U) (hd : i ∈ D)
    (A : classOf X i) : MeanRow X P D U i := by
  rcases A with A|A
  · exact every X P D U (fun w => payI X h P D (U w) A)
  by_cases hp : isP X i
  · exact every X P D U (fun w => payP X h hi P D (U w) hp)
  rcases A with A|⟨_,B,ho⟩|⟨_,_,_,_,_,_,M,B,ho⟩
  · exact (hp A).elim
  · exact every X P D U (fun w => payO X h hi P D (U w) B ho)
  exact meanM X h hi P D U hu hd hp M B ho

end Draft14
end
end Tuza.ColorPlan.RegularIndex
