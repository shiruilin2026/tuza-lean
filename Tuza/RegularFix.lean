import Tuza.RegularTotal
import Tuza.ContactBill

/-! # Fixing the auxiliary choices for the comparison

Coverage of a contact at a regular single needs an additional rule only
for contacts to nonregular singles without active requests. The additional
rule may depend on the enabled sites, priorities, and block matchings.
-/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (Q : X.Orders)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

abbrev Extra := (X.sites → Bool) → Equiv.Perm (Sym2 V) → (C.B → Fin 3) →
  Bool → (V → Bool) → Finset (Sym2 V)

structure Remainder (Y : X.Extra) : Prop where
  other : ∀ w π σ b c, ∀ T ∈ triangles G, C.Contact T → ¬ K.secured b σ c T →
    (∀ s e k, ¬ C.Incidence (X.single s) T e k) → ¬ Disjoint T (Y w π σ b c)
  shared : ∀ w π σ b c, ∀ s, w s = true → ∀ U e f r, C.CommonContact (X.single s) U e f r →
    (∀ t, U ≠ X.single t) → Cut.same c e = false → Cut.same c f = false →
    f ∉ (Q w s e).active b → r ∉ K.buy b σ c → ¬ Disjoint {e,f,r} (Y w π σ b c)

variable {Y : X.Extra} (D : X.Remainder K Q Y)
    (w : X.sites → Bool) (π : Equiv.Perm (Sym2 V)) (σ : C.B → Fin 3)

include D h hi in
theorem protects (b : Bool) (c : V → Bool) : K.protectsAll b σ c
    (X.corrections K Q w b π c σ ∪ Y w π σ b c) := by
  intro T ht hc
  by_cases hs : K.secured b σ c T
  · exact .inl hs
  refine .inr fun hd => ?_
  obtain ⟨hl,hr⟩ := disjoint_union_right.mp hd
  by_cases hm : ∃ s e k, C.Incidence (X.single s) T e k
  case neg => exact D.other w π σ b c T ht hc hs (by simpa using hm) hr
  obtain ⟨s,e,k,H⟩ := hm
  have hu : Disjoint T (X.protectedEdges K Q w b π c σ) := by
    refine disjoint_union_right.mpr ⟨disjoint_left.mpr ?_,hl⟩
    intro f hf hpaid
    rcases mem_union.mp hpaid with hm|hm
    · obtain ⟨hb,hc'⟩ := mem_filter.mp hm
      exact hs ⟨_,hf,.inl ⟨(Cut.mem_prune.mp hb).1,hc'⟩⟩
    exact hs ⟨_,hf,.inr hm⟩
  obtain ⟨hw,he,U,f,r,A,rfl,hn,hf,hq⟩ := X.residual K Q w b π c σ h hi H hu
  exact D.shared w π σ b c s hw _ _ _ _ A hn he hf hq (fun hx => hs ⟨_,by simp,.inr hx⟩) hr

def combined (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (D : X.Remainder K Q Y) (w : X.sites → Bool) (π : Equiv.Perm (Sym2 V))
    (σ : C.B → Fin 3) : C.Corrections K where
  pairs := σ
  edges b c := X.corrections K Q w b π c σ ∪ Y w π σ b c
  count b c := (X.corrections K Q w b π c σ).card + ((Y w π σ b c).card : ℝ)
  covers := X.protects K Q h hi D w π σ
  pays b c := by exact_mod_cast card_union_le _ _

def outside (Y : X.Extra) :=
  ∑ w, P.law w * (𝔼 π, 𝔼 σ, (72 * (𝔼 c, ((Y w π σ true c).card : ℝ)) +
    44 * (𝔼 c, ((Y w π σ false c).card : ℝ))))

theorem totalMean_real (b : Bool) :
    (X.totalMean K Q w b : ℝ) = 𝔼 π, 𝔼 σ, 𝔼 c, ((X.corrections K Q w b π c σ).card : ℝ) := by
  unfold totalMean
  apply Eq.trans (b := 𝔼 π, 𝔼 c, 𝔼 σ, ((X.corrections K Q w b π c σ).card : ℝ))
  · simp [Fintype.expect_eq_sum_div_card]
  exact expect_congr rfl fun π _ => expect_comm _ _ _

include h hi D in
theorem combined_mean :
    (∑ w, P.law w * (𝔼 π, 𝔼 σ, (X.combined K Q h hi D w π σ).weight)) =
      X.expected K P Q + X.outside P Y := by
  unfold expected outside
  rw [← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  rw [X.totalMean_real K Q w true,X.totalMean_real K Q w false,← mul_add]
  simp only [Corrections.weight,combined,expect_add_distrib,← mul_expect]
  ring

theorem favorable (v : (X.sites → Bool) → ℝ) : ∃ w, v w ≤ ∑ x, P.law x * v x := by
  obtain ⟨w,_,hw⟩ := exists_min_image univ v univ_nonempty
  refine ⟨w,?_⟩
  calc
    v w = ∑ x, P.law x * v w := by rw [← sum_mul,P.law_total,one_mul]
    _ ≤ _ := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hw x (mem_univ _)) (P.law_nonneg _)

include h hi D in
theorem fix_auxiliary :
    ∃ w π σ, (X.combined K Q h hi D w π σ).weight ≤ X.expected K P Q + X.outside P Y := by
  rw [← X.combined_mean K P Q h hi D]
  obtain ⟨w,hw⟩ := X.favorable P fun w => 𝔼 π, 𝔼 σ, (X.combined K Q h hi D w π σ).weight
  obtain ⟨π,_,hπ⟩ := exists_le_of_expect_le univ_nonempty hw
  obtain ⟨σ,_,hσ⟩ := exists_le_of_expect_le univ_nonempty hπ
  exact ⟨w,π,σ,hσ⟩

end
end Tuza.ColorPlan.RegularIndex
