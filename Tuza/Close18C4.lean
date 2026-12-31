import Tuza.Close18Register

/-! # At a sole-label C4 the weak rule makes no light nomination -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open FullCut
namespace ScarceTable
variable (Y : C.ScarceTable) (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    {O : Finset (Edges V)} (L : C.KLabels O) (M : ShortGrouping O L.red L.spoke)
    (pre : Finset (Edges V)) (X : C.RegularIndex) (P : X.Plans)
    (Q : C.scarceSites → Finset (Sym2 V)) (K : C.BlockKit)
    (hd : ∀ T ∈ O, ∀ z, T ≠ X.single z) (hY : Y.normalized)

include h hi
theorem sole_rule (d : C.scarceSites) (hr : Y.rate d = .C4) (hn : (Q d).card = 1)
    (hQ : Q d ⊆ C.basicKeys (Y.first d)) :
    ∃ W : K.WeakRule d.val (Y.first d) (Y.obligation L M pre X P Q d) 98,
      W.basicTail ∧ W.lights = ∅ := by
  let A := Y.face d
  obtain ⟨hg,hm⟩ := Y.geometryC4 d hr
  have he : Y.obligation L M pre X P Q d = redDuty (Q d) := by
    rw [obligation,hr,ScarceRate.demand]
  rw [he]
  obtain ⟨Z,⟨hs,hl⟩,hh,hc⟩ :=
    ((C.basic_outer _).mono hQ).request h.feasible K d.val (A.active h).1 12
  let R := crossingPay (Y.second d)
  let B := Y.keepC4 d
  have ht (c σ T e k) (I : C.Incidence d.val T e k)
      (hu : ¬ K.secured false σ c T) : ¬Disjoint T (B false σ c) :=
    fun hg => Bool.false_ne_true (Y.keep_miss h hi d hr I hu hg).1
  refine ⟨⟨fun π c => Z π c ∪ R c,fun c σ => B false σ c,∅,by simp,?_,?_,?_,
    fun c σ T e k I _ => ht c σ T e k I,?_⟩,fun c σ T e k I _ => ht c σ T e k I,rfl⟩
  · intro π c
    exact union_subset ((hs π c).trans (singleton_subset_iff.mpr A.first))
      (by simp only [R,crossingPay]; split <;> simp [A.second])
  · intro π
    obtain ⟨W,hw,hh⟩ := hl π
    obtain ⟨U,hu,hu'⟩ := tests_local_bits (C := C) (e := Y.second d) (A := ∅) (by simp [Tests])
    refine ⟨W ∪ U,(card_union_le _ _).trans (by simp at hu; omega),?_⟩
    intro c t hct
    have hu₁ := hh c t (fun _ hv => hct _ (mem_union_left _ hv))
    have hv := (hu' c t (fun _ hv => hct _ (mem_union_right _ hv))).1
    simp only [hu₁,R,crossingPay,hv]
  · intro π c σ T e k I H hu
    left
    have he := I.2.2.1
    rw [A.face h,mem_insert,mem_insert,mem_singleton] at he
    rcases he with he|he|he
    · subst e
      exact mem_union_left _ (hh π c σ T k I
        (H rfl ((I.at_outer h.feasible hu).1.resolve_right
          (fun hb => A.C_no_base h hi (by omega) hb.2))) hu)
    · subst e
      exact mem_union_right _ (by simp [R,crossingPay,(I.unpaid hu).1])
    subst e
    exact (notMem_empty _ (hm ▸ I.full)).elim
  have h₁ : (𝔼 π, 𝔼 c, ((Z π c ∪ R c).card : ℚ)) ≤
      (𝔼 π, 𝔼 c, ((Z π c).card : ℚ)) + (𝔼 c, ((R c).card : ℚ)) := by
    rw [← Fintype.expect_const (ι := Order V) (𝔼 c, ((R c).card : ℚ)),← expect_add_distrib]
    refine expect_le_expect fun π _ => ?_
    rw [← expect_add_distrib]
    exact expect_le_expect fun c _ => by exact_mod_cast card_union_le _ _
  have hb : markBill (C := C) B ≤ 80 := by
    exact_mod_cast (show (markBill (C := C) B : ℝ) ≤ 80 from
      by rw [← C.tally_exact];exact Y.keep_price h d)
  have hr' : 72 * (𝔼 c, ((R c).card : ℚ)) +
      44 * (𝔼 c, 𝔼 σ, ((B false σ c).card : ℚ)) ≤ 80 := by
    simpa only [B,markBill,keepC4,↓reduceIte,Fintype.expect_const] using hb
  rw [hn] at hc
  norm_num at hc ⊢
  linarith only [h₁,hr',hc,(Credits.priority_C_many 1).1]

end ScarceTable

end
end Tuza.ColorPlan

