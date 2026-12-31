import Tuza.Direct16Buy

/-! ## §16. Group designations sharing a demand and combine the regular orders. -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {e f g k r p q d t : Sym2 V} {u v x y z : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

namespace RegularIndex
open Tuza.Requests
open Draft14 (Coin)
variable {X : C.RegularIndex} {i : Fin (singleCount F)}
    (A : X.MultipleRow i) (K : C.BlockKit) (P : X.Plans)

namespace MultipleRow


open Credits (bit)
variable (gates : Head16 V) (debit : Edges V → ℚ) (I : Finset (Edges V))


theorem ask_local16 : A.ask16 ⊆ A.localContacts := by
  have ht : C.basicTriangles A.long ⊆ A.localContacts := subset_union_left
  have hu : C.basicTriangles A.short ⊆ A.localContacts := subset_union_right
  unfold ask16
  split_ifs <;> first | exact empty_subset _ | assumption | exact Subset.rfl | exact sdiff_subset.trans ht

theorem ask_count16 : A.ask16.card ≤ 3 := by
  apply (card_le_card A.ask_local16).trans
  refine (card_union_le _ _).trans ?_
  exact le_of_eq (congrArg₂ (· + ·) A.sizes.two A.sizes.short)

theorem double16 {H J : Event V} (M : C.PaymentPair T R e H J)
    (hl : Cut.Reads 4 H) (hr : Cut.Reads 4 J) (he : e ∈ X.entry i)
    (hp : together16 gates debit X i T R ≤ 31/2) :
    ∃ Y : JointDraw V → Coin V → C.MarkBuy,
      (∀ w s σ, Cut.Reads 8 (Y w s true σ)) ∧
      (𝔼 w, 𝔼 s, C.tallyWeight (total16 C (Y w s))) +
        (tariff16 debit X i T : ℝ) + (tariff16 debit X i R : ℝ) ≤ 31/2 ∧
      (∀ w s σ c, ∀ f ∈ Y w s true σ c, f ∈ X.entry i) ∧
      ∀ w s σ c U, U ∈ ({T,R} : Finset _) →
        ¬K.secured true σ c U → Disjoint U (Y w s true σ c) → ¬ gates U w s := by
  let Y w s := trigger16 e (fun c => gates T w s ∧ H c ∨ gates R w s ∧ J c)
  refine ⟨fun w s => heads16 C (Y w s),?_,?_,?_,?_⟩
  · intro w s σ
    exact hl.by_two hr (Y w s) (fun _ _ h₁ h₂ => by simp [Y,trigger16,h₁,h₂])
  · have hw := price16 C Y (fun w s => 18 * bit (gates T w s) + 18 * bit (gates R w s) -
        9 * bit (gates T w s ∧ gates R w s))
      (fun w s => buyPair16 e M.rates _ _)
    simp only [expect_add_distrib,expect_sub_distrib,← mul_expect] at hw
    have hh : ((tariff16 debit X i T + 18 * chance16 (gates T) +
        (tariff16 debit X i R + 18 * chance16 (gates R)) -
        9 * chance16 (fun w s => gates T w s ∧ gates R w s) : ℚ) : ℝ) ≤
        ((31/2 : ℚ) : ℝ) := Rat.cast_le.mpr hp
    simp only [Rat.cast_add,Rat.cast_sub,chance16] at hh hw
    norm_num only [Rat.cast_div,Rat.cast_ofNat] at hh
    linarith only [hh,hw]
  · intro w s σ c a ha
    change a ∈ Y w s c at ha
    unfold Y trigger16 at ha
    split at ha
    · exact (mem_singleton.mp ha).symm ▸ he
    exact False.elim (notMem_empty _ ha)
  intro w s σ c U hu hn hd hg
  obtain ⟨ht,hr⟩ := M.need K true σ c
  rcases mem_insert.mp hu with rfl|hu
  · exact disjoint_left.mp hd M.left (show e ∈ Y w s c by simp [Y,trigger16,hg,ht hn])
  obtain rfl := mem_singleton.mp hu
  exact disjoint_left.mp hd M.right (show e ∈ Y w s c by simp [Y,trigger16,hg,hr hn])

include h hi in
theorem chosen16 (Y : JointDraw V → Coin V → C.MarkBuy) (u : JointDraw V → Coin V → C.MarkTally)
    (hb : ∀ w s, C.MarkBound (Y w s) (u w s) 21 2)
    (hp : (𝔼 w, 𝔼 s, C.tallyWeight (u w s)) + ∑ T ∈ A.ask16,
        (tariff16 debit X i T : ℝ) ≤ (A.reserve16 : ℝ))
    (ho : ∀ w s σ c, ∀ f ∈ Y w s true σ c, f ∈ X.entry i)
    (hc : ∀ w s σ c T, T ∈ A.ask16 → ¬K.secured true σ c T →
      Disjoint T (Y w s true σ c) → ¬ gates T w s) :
    Nonempty (A.Chosen16 K P gates debit) := by
  choose Q hQ hf using fun T : A.ask16 => X.designation_order h hi P i T false
  refine ⟨⟨X.combineOrders Q,Y,u,hb,?_,ho,?_,hc⟩⟩
  · have h₁ := (X.combineOrders_price P Q).trans (sum_le_sum (s := univ) fun T _ => hQ T)
    have h₂ : X.totalOrders P (X.combineOrders Q) ≤
        ∑ T ∈ A.ask16, (X.designationFee i T false : ℝ) := by
      rw [← sum_attach A.ask16]
      exact h₁
    simp only [tariff16,Rat.cast_add,sum_add_distrib] at hp
    rw [Rat.cast_sum]
    linarith only [h₂,hp]
  intro T ht
  exact X.fulfill_lift (B := Q) ⟨T,ht⟩ (hf ⟨T,ht⟩ true (.inr rfl))

variable {gates debit I}
include h hi

theorem individual_payment16 (D : A.Terms16 gates debit I) (hn : ¬A.joint16) :
    Nonempty (A.Chosen16 K P gates debit) := by
  choose Y hl hp ho hc using fun T : A.ask16 =>
    A.point16 h K gates debit (A.ask_local16 T.property) (D.price T T.property)
  let Z (w : JointDraw V) (s : Coin V) (T : A.ask16) := Y T w s
  let u (w : JointDraw V) (s : Coin V) (T : A.ask16) := total16 C (Z w s T)
  refine A.chosen16 h hi K P gates debit (fun w s => MarkBuy.pack (Z w s))
    (fun w s b σ c => ∑ T, u w s T b σ c) ?_ ?_ ?_ ?_
  · intro w s
    exact three_bills (by simpa using A.ask_count16) (fun T => hl T w s)
  · have hh := sum_le_sum (s := univ) fun T _ => hp T
    simp only [sum_add_distrib] at hh
    rw [reserve16,ite_eq_right hn,Rat.cast_sum]
    simp only [C.tally_sum,expect_sum_comm]
    rw [← sum_attach A.ask16 (fun T => (tariff16 debit X i T : ℝ)),
      ← sum_attach A.ask16 (fun T => (A.limit16 T : ℝ))]
    exact hh
  · intro w s σ c f hf
    obtain ⟨T,_,ht⟩ := mem_biUnion.mp hf
    exact ho T w s σ c f ht
  intro w s σ c T ht hn hd
  exact hc ⟨T,ht⟩ w s σ c hn
    (hd.mono_right (subset_biUnion_of_mem (fun T => Z w s T true σ c) (mem_univ _)))

theorem noLong16 (hn : 3 ≤ (C.baseTriangles A.short).card) : A.x16 = 0 := by
  have he : C.baseTriangles A.long = ∅ := A.sizes.no_base h hi hn
  simp [x16,exteriorBases,he]

theorem two16 (hx : 1 ≤ A.x16) : (C.baseTriangles A.short).card = 2 := by
  have hh : 2 ≤ (C.baseTriangles A.short).card := A.sizes.bases
  by_contra hn
  have := A.noLong16 h hi (by omega)
  omega

theorem joint_payment16 (he : A.eligible16) (D : A.Terms16 gates debit I) (hj : A.joint16) :
    Nonempty (A.Chosen16 K P gates debit) := by
  have hs : A.single16 := he (A.two16 h hi hj.1.ge)
  have hH : ¬A.High := by change ¬3 ≤ A.y16; rw [hj.2]; decide
  have hL : ¬A.Linked := by change ¬2 ≤ A.x16; rw [hj.1]; decide
  obtain ⟨U,hu⟩ := card_eq_one.mp (show (C.basicTriangles A.short).card = 1 from A.sizes.short)
  have hA : A.ask16 = C.basicTriangles A.long ∪ {U} := by
    simp [ask16,hL,hH,hs,localContacts,basicDuo,hu]
  have hU : U ∈ C.basicTriangles A.short := hu.symm ▸ mem_singleton_self U
  have hU' : U ∈ A.ask16 := hA.symm ▸ mem_union_right _ (mem_singleton_self U)
  have hh : C.basicSize A.long = 2 := A.sizes.two
  obtain ⟨r,ha⟩ := basicKey_positive (by omega : 1 ≤ C.basicSize A.long)
  obtain ⟨f,p,k,H⟩ := two_entries (X.entry_single i) (A.arms h).1 hh ha
  have M := (H.payment h (X.entry_single i) (A.arms h).1).resolve_right (by
    intro hn
    unfold basicSize at hh
    simp [H.list,hn] at hh)
  obtain ⟨Y,hl,hY,ho,hc⟩ := double16 K gates debit M (act_local _ _) (act_local _ _)
    (A.arms h).1 (D.pair hj _ _ M.distinct H.list)
  obtain ⟨Z,hk,hZ,ho',hc'⟩ := A.point16 h K gates debit (A.ask_local16 hU') (D.price U hU')
  refine A.chosen16 h hi K P gates debit (fun w s b σ c => Y w s b σ c ∪ Z w s b σ c)
    (fun w s b σ c => total16 C (Y w s) b σ c + total16 C (Z w s) b σ c)
    ?_ ?_ ?_ ?_
  · intro w s
    have hy : C.MarkBound (Y w s) (total16 C (Y w s)) 8 1 :=
      MarkBound.exact_size fun σ => (hl w s σ).map Finset.card
    have hz : C.MarkBound (Z w s) (total16 C (Z w s)) 4 1 :=
      MarkBound.exact_size fun σ => (hk w s σ).map Finset.card
    exact (hy.union hz).relax (by decide) (by norm_num)
  · have hd : Disjoint (C.basicTriangles A.long) ({U} : Finset _) := by
      rw [← hu]; exact A.sides_disjoint h
    have hr : A.limit16 U = 9 := by simp [limit16,hs,hj.1,hj.2,hU]
    rw [hr] at hZ
    rw [hA,sum_union hd,H.list,sum_pair M.distinct,sum_singleton,reserve16,ite_eq_left hj]
    simp only [C.tally_add,expect_add_distrib]
    norm_num only [Rat.cast_ofNat,Rat.cast_div] at hZ ⊢
    linarith only [hY,hZ]
  · intro w s σ c a ha
    exact (mem_union.mp ha).elim (ho w s σ c a) (ho' w s σ c a)
  intro w s σ c S ht hn hd
  rw [hA,H.list] at ht
  obtain ⟨hd₁,hd₂⟩ := disjoint_union_right.mp hd
  rcases mem_union.mp ht with ht|ht
  · exact hc w s σ c S ht hn hd₁
  obtain rfl := mem_singleton.mp ht
  exact hc' w s σ c hn hd₂

theorem payment16 (he : A.eligible16) (D : A.Terms16 gates debit I) :
    Nonempty (A.Chosen16 K P gates debit) := by
  by_cases hj : A.joint16
  · exact A.joint_payment16 h hi K P he D hj
  exact A.individual_payment16 h hi K P D hj


end MultipleRow
end RegularIndex

end
end Tuza.ColorPlan
