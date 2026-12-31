import Tuza.ShortAssignedBase
import Tuza.Draft18Lists
import Tuza.LocalLong
import Tuza.UnsharedOrders
import Tuza.ScarceHead

/-! # Section 15. Protecting the long demand of U on heads
Use a single common priority draw. If a long exterior base is covered by the
short red, that red is a stable payment through the reciprocal switches. -/
namespace Tuza.ColorPlan.RegularIndex.Direct15
open Finset Sym2 FullCut Tuza.Requests Tuza.Tickets
open Tuza.Credits (bit)
open Tuza.Credits.Priority
open scoped BigOperators Classical
noncomputable section
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {i : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    {D : Finset (Edges V)} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (prepaid : Finset (Edges V))
    (X : C.RegularIndex) (P : X.Plans)
    (hd : ∀ T ∈ D, ∀ z, T ≠ X.single z)
    (A : C.Giant S f e m a r i) (U : C.SideBase S f p q d l) (hl : l ∉ extended G F)


theorem priority_local (R : Edges V) (hR : C.Tests f R) (hr : R.card ≤ 3) (π : Order V) :
    Cut.Reads 16 (priorityTake f R π) := by
  have H : C.Tests f (earlier π f R) := fun _ hx => hR _ (mem_filter.mp hx).1
  have hc : (earlier π f R).card ≤ R.card := card_filter_le _ _
  exact (H.take_local.by_one _ fun _ _ hx => by simp only [priorityTake,hx]).mono (by omega)

include h hi A U hl hd

theorem base_heads (B : C.Calls b n) (ht : {f,b,r} ∈ triangles G)
    {ticket : ℚ} (hc : ticket ≤ 15/2) :
    ∃ buy : Equiv.Perm (Sym2 V) → (V → Bool) → Finset (Sym2 V),
      (∀ π, Cut.Reads 16 (buy π)) ∧
      (∀ π c, buy π c ⊆ {f}) ∧
      (∀ π c, act f b c → f ∉ buy π c → r ∈ NamedSpoke.direct18 e a r p q c) ∧
      (∀ T ∈ L.outstanding M prepaid X S f r d l, ∀ g t, C.PriorityJoin S T f g t →
        ∀ π c, key π g < key π f → act f g c → f ∈ buy π c) ∧
      ((22 + 116 * (𝔼 c, ((oneShort e a r p q c).card : ℚ)) + ticket +
        72 * (𝔼 π, 𝔼 c, ((buy π c).card : ℚ)) : ℚ) : ℝ) +
        X.totalOrders P (X.headOrders S f (X.outerNeighbors S f) h.feasible) +
        (L.pay M prepaid S f : ℝ) ≤ 86 := by
  obtain rfl := (A.base_need h U hl B ht).1
  let Z := L.outstanding M prepaid X S f r d l
  let Y := L.paidSites M prepaid X S f r d l
  have hn : (C.exteriorBases f).Nonempty :=
    ⟨_,mem_exteriorBases.mpr ⟨C.mem_baseTriangles.mpr ⟨ht,b,n,r,B,.inl A.outer,rfl⟩,
      r,by simp,A.outer⟩⟩
  have hs : Z.card + Y.card ≤ 1 := by
    change (C.slotSites S f r d l \ Y).card + Y.card ≤ _
    rw [card_sdiff_add_card_eq_card (L.paid_sub M prepaid X)]
    exact (slotSites_count h).trans ((A.enabled_slots h hi U hl X P).2.2 hn).2
  have get : ∃ (k : Sym2 V) (paid : Bool) (permit : Equiv.Perm (Sym2 V) → Prop),
      C.Trial f k ∧ Y.card ≤ (if paid then 1 else 0) ∧
      grantFloor paid ≤ (𝔼 π, bit (permit π)) ∧
      (∀ T ∈ Z, ∀ g t, C.PriorityJoin S T f g t → ∀ π, key π g < key π f →
        k = g ∧ ¬permit π) := by
    rcases Z.eq_empty_or_nonempty with hz|⟨T,hT⟩
    · exact ⟨b,true,fun _ => True,⟨B.blue h.feasible,r,.inl A.outer,ht⟩,
        by simp; omega,by simp [grantFloor],by simp [hz]⟩
    have hz := card_pos.mpr (show Z.Nonempty from ⟨_,hT⟩)
    have hT' : T ∈ C.slotSites S f r d l := (mem_sdiff.mp hT).1
    obtain ⟨g,t,J,_⟩ := (mem_filter.mp hT').2
    have hne : f ≠ g := fun he => disjoint_left.mp (J.separate h.feasible) J.first (he.symm ▸ J.second)
    refine ⟨g,false,fun π => key π f < key π g,
      ⟨C.single_edge_blue h.feasible J.right J.second,t,.inl J.outer,J.contact⟩,
      by change Y.card ≤ 0; omega,le_of_eq (priority_half hne).symm,?_⟩
    intro T' hT' g' t' J' π he
    obtain rfl : T = T' := card_le_one.mp (by omega : Z.card ≤ 1) _ hT _ hT'
    obtain rfl := (J.fixed_contact h J').1
    exact ⟨rfl,not_lt.mpr he.le⟩
  obtain ⟨k,paid,permit,hk,hpay,hp,hsites⟩ := get
  refine ⟨fun π c => baseWithSlot f b p a q k (permit π) c,
    ?_,?_,?_,?_,?_⟩
  · intro π
    have hz : Cut.Reads 12 (baseNeed f b p a q) :=
      (act_local f b).pair ((act_local p a).pair (act_local p q)
        (fun x y => x ∧ ¬ y)) (fun x y => x ∧ ¬ y)
    exact hz.by_two (act_local f k) _ fun _ _ hx hy => by simp only [baseWithSlot,hx,hy]
  · intro π c
    dsimp only [baseWithSlot]
    split <;> simp
  · intro π c hc hn
    have hh : act p a c ∧ ¬act p q c := by
      by_contra h'
      exact hn (by simp [baseWithSlot,baseNeed,hc,h'])
    simp [NamedSpoke.direct18,hh.1,hh.2]
  · intro T hT g t J π c hlt hg
    obtain ⟨he,hn⟩ := hsites T hT g t J π hlt
    simp [baseWithSlot,he,hn,hg]
  have h₁ := (Rat.cast_le (K := ℝ)).mpr (A.base_price h hi U hl X P B ht hk permit paid hp hc)
  have h₂ := L.assigned_charge h hi M prepaid X P hd A U hl
  have h₃ : (Y.card : ℝ) ≤ if paid then 1 else 0 := by
    cases paid <;> simp only [Bool.false_eq_true,↓reduceIte] at hpay ⊢ <;> exact_mod_cast hpay
  unfold Y at h₃
  cases paid <;> simp only [Bool.false_eq_true,↓reduceIte] at h₁ h₃ <;>
    push_cast at h₁ ⊢ <;> linarith only [h₁,h₂,h₃]



/-- The priority test controls only the unpaid slots. A long exterior base
left uncovered by this test has its red among the fixed short purchases. -/
theorem heads :
    ∃ buy : Order V → (V → Bool) → Edges V,
      (∀ π, Cut.Reads 16 (buy π)) ∧
      (∀ π c, buy π c ⊆ {f}) ∧
      (∀ (K : C.BlockKit) π σ c T k, C.Incidence S T f k → C.ExteriorOption f k →
        ¬K.secured true σ c T → f ∉ buy π c → r ∈ T ∧ r ∈ NamedSpoke.direct18 e a r p q c) ∧
      (∀ T ∈ L.outstanding M prepaid X S f r d l, ∀ g t, C.PriorityJoin S T f g t →
        ∀ π c, key π g < key π f → act f g c → f ∈ buy π c) ∧
      ((22 + 72 * (𝔼 π, 𝔼 c, ((buy π c).card : ℚ)) : ℚ) : ℝ) +
        X.totalOrders P (X.headOrders S f (X.outerNeighbors S f) h.feasible) +
        (L.pay M prepaid S f : ℝ) ≤ 99/2 := by
  by_cases hu : (C.exteriorBases f).Nonempty
  · have hx : 0 < (C.exteriorOptions f).card := by
      rw [card_exteriorOptions A.single A.first]
      exact card_pos.mpr hu
    obtain ⟨k,hk⟩ := card_pos.mp hx
    have H := mem_exteriorOptions.mp hk
    have he := A.long_class h H
    subst k
    obtain ⟨b,n,B,ht⟩ := H.triangle
    obtain ⟨Z,hZ,hinc,hr,hs,hc⟩ := base_heads h hi L M prepaid X P hd A U hl B ht (ticket := 15/2) le_rfl
    refine ⟨Z,hZ,hinc,?_,hs,?_⟩
    · intro K π σ c T s I Hs hn hf
      have heq : T = {f,b,r} :=
        card_le_one.mp (A.long_options h) _ (I.option Hs) _ (mem_exteriorBases.mpr
          ⟨C.mem_baseTriangles.mpr ⟨ht,_,_,_,B,.inl H.1,rfl⟩,r,by simp,H.1⟩)
      subst T
      exact ⟨by simp,hr π c (BlockKit.unpaid_act hn
        (C.single_edge_blue h.feasible A.single A.first) (B.blue h.feasible)) hf⟩
    rw [A.oneShort_mean] at hc
    push_cast at hc ⊢
    linarith only [hc]
  let Z := L.outstanding M prepaid X S f r d l
  let B := L.paidSites M prepaid X S f r d l
  have hsub : Z ⊆ C.slotSites S f r d l := sdiff_subset
  obtain ⟨R,hR,hf,hb,hc⟩ := slotTests h hsub
  have hh : R.card + B.card ≤ C.longSlots f r d l := by
    refine le_trans (Nat.add_le_add_right hb _) ?_
    change (C.slotSites S f r d l \ B).card + B.card ≤ _
    rw [card_sdiff_add_card_eq_card (L.paid_sub M prepaid X)]
    exact slotSites_count h
  have hr := hh.trans (A.enabled_slots h hi U hl X P).1
  refine ⟨priorityTake f R,priority_local R hR (by omega),?_,?_,?_,?_⟩
  · intro π c
    unfold priorityTake
    split <;> simp
  · intro K π σ c T k I H
    exact False.elim (hu ⟨_,I.option H⟩)
  · intro T hT g t J π c hlt ha
    have hh : longTake f (earlier π f R) c := ⟨_,mem_filter.mpr ⟨hc T hT g t J,hlt⟩,ha⟩
    simp [priorityTake,hh]
  have h₁ := (Rat.cast_le (K := ℝ)).mpr (A.priority_price h hi U hl X P hR hf _ hh
    (ticket := 15/2) le_rfl)
  rw [A.oneShort_mean] at h₁
  push_cast at h₁ ⊢
  unfold B at h₁
  linarith only [h₁,L.assigned_charge h hi M prepaid X P hd A U hl]
end
end Tuza.ColorPlan.RegularIndex.Direct15
