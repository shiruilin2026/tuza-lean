import Tuza.ShortAssignment

/-! # Assignments at U with a released base on the long demand (§15)
At most one slot is available. If it was prepaid there is no
outstanding priority comparison. -/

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
    {u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open Tuza.Credits.Priority

namespace KLabels
variable {D : Finset (Finset (Sym2 V))} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (prepaid : Finset (Finset (Sym2 V)))
    (X : C.RegularIndex) (P : X.Plans)
    (hd : ∀ T ∈ D, ∀ z, T ≠ X.single z)
    (A : C.Giant S f e m a r i) (U : C.SideBase S f p q d l) (hl : l ∉ extended G F)
include h hinj A U hl hd

theorem assigned_base (B : C.Calls b n) (ht : {f,b,r} ∈ triangles G)
    {ticket : ℚ} (hc : ticket ≤ 15/2) :
    ∃ buy : Equiv.Perm (Sym2 V) → (V → Bool) → Finset (Sym2 V),
      (∀ π c, act f b c → ¬Disjoint {f,b,r} (oneShort e a r p q c ∪ buy π c)) ∧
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
    exact (slotSites_count h).trans ((A.enabled_slots h hinj U hl X P).2.2 hn).2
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
    fun π c h => baseWithSlot_hits c _ h,?_,?_⟩
  · intro T hT g t J π c hlt hg
    obtain ⟨he,hn⟩ := hsites T hT g t J π hlt
    simp [baseWithSlot,he,hn,hg]
  have h₁ := (Rat.cast_le (K := ℝ)).mpr (A.base_price h hinj U hl X P B ht hk permit paid hp hc)
  have h₂ := L.assigned_charge h hinj M prepaid X P hd A U hl
  have h₃ : (Y.card : ℝ) ≤ if paid then 1 else 0 := by
    cases paid <;> simp only [Bool.false_eq_true,↓reduceIte] at hpay ⊢ <;> exact_mod_cast hpay
  unfold Y at h₃
  cases paid <;> simp only [Bool.false_eq_true,↓reduceIte] at h₁ h₃ <;>
    push_cast at h₁ ⊢ <;> linarith only [h₁,h₂,h₃]

end KLabels
end
end Tuza.ColorPlan
