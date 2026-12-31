import Tuza.Direct20WireSelect
import Tuza.DuoCheap

/-! ## Sections 17 and 21. The actual priority tariff for an individual duty

A request against C sees three exterior options and so must have the
relaxed price. A doubled or large designation cannot face a priority
site or Y on its long edge. For a standard designation the only higher
charge is a dispensable opposite at X. -/
namespace Tuza.ColorPlan.RegularIndex.Draft14.Direct20
open Finset Sym2 FullCut Tuza.Requests
open Credits (bit)
open Credits.Priority (key wins_pair)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {K : C.BlockKit} {P : X.Plans}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    {S T W Z : Edges V} {e f g p r k t : Sym2 V} {i j : Fin (singleCount F)}
    {σ : C.B → Fin 3} {c : V → Bool} {b : Bool} {w : JointDraw V} {s : Coin V}

namespace Wire
variable (W : Wire X) {a : C.scarceSites}

variable {o : Offer}
include h hi

theorem large_rigid (J : C.PriorityJoin a.val S f e r)
    (ha : W.Y.rate a = .C3 ∨ W.Y.rate a = .C4) :
    C.DuoRigid S e r := by
  have he : f = W.Y.first a := by_contra fun hh =>
    (W.Y.face a).blank _ J.first hh _ (J.basic h.feasible)
  subst f
  have hc : 3 ≤ (C.exteriorOptions (W.Y.second a)).card := by
    have A := W.Y.row a
    rcases ha with ha|ha <;> rw [ha] at A <;> cases A <;> omega
  have hempty : C.OtherEmpty a.val (W.Y.first a) (W.Y.second a) := by
    intro d hd hn _
    apply eq_empty_of_forall_notMem
    intro U hU
    obtain ⟨ht,p,hp,q,hq,rfl⟩ := C.mem_basicTriangles.mp hU
    exact (W.Y.face a).blank _ hd hn _ ⟨hq,p,hp,ht⟩
  have h₃ : Three (C.ExteriorOption (W.Y.second a)) := by
    change 2 < _ at hc
    simpa only [Three,two_lt_card_iff,mem_exteriorOptions] using hc
  intro k b q H hq hb
  exact J.three_forces_red h hi H hempty (W.Y.face a).second (W.Y.face a).fg.symm hq h₃ hb

theorem cheap_geometry (z : Call X T) (H : C.DraftDuty (X.entry z.i) T o) (hp : o.price < 9) :
    ¬ C.AtY (X.entry z.j) z.f ∧
    (X.entry z.j ∈ C.scarceSites → ¬ C.FanPriority (X.entry z.j) z.f) := by
  obtain ⟨e,he,ht,hq⟩ := H.duty.basic
  obtain ⟨_,_,_,_,_,ht'⟩ := C.mem_basicTriangles.mp ht
  have heT : e ∈ T := by rw [ht'];simp
  have he' := X.join_right h z.joined.flip he (by rw [insert_comm,←z.eq]; exact heT)
  subst e
  have hd := (hq.resolve_left (not_le.mpr hp)).imp And.right And.right
  exact ⟨(duo_rigid h hi z.joined hd).2.no_fan h z.joined.flip,
    no_discount_priority h hi z.joined hd⟩

theorem scarce_duty (z : Call X T) (H : C.DraftDuty (X.entry z.i) T o)
    (he : X.entry z.j = a.val) (hd : o = .standard → ¬ C.Dispensable a.val T) :
    W.charge h T ≤ o.price := by
  have hh := H.witness h z.joined (z.eq.trans (insert_comm _ _ _)) (z.joined.common h.feasible).ne
  have hj : C.PriorityJoin a.val (X.entry z.i) z.f z.e z.r := he ▸ z.joined.flip
  have hf : z.f = W.Y.first a := by_contra fun hh =>
    (W.Y.face a).blank _ hj.first hh _ (hj.basic h.feasible)
  by_cases hr : o = .relaxed
  · subst o
    exact (W.bounds h T).2.trans (by norm_num [Offer.price,Offer.units])
  have hc : ¬(W.Y.rate a = .C3 ∨ W.Y.rate a = .C4) :=
    fun hm => hh.resolve_left hr (W.large_rigid h hi hj hm)
  by_cases h₀ : W.Y.rate a = .direct
  · rw [charge,W.price_scarce h z he]
    split <;> simp [h₀,ScarceRate.shortNeighbor,routine,Offer.price] <;> positivity
  have hp : 9 ≤ o.price := by
    by_contra! hp
    have h₁ := (cheap_geometry h hi z H hp).2 (he.symm ▸ a.property)
    rw [he,hf] at h₁
    exact h₁ ((W.Y.row a).priority_off (W.Y.face a) h₀)
  rw [charge,W.price_scarce h z he]
  split
  case isFalse =>
    norm_num [routine,Offer.price]
    positivity
  rename_i ht
  have h₁ : W.Y.rate a = .split → o ≠ .standard :=
    fun hs ho => hd ho (ht.resolve_left (not_not.mpr hs))
  cases hr' : W.Y.rate a <;>
    simp [hr',routine,ScarceRate.shortNeighbor] at hc h₁ h₀ ⊢ <;>
    cases o <;> simp [Offer.price,Offer.units] at hp h₁ ⊢ <;> norm_num at hp <;> norm_num

theorem duty (z : Call X T) (H : C.DraftDuty (X.entry z.i) T o)
    (hd : o = .standard → ¬ C.Dispensable (X.entry z.j) T) :
    W.charge h T ≤ o.price := by
  rcases mem_union.mp z.main with hy|hs
  · rw [charge,W.price_fan h z hy]
    split
    · rename_i hf
      have hp : 9 ≤ o.price := by
        by_contra! hp
        exact (cheap_geometry h hi z H hp).1 (hf.symm ▸ W.fan _ hy)
      simpa [routine] using (Rat.cast_le (K := ℝ)).mpr hp
    norm_num [routine,Offer.price]; positivity
  rcases mem_union.mp hs with ha|hk
  · exact W.scarce_duty h hi z H (a := ⟨_,ha⟩) rfl hd
  rw [charge,W.price_K h z hk]
  split <;> cases o <;> norm_num [routine,Offer.price,Offer.units]

theorem duty_or_disp (z : Call X T) (H : C.DraftDuty (X.entry z.i) T o) :
    W.charge h T ≤ o.price ∨
      (o = .standard ∧ C.Dispensable (X.entry z.j) T ∧ W.charge h T = 39/4) := by
  by_cases he : o = .standard → ¬ C.Dispensable (X.entry z.j) T
  · exact .inl (W.duty h hi z H he)
  push Not at he
  obtain ⟨rfl,hd⟩ := he
  have ha : X.entry z.j ∈ C.scarceSites :=
    disp_scarce X h hi z.main
      (show C.Incidence (X.entry z.j) T z.f z.r from by
        exact (show C.Incidence (X.entry z.j) T z.f z.r from
          (by have hI := partner z.joined h.feasible; rwa [←z.eq] at hI))) hd
  let a : C.scarceSites := ⟨_,ha⟩
  have h₀ : W.Y.rate a ≠ .C3 ∧ W.Y.rate a ≠ .C4 := by
    have hh := H.witness h z.joined (z.eq.trans (insert_comm _ _ _)) (z.joined.common h.feasible).ne
    have hu : ¬(W.Y.rate a = .C3 ∨ W.Y.rate a = .C4) :=
      fun hm => hh.resolve_left (by decide) (W.large_rigid h hi (a := a) z.joined.flip hm)
    exact not_or.mp hu
  rw [charge,W.price_scarce h z (a := a) rfl,ite_eq_left (show W.active a T from .inr hd)]
  cases hr : W.Y.rate a <;> simp [hr,ScarceRate.shortNeighbor,routine,Offer.price,Offer.units] at h₀ ⊢ <;> norm_num
  exact hd

end Wire
end
end Tuza.ColorPlan.RegularIndex.Draft14.Direct20
