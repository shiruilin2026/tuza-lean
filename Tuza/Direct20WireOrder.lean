import Tuza.Direct22Matches
import Tuza.Direct17Individual

/-! ## §17 against §20. The exceptional long designation

A shared exceptional contact may delegate to K only at the five-unit
allowance. A miss from a scarce site is possible only at B, and on
the losing side of the corresponding priority comparison. -/
namespace Tuza.ColorPlan.RegularIndex.Direct22
open Finset Sym2 FullCut Tuza.Requests Tickets
open Draft14 (Coin)
open MultipleRow (Head16 chance16 trigger16 billed16 heads16 total16 price16 triggered16)
open Credits (bit)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T R W : Edges V}
    {f g m a p e l r : Sym2 V} {X : C.RegularIndex}
    {i : Fin (singleCount F)} {K : C.BlockKit}


open Draft14 Draft14.Direct20 Draft19
namespace Groups


open Credits.Priority (key)
open MultipleRow
namespace Stage20
variable {o : Offer} {t d k u n : Sym2 V}
    {j : Fin (singleCount F)} {w : JointDraw V} {s : Coin V}
    {q : ℚ} {P : X.Plans}


theorem scarce_choices (R : C.SharedRules S T f g r d)
    (H : C.Scarce T g k m) {ρ : ScarceRate} (A : C.PriceRow T g k m ρ) :
    ρ = .direct ∨ ρ = .split ∨ (ρ = .B ∧ C.ExteriorOption k r) := by
  have h2 (hc : 2 ≤ (C.exteriorOptions k).card) :
      C.ExteriorOption k r ∧ (C.exteriorOptions k).card ≤ 2 := by
    have Q := R.option k ⟨H.blank,H.second,H.fg.symm,option_two hc⟩
    rw [card_exteriorOptions H.single H.second]
    exact ⟨Q.1,Q.2.1⟩
  cases A with
  | direct => exact .inl rfl
  | split => exact .inr (.inl rfl)
  | B hg _ => exact .inr (.inr ⟨rfl,(h2 hg.ge).1⟩)
  | L t _ _ U => exact False.elim (R.noL _ _ U)
  | P _ _ _ U _ _ => exact False.elim (R.noP U)
  | C3 hg _ | C4 hg _ =>
    have hc := (h2 (by omega)).2
    omega

variable (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (D : Direct20.Policy X) (A : Exceptional C (X.entry i) f r q)
    (J : C.PriorityJoin (X.entry i) S f g r)

include h hi A J in
theorem exceptional_geometry :
    ∃ d, C.SharedRules (X.entry i) S f g r d ∧
      (q = 0 → ¬C.NeedsPaid S g f r) ∧ (q ≠ 0 → q = 5) := by
  obtain ⟨_,_,_,_,d,_,_,H,U,Z,ho,hq⟩ := A.exists_data
  have R := H.shared_R h hi U Z (J.common h.feasible) ho
  refine ⟨d,R.geometry,?_,?_⟩
  · intro he
    rw [he,ThirdGrowth.cap] at hq
    apply (R.free _).2
    split at hq
    · assumption
    norm_num at hq
  intro hn
  apply (Rat.cast_injective (α := ℝ))
  rw [hq,ThirdGrowth.cap]
  split
  · rename_i hs
    exact False.elim (hn ((Rat.cast_injective (α := ℝ)) (by
      rw [hq,(R.free hs).1,Rat.cast_zero])))
  norm_num

include h hi J A in
theorem exceptional_order (hl : i ∈ late X)
    (hk : q ≠ 0 → S ∉ X.shortMembers)
    (hd : D.refers P w i {g,f,r}) : ¬ key w.1 f < key w.1 g := by
  obtain ⟨d,R,h₀,_⟩ := exceptional_geometry h hi A J
  rcases (D.same h J.flip hd).2 with ⟨hy,he,_⟩ | ⟨a,hS,hg,_,hn⟩ | ⟨hK,hp⟩
  · have hY : C.AtY S g := he.symm ▸ D.fan _ hy
    obtain ⟨_,_,_,_,_,_,hS,rfl,_,Y,hne⟩ := hY
    rw [hS] at J
    exact False.elim (R.noFan _ _ _ _ _ _ hne (Y.through J.flip))
  · subst S g
    rcases scarce_choices R (D.Y.face a) (D.Y.row a) with ha|ha|⟨ha,H⟩
    · rw [Direct20.Policy.duty,ScarceTable.obligation,ha,ScarceRate.demand] at hn
      exact False.elim (hn trivial)
    · rw [Direct20.Policy.duty,ScarceTable.obligation,ha,ScarceRate.demand] at hn
      exact False.elim (hn (.inl (by rw [insert_comm]; exact R.required)))
    exact D.B_order h ha J.flip H (late_outside X hl)
      (fun hu => (mem_filter.mp (late_out X hl)).2 (mem_union_right _ (mem_union_right _ hu))) hd
  obtain ⟨_,rfl,_,⟨m,j,B,hb⟩,ho,_⟩ := hp
  have hq := not_not.mp (show ¬q ≠ 0 from fun hn => hk hn hK)
  apply False.elim
  apply h₀ hq
  refine .inr ⟨_,_,_,_,B.toShortSpoke,?_⟩
  intro hh
  rw [insert_comm] at ho
  exact ho (mem_union_left _ (mem_obligations.mpr hh))

end Stage20
end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
