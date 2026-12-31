import Tuza.UnsharedHome

/-! # An exterior long base can use the red chosen by the short demand -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R U W Z : Edges V} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets

namespace Giant
variable (A : C.Giant S f g m a r i) (J : C.SideBase S f p b d t)
    (ho : t ∉ extended G F) (K : C.BlockKit)
include A h J ho

theorem long_extra :
    ∃ Z : (V → Bool) → Edges V, Cut.Reads 12 Z ∧
      72 * (𝔼 c, ((Z c).card : ℚ)) ≤ 27/2 * (C.exteriorBases f).card ∧
      ∀ σ c T k, C.Incidence S T f k → C.ExteriorOption f k → ¬K.secured true σ c T →
        ¬ Disjoint T (oneShort g a r p b c ∪ Z c) := by
  by_cases hu : (C.exteriorBases f).Nonempty
  case neg =>
    refine ⟨fun _ => ∅,.const _,by simp [not_nonempty_iff_eq_empty.mp hu],?_⟩
    intro σ c T k I H
    exact False.elim (hu ⟨_,I.option H⟩)
  have hcard := le_antisymm (A.long_options h) (card_pos.mpr hu)
  have hx : 0 < (C.exteriorOptions f).card := by
    rw [card_exteriorOptions A.single A.first]
    exact card_pos.mpr hu
  obtain ⟨k,hk⟩ := card_pos.mp hx
  have H := mem_exteriorOptions.mp hk
  have hkr := A.long_class h H
  subst k
  obtain ⟨q,l,hq,ht⟩ := H.triangle
  obtain ⟨hpg,hvalue⟩ := A.base_need h J ho hq ht
  subst p
  let Z := baseWithSlot f q g a b q True
  refine ⟨Z,?_,?_,?_⟩
  · have hz : Cut.Reads 12 (baseNeed f q g a b) :=
      (act_local f q).pair ((act_local g a).pair (act_local g b)
        (fun x y => x ∧ ¬ y)) (fun x y => x ∧ ¬ y)
    exact hz.by_one Z (fun c u hh => by simp only [Z,baseWithSlot,hh,not_true_eq_false,
      false_and,or_false])
  · have hprice : (𝔼 c, ((Z c).card : ℚ)) = mass (baseNeed f q g a b) := by
      refine expect_congr rfl fun c _ => ?_
      by_cases hh : baseNeed f q g a b c <;> simp [Z,baseWithSlot,hh,Credits.bit]
    rw [hprice,hvalue,hcard]
    norm_num
  intro σ c T l I Hl hn
  have heq : T = {f,q,r} :=
    card_le_one.mp (A.long_options h) _ (I.option Hl) _ (mem_exteriorBases.mpr
      ⟨C.mem_baseTriangles.mpr ⟨ht,_,_,_,hq,.inl H.1,rfl⟩,r,by simp,H.1⟩)
  subst T
  exact baseWithSlot_hits c True (BlockKit.unpaid_act hn
    (C.single_edge_blue h.feasible A.single A.first) (hq.blue h.feasible))

theorem long_and_short :
    ∃ Z : (V → Bool) → Edges V, Cut.Reads 21 Z ∧
      72 * (𝔼 c, ((Z c).card : ℚ)) ≤ 18 + 27/2 * (C.exteriorBases f).card ∧
      (∀ σ c T k, C.Incidence S T f k → C.ExteriorOption f k → ¬K.secured true σ c T →
        ¬ Disjoint T (Z c)) ∧
      (∀ c, act g a c → ¬ Disjoint {g,a,r} (Z c) ∧ (act p b c → ¬ Disjoint {p,b,t} (Z c))) := by
  obtain ⟨Z,hZ,hq,hH⟩ := A.long_extra h J ho K
  have hs : Cut.Reads 8 (oneShort g a r p b) :=
    (act_local g a).by_two (act_local p b) _ (fun c u h₁ h₂ => by simp only [oneShort,h₁,h₂])
  refine ⟨fun c => oneShort g a r p b c ∪ Z c,(hs.binary hZ).mono (by decide),?_,hH,?_⟩
  · have hp : (𝔼 c, ((oneShort g a r p b c ∪ Z c).card : ℚ)) ≤
        (𝔼 c, ((oneShort g a r p b c).card : ℚ)) + (𝔼 c, ((Z c).card : ℚ)) := by
      rw [←expect_add_distrib]
      exact expect_le_expect fun c _ => by exact_mod_cast card_union_le _ _
    linarith only [hp,hq,A.oneShort_mean p b]
  intro c ha
  obtain ⟨hA,hB⟩ := A.oneShort_hits J ho c ha
  exact ⟨fun hd => hA (hd.mono_right subset_union_left),
    fun hb hd => hB hb (hd.mono_right subset_union_left)⟩

end Giant
end
end Tuza.ColorPlan
