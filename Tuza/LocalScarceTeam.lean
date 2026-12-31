import Tuza.LocalTeam
import Tuza.LocalHeadBooks
import Tuza.TeamSelection

/-! # Local payments for the shared scarce and short-spoke ledger

The same page draw pays the enlarged K budget and protects the
scarce referrals. Both tallies are retained after the draw. -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t u v : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


namespace ScarceTable
variable (Y : C.ScarceTable) {D : Finset (Finset (Sym2 V))} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (pre : Finset (Finset (Sym2 V)))
    (I : C.RegularIndex) (P : I.Plans)
    (hd : ∀ T ∈ D, ∀ z, T ≠ I.single z)
    (Q : C.scarceSites → Finset (Sym2 V)) (K : C.BlockKit)

include h hi hd

theorem joint_local (hQ : ∀ i, Q i ⊆ C.basicKeys (Y.first i)) :
    ∃ (A B : C.MarkBuy) (R : I.Orders) (u : C.MarkTally),
      C.MarkBound (fun b σ c => A b σ c ∪ B b σ c) u 19 (packingNumber G + 2 * D.card) ∧
      C.tallyWeight u + I.totalOrders P R ≤
          86 * C.scarceSites.card + 14 * C.release.card +
            (∑ T ∈ D, L.budget pre T) + Y.revenue Q ∧
      (∀ σ c, ∀ i : C.scarceSites, ∀ W e k, C.Incidence i.val W e k →
        ¬ K.secured true σ c W → Disjoint W (A true σ c ∪ B true σ c) →
        e = Y.first i ∧ k ∉ Q i ∧
        ∃ T p, T ∉ C.scarceSites ∪ D ∧ C.PriorityJoin i.val T e p k ∧ W = {e, p, k} ∧
          ¬ C.Dispensable T W ∧
          ∀ z, T = I.single z → ∀ w, e ∈ (R w z p).active true) ∧
      (∀ σ c, ∀ i : C.scarceSites, ∀ W e k, C.Incidence i.val W e k →
        ¬ K.secured false σ c W → Disjoint W (A false σ c ∪ B false σ c) →
        C.Dispensable i.val W ∧ ∃ T p, T ∉ C.scarceSites ∪ D ∧
          C.Incidence T W p k ∧ ¬ C.Dispensable T W) ∧
      ∃ ρ, ∀ b σ c, ∀ T ∈ D, ∀ W p k, C.Incidence T W p k →
        ¬ K.secured b σ c W → Disjoint W (B b σ c) →
        L.referral M (Y.enlarged L M pre Q) ρ b T W p ∧
        ∀ z f t, C.PriorityJoin T (I.single z) p f t → W = {p, f, t} →
          ∀ w, p ∈ (R w z f).active b := by
  obtain ⟨A, hb, hp, hh, ht⟩ := Y.fixed h hi L M pre I P hd Q K hQ
  obtain ⟨B, U, u, hl, hcost, hB⟩ := L.pool_settles_local h hi M (Y.enlarged L M pre Q) K I P
  obtain ⟨ρ, _, hρ⟩ := exists_le_of_expect_le univ_nonempty hcost
  let R := fun b : Bool => if b then Y.orders I Q h.feasible else U ρ
  have hA : C.MarkBound A (fun b σ c => (A b σ c).card) 19 (packingNumber G) :=
    ⟨fun _ _ _ => le_rfl, hb⟩
  refine ⟨A, B ρ, I.combineOrders R, _, hA.union (hl ρ), ?_, ?_, ?_, ρ, ?_⟩
  · rw [C.tally_add, C.tally_exact]
    unfold R
    linarith only [hp, hρ, I.paired_price P (Y.orders I Q h.feasible) (U ρ)]
  · intro σ c i W e k J hu ha
    obtain ⟨he, hk, T, p, hT, Z, rfl, hd', hz, hr⟩ :=
      hh σ c i W e k J hu (ha.mono_right subset_union_left)
    refine ⟨he, hk, T, p, ?_, Z, rfl, hd', fun z he w =>
      I.combineOrders_sub R true w z p true (hz z he w)⟩
    intro hT'
    exact hr ρ (hB ρ true σ c T ((mem_union.mp hT').resolve_left hT) _ _ _
      (RegularIndex.partner Z h.feasible) hu (ha.mono_right subset_union_right)).1
  · intro σ c i W e k J hu ha
    obtain ⟨he, T, p, hT, Z, hd'⟩ := ht σ c i W e k J hu (ha.mono_right subset_union_left)
    refine ⟨he, T, p, ?_, Z, hd'⟩
    intro hT'
    exact Bool.false_ne_true (hB ρ false σ c T ((mem_union.mp hT').resolve_left hT)
      _ _ _ Z hu (ha.mono_right subset_union_right)).1.2.2.1
  intro b σ c T hT W p k J hu ha
  obtain ⟨hR, hq⟩ := hB ρ b σ c T hT W p k J hu ha
  exact ⟨hR, fun z f t Z he w => I.combineOrders_sub R false w z f b (hq z f t Z he w)⟩

end ScarceTable


end
end Tuza.ColorPlan

namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


open Tuza.Requests
variable (P : X.Plans)

variable (K : C.BlockKit) {D U : Finset (Edges V)} {p : ℝ}

include h hi

theorem scarce_group_local (L : C.KLabels D) (hd : ∀ T ∈ D, ∀ z, T ≠ X.single z) :
    X.LocalTeam K P (C.scarceSites ∪ D) (fun S e f r => C.FanPriority S e ∨ shortLaw C S e f r)
      (86 * C.scarceSites.card + 14 * C.release.card + 86 * D.card)
      19 (packingNumber G + 2 * D.card) := by
  obtain ⟨Y⟩ := C.scarceTable h hi
  obtain ⟨M⟩ := L.group_exists
  obtain ⟨A, B, Q, u, hl, hp, hh, ht, ρ, hk⟩ :=
    Y.joint_local h hi L M ∅ X P hd Y.freeTests K Y.free_subset
  refine ⟨_, Q, _, hl, ?_, ?_⟩
  · rw [Y.free_zero, add_zero] at hp
    have he : (∑ T ∈ D, L.budget ∅ T) = 86 * D.card := by simp [KLabels.budget, mul_comm]
    rw [he] at hp
    exact hp
  intro b σ c S hs T e k I hd' hn hdis
  rcases mem_union.mp hs with hs|hs
  · let i : C.scarceSites := ⟨S, hs⟩
    cases b
    · exact False.elim (hd' (ht σ c i T e k I hn hdis).1)
    obtain ⟨he, hkey, U, f, hu, J, rfl, hnd, hq⟩ := hh σ c i T e k I hn hdis
    subst e
    exact ⟨rfl, U, f, k, J, rfl, .inl (Y.omitted_priority h i J hkey), hu, hnd, hq⟩
  obtain ⟨hr, hq⟩ := hk b σ c S hs T e k I hn (hdis.mono_right subset_union_right)
  obtain ⟨_, he, hb, ⟨m, j, E, _⟩, hnot, U, f, r, J, hT⟩ := id hr
  subst T b e
  have hh' : shortLaw C S (L.long S) f r := ⟨_, _, _, _, _, E, hnot⟩
  refine ⟨rfl, U, f, r, J, rfl, .inr hh', ?_, short_required h hi J hh', ?_⟩
  · intro hu
    rcases mem_union.mp hu with hu|hu
    · obtain ⟨_, _, V', p, hout, J', heq, _⟩ :=
        hh σ c ⟨U, hu⟩ _ _ _ (partner J h.feasible) hn hdis
      have he := (reverse_edges J J' heq h).1
      have hS : S = V' := by
        have h' : (L.long S) ∈ V' := he ▸ J'.second
        by_contra hn'
        have hd := h.feasible.disjoint J.left J'.right (by simpa using hn')
        simp only [Function.onFun, support_singleton] at hd
        exact disjoint_left.mp hd J.first h'
      exact hout (mem_union_right _ (hS ▸ hs))
    have hu' := (hk true σ c U hu _ _ _ (partner J h.feasible) hn
      (hdis.mono_right subset_union_right)).1
    exact L.no_conflict h M _ hr hu' J
  intro z hz
  subst U
  exact hq z f r J rfl

theorem main_group_local [Nonempty V] :
    X.LocalTeam K P X.mainGroup (mainLaw C)
      (169/2 * X.fanMembers.card + (86 * C.scarceSites.card + 14 * C.release.card +
        86 * X.shortMembers.card)) 19 (X.fanMembers.card +
          (packingNumber G + 2 * X.shortMembers.card)) := by
  obtain ⟨long, H⟩ := X.choose_Y
  obtain ⟨L⟩ := X.choose_K
  let L' : C.KLabels X.shortMembers :=
    ⟨L.red, L.spoke, L.short, L.long, fun S hs => L.valid S (mem_sdiff.mp hs).1⟩
  have Y := X.head_team_local P K (X.fan_group_local h hi P K long
    (D := X.fanMembers) (fun S hs => H S (mem_sdiff.mp hs).1))
  exact X.union_team_local h P K Y (X.scarce_group_local h hi P K L' X.short_external)
    fun _ _ _ _ _ J ha hb => main_cross J ha hb h hi

end
end Tuza.ColorPlan.RegularIndex
