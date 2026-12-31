import Tuza.Late21Shared
import Tuza.Short19Team

/-! # Installing paired-red customers at the scarce sites

The §20 priority service and late payments use one register. In
particular an earlier unpaid incidence covered by a short request is
settled by the opposite purchase before routing the remaining sites.
-/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J]
    {S T : Edges V} {e f r k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

namespace RegularIndex
variable (X : C.RegularIndex) (P : X.Plans) (K : C.BlockKit)
    {D : Finset (Edges V)} (L : C.KLabels D) (M : ShortGrouping D L.red L.spoke)
    (Y : C.ScarceTable) (A : J → C.Short19Request)
    {π : Order V}

include h hi

variable {Z U : Finset (Edges V)} {q n : ℝ}
    (W : LatePair.RequestAccount C Z U q n)
    (ho : Disjoint Z C.scarceSites)
    (hs : ∀ T ∈ U, ∃ j, (A j).contact = T)
include W ho hs

theorem install21 (hd : ∀ T ∈ D, ∀ z, T ≠ X.single z) (hY : Y.normalized) :
    ∃ (B : Order V → C.MarkBuy) (v : Order V → C.MarkTally),
      (∀ π, C.MarkBound (B π) (v π) 19 (packingNumber G + n)) ∧
      (𝔼 π, C.tallyWeight (v π)) +
        X.totalOrders P (Y.orders X (Y.inbox19 A) h.feasible) +
        (∑ T ∈ D, L.budget (Y.enlarged L M ∅ (Y.inbox19 A)) T) ≤
          86 * C.scarceSites.card + 14 * C.release.card + 86 * D.card + (∑ j, Y.debit19 A j) + q ∧
      (∀ π b σ c, ∀ S ∈ Z, ∀ T e k, C.Incidence S T e k → ¬K.secured b σ c T →
        ¬ Disjoint T (B π b σ c)) ∧
      (∀ π b σ c j, ¬K.secured b σ c (A j).contact →
        ¬Disjoint (A j).contact (B π b σ c)) ∧
      (∀ π σ c, ∀ a : C.scarceSites, ∀ W e k, C.Incidence a.val W e k →
        ¬C.Dispensable a.val W → ¬ K.secured true σ c W →
        Disjoint W (B π true σ c) →
        ∃ T p, T ∉ C.scarceSites ∧ C.PriorityJoin a.val T e p k ∧ W = {e,p,k} ∧
          X.priorityRule D π a.val e p k ∧ ¬ C.Dispensable T W ∧
          (∀ z, T = X.single z → ∀ w, e ∈ (Y.orders X (Y.inbox19 A) h.feasible w z p).active true) ∧
          ∀ ρ, ¬ L.referral M (Y.enlarged L M ∅ (Y.inbox19 A)) ρ true T W p) ∧
      (∀ π σ c, ∀ a : C.scarceSites, ∀ W e k, C.Incidence a.val W e k →
        (¬C.Dispensable a.val W ∨ C.BasicKey e k) →
        ¬ K.secured false σ c W → ¬ Disjoint W (B π false σ c)) := by
  let Q := Y.inbox19 A
  obtain ⟨B,hB⟩ := Y.external_tail h hi L M ∅ X P Q K hd hY (Y.valid19 A h.feasible)
  let E := B.batch
  obtain ⟨D',v,hl,hcost,hZ,hc,hT⟩ := W.with_batch h E ho
  have ht (a : C.scarceSites) (σ c W e k) (I : C.Incidence a.val W e k)
      (hu : ¬C.Dispensable a.val W ∨ C.BasicKey e k)
      (hn : ¬K.secured false σ c W) : ¬Disjoint W (E.tails c σ) := by
    rcases hu with hu|hu
    · exact E.tail_hit c σ a I hu hn
    intro ha
    exact hB a c σ W e k I hu hn (ha.mono_right
      (subset_biUnion_of_mem (fun i => (B.rule i).tails c σ) (mem_univ a)))
  have recov (π b σ c j) (hn : ¬K.secured b σ c (A j).contact) :
      ¬Disjoint (A j).contact (D' π b σ c) := by
    have I := (A j).opposite h.feasible
    cases b
    · exact fun hh => ht (A j).dest σ c _ _ _ I (.inr ((A j).basic h.feasible)) hn
        (hh.mono_right (hT π σ c))
    exact hc π σ c (A j).dest _ _ _ I
      (fun _ _ => ScarceRate.receives _ _ _ _ _ _ _ _ (Y.listed19 A j)) hn
  refine ⟨D',v,hl,?_,?_,recov,?_,fun π σ c a W e k I H hn hh =>
    ht a σ c W e k I H hn (hh.mono_right (hT π σ c))⟩
  · have he : (∑ T ∈ D, L.budget ∅ T) = 86 * D.card := by simp [KLabels.budget,mul_comm]
    have hp := B.paid
    rw [he] at hp
    change _ ≤ (∑ i, (B.price i : ℝ)) + 14 * C.release.card + q at hcost
    dsimp only [Q] at hp
    linarith only [hp,hcost,Y.revenue19 A]
  · intro π b σ c S hS T e k I hn ha
    obtain ⟨j,rfl⟩ := hs T (hZ π b σ c S hS T e k I hn ha)
    exact recov π b σ c j hn ha
  intro π σ c a W e k I hnd hn ha
  obtain ⟨rfl,hk,U,p,hu,Z,rfl,hU,ho⟩ :=
    Y.head_boundary h hi L M ∅ X P Q (π := π) (fun j => hc π σ c j) a I hn ha
  refine ⟨U,p,hu,Z,rfl,X.order_rule19 h hi P L M Y A a Z hnd hk ho,hU,?_,
    fun ρ => Y.no_referral h hi L M ∅ X P Q a ρ Z ho⟩
  rintro z rfl w
  exact Y.order_regular h hi L M ∅ X P Q a Z ho w

end RegularIndex

end
end Tuza.ColorPlan


