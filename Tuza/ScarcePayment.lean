import Tuza.ScarceJoint

/-! # Residual obligations after executing the purchases of §20

After the regular and K payments, every unprotected incidence has
an indispensable partner outside all three sets. On heads it has
to be an unrequested common contact on the long edge. On tails its
scarce end has to be dispensable. -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t u v : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


namespace RegularIndex
variable (I : C.RegularIndex) (K : C.BlockKit) (R : I.Orders)
    (w : I.sites → Bool) (π : Order V) (σ : C.B → Fin 3) (c : V → Bool)

theorem unprotected {b : Bool} (ht : W ∈ triangles G)
    (hd : Disjoint W (I.protectedEdges K R w b π c σ)) : ¬K.secured b σ c W := by
  rintro ⟨e,he,hb|hb⟩
  · exact disjoint_left.mp hd he (mem_union_left _ (mem_union_left _
      (mem_filter.mpr ⟨Cut.mem_prune.mpr ⟨hb.1,triangle_subset_edges G ht he⟩,hb.2⟩)))
  exact disjoint_left.mp hd he (mem_union_left _ (mem_union_right _ hb))

include h hi in
theorem requested_join {z : I.sites} (J : C.PriorityJoin S (I.single z) e p k)
    (hr : e ∈ (R w z p).active true) :
    ¬ Disjoint {e,p,k} (I.protectedEdges K R w true π c σ) := by
  intro hd
  have hp := I.of_incidence h hi (RegularIndex.partner J h.feasible)
  have hh := I.not_paid K R w true π c σ h.feasible hp (disjoint_left.mp hd (by simp))
  exact I.unprotected K R w π σ c J.contact hd
    ⟨e,by simp,.inl ⟨C.single_edge_blue h.feasible J.left J.first,
      hh.2.1.2 _ (mem_union_right _ hr)⟩⟩

end RegularIndex

namespace ScarceTable
variable (Y : C.ScarceTable) {D : Finset (Finset (Sym2 V))} (L : C.KLabels D)
    (pre : Finset (Finset (Sym2 V)))
    (I : C.RegularIndex) (P : I.Plans)
    (hd : ∀ T ∈ D, ∀ z, T ≠ I.single z)
    (Q : C.scarceSites → Finset (Sym2 V)) (K : C.BlockKit)

include h hi hd

theorem payment (hQ : ∀ i, Q i ⊆ C.basicKeys (Y.first i)) :
    ∃ (A : C.MarkBuy) (R : I.Orders),
      (markBill (C := C) A : ℝ) + I.totalOrders P R ≤
          86 * C.scarceSites.card + 14 * C.release.card +
            (∑ T ∈ D, L.budget pre T) + Y.revenue Q ∧
      ∀ w π b σ c, ∀ i : C.scarceSites, ∀ W e k, C.Incidence i.val W e k →
        Disjoint W (I.protectedEdges K R w b π c σ ∪ A b σ c) →
        ∃ T p, T ∉ C.scarceSites ∪ D ∧ (∀ z, T ≠ I.single z) ∧
          C.Incidence T W p k ∧ ¬ C.Dispensable T W ∧
          ((b = true ∧ e = Y.first i ∧ k ∉ Q i ∧
            C.PriorityJoin i.val T e p k ∧ W = {e,p,k}) ∨
           (b = false ∧ C.Dispensable i.val W)) := by
  obtain ⟨M⟩ := L.group_exists
  obtain ⟨A,B,R,_,hp,hh,ht,_⟩ := Y.joint h hi L M pre I P hd Q K hQ
  refine ⟨fun b σ c => A b σ c ∪ B b σ c,R,?_,?_⟩
  · have hb := (Rat.cast_le (K := ℝ)).mpr (MarkBuy.union_bound (C := C) A B)
    rw [Rat.cast_add] at hb
    exact (add_le_add hb le_rfl).trans hp
  intro w π b σ c i W e k J hu
  obtain ⟨hr,ha⟩ := disjoint_union_right.mp hu
  have hn := I.unprotected K R w π σ c J.1 hr
  cases b
  · obtain ⟨hw,T,p,hT,Z,hd'⟩ := ht σ c i W e k J hn ha
    refine ⟨T,p,hT,?_,Z,hd',.inr ⟨rfl,hw⟩⟩
    rintro z rfl
    obtain ⟨_,H⟩ := (I.site z).exists_regular h hi
    have he : I.single z ≠ i.val :=
      fun he => hT (mem_union_left _ (he.symm ▸ i.property))
    refine C.guard h hi H (Y.face i).single he ?_ hw
    obtain ⟨_,_,hp,_,_,_,_,_,_,rfl⟩ := Z
    exact not_disjoint_iff.mpr ⟨_,by simp,hp⟩
  obtain ⟨he,hk,T,p,hT,Z,rfl,hd',hz⟩ := hh σ c i W e k J hn ha
  refine ⟨T,p,hT,?_,RegularIndex.partner Z h.feasible,hd',.inl ⟨rfl,he,hk,Z,rfl⟩⟩
  rintro z rfl
  exact I.requested_join h hi K R w π σ c Z (hz z rfl w) hr

end ScarceTable


end
end Tuza.ColorPlan

