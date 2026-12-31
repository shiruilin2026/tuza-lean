import Tuza.LateDoubleGuard
import Tuza.WeakPartners

/-! # Two singleton lists and one empty basic list (§21)

With an option on e, the two old contacts cannot both have spoke
partners. A spoke opposite it must share its red, whereas in a pair of
basic spoke contacts the red misses the opposite demand. -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k r s t a b p q d l j m : Sym2 V}
    {u v w x y z α : V} (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)


structure ShortDuo (C : ColorPlan G F) (S : Finset (Sym2 V)) (e f g r s : Sym2 V) : Prop where
  single : {S} ∈ F
  left : e ∈ S
  right : f ∈ S
  third : g ∈ S
  ef : e ≠ f
  eg : e ≠ g
  fg : f ≠ g
  first : C.OneBasic e r
  second : C.OneBasic f s
  gap : C.basicTriangles g = ∅

namespace ShortDuo
variable (D : C.ShortDuo S e f g r s)

theorem of_counts (hs : {S} ∈ F) (he : e ∈ S) (hf : f ∈ S) (hg : g ∈ S)
    (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (ce : (C.basicTriangles e).card = 1) (cf : (C.basicTriangles f).card = 1)
    (cg : (C.basicTriangles g).card = 0) : ∃ r s, C.ShortDuo S e f g r s := by
  obtain ⟨r, A⟩ := OneBasic.of_card hs he ce
  obtain ⟨s, B⟩ := OneBasic.of_card hs hf cf
  exact ⟨r, s, hs, he, hf, hg, hef, heg, hfg, A, B, card_eq_zero.mp cg⟩

include D
theorem swap : C.ShortDuo S f e g s r :=
  ⟨D.single, D.right, D.left, D.third, D.ef.symm, D.fg, D.eg, D.second, D.first, D.gap⟩

theorem other_empty (hf : IsFeasible (triangles G) F) : C.OtherEmpty S f e := by
  have hc : S = {e, f, g} := (eq_of_subset_of_card_le
    (insert_subset D.left (insert_subset D.right (singleton_subset_iff.mpr D.third)))
    (by rw [triangles_triple G _ ((hf.valid _ D.single).subset (mem_singleton_self _)),
      card_insert_of_notMem (by simp [D.ef, D.eg]), card_pair D.fg])).symm
  intro a ha h₁ h₂
  rw [hc, mem_insert, mem_insert, mem_singleton] at ha
  rw [((ha.resolve_left h₂).resolve_left h₁), D.gap]

theorem short_spoke (ht : C.BasicSpoke f T) :
    ∃ w P, C.ShortSpoke S e f w s P ∧ T = {f, w, s} := by
  obtain ⟨ht, w, t, hw, ho, rfl⟩ := ht
  obtain rfl := D.second.iff.mp (show C.BasicKey f t from ⟨ho, w, hw.nonbase, ht⟩)
  obtain ⟨P, hP, hw, hn⟩ := hw
  exact ⟨_, _, ⟨D.single, D.left, D.right, D.ef, hP, hw, hn, ho, ht, fun _ => D.second.iff.mp⟩, rfl⟩

include h
theorem spoke_red (ht : C.BasicSpoke f T) (H : C.BaseKey e k) : k = s := by
  obtain ⟨w, P, A, _⟩ := D.short_spoke ht
  obtain ⟨a, d, t, hc, hk, hr, hu⟩ := H
  exact C.base_spoke_class h D.single D.left D.right D.ef hu A.triangle rfl rfl
    hc hr hk A.tag (mem_sdiff.mp A.ordinary.nonbase).1 A.off

theorem different (H : C.BaseKey e k) : r ≠ k := by
  rintro rfl
  exact C.basic_not_base h D.single D.left D.first.basic H

theorem opposite_single (ht : T ∈ C.basicTriangles f) (H : C.BaseKey e k) (hne : k ≠ s) :
    SinglePartner F S T :=
  (spoke_or_partner h D.single D.right ht).resolve_left fun hu => hne (D.spoke_red h hu H)

theorem only_one_spoke {U : Finset (Sym2 V)} (ht : T ∈ C.basicTriangles e)
    (hu : C.BasicSpoke f U) (H : C.ExteriorOption e k) : SinglePartner F S T := by
  obtain rfl := D.spoke_red h hu H.2
  obtain ⟨_, _, A, _⟩ := D.short_spoke hu
  apply (spoke_or_partner h D.single D.left ht).resolve_left
  intro ht'
  obtain ⟨_, _, B, _⟩ := D.swap.short_spoke ht'
  have hap := (A.common_vertex h B.triangle B.ordinary B.outer (D.different h H.2).symm).1
  obtain ⟨_, _, _, ht⟩ := H.triangle
  obtain ⟨z, hz, he⟩ := common_vertex_in_triangle ht (by simp : k ∈ _) (by simp : e ∈ _)
  exact hap z hz he

theorem some_single {U : Finset (Sym2 V)} (ht : T ∈ C.basicTriangles e)
    (hu : U ∈ C.basicTriangles f) (H : C.ExteriorOption e k) :
    SinglePartner F S T ∨ SinglePartner F S U :=
  (spoke_or_partner h D.single D.right hu).imp_left fun hs => D.only_one_spoke h ht hs H

theorem two_single (H : Two (C.ExteriorOption e)) (ht : T ∈ C.basicTriangles f) :
    SinglePartner F S T := by
  obtain ⟨_, A, hn⟩ := H.avoid s
  exact D.opposite_single h ht A.2 hn

theorem shared_single (H : C.ExteriorOption e k) (A : C.ExteriorOption f k)
    (ht : T ∈ C.basicTriangles e) : SinglePartner F S T :=
  D.swap.opposite_single h ht A.2 (D.different h H.2).symm

include hinj
theorem several (H : Two (C.ExteriorOption e)) (A : C.ExteriorOption f k) :
    C.ExteriorOption e k ∧ ¬ Three (C.ExteriorOption e) := by
  constructor
  · obtain ⟨_, _, B, W, hn⟩ := H
    rcases C.base_pair_limit h hinj D.single D.right D.left D.ef.symm A.2 B.2 W.2 hn with rfl|rfl
    · exact B
    exact W
  rintro ⟨i, j, m, B, U, Z, hij, him, hjm⟩
  exact C.three_base_exclusion h hinj D.single D.left D.right D.ef
    ⟨i, j, m, B.2, U.2, Z.2, hij, him, hjm⟩ ⟨_, A.2⟩

theorem also_single (H : Two (C.ExteriorOption e)) (A : C.ExteriorOption f k)
    (ht : T ∈ C.basicTriangles e) : SinglePartner F S T :=
  D.shared_single h (D.several h hinj H A).1 A ht

theorem doubled (H : Two (C.ExteriorOption e)) (A : Two (C.ExteriorOption f)) :
    Two (fun k => C.ExteriorOption e k ∧ C.ExteriorOption f k) := by
  obtain ⟨_, _, B, W, hn⟩ := A
  exact ⟨_, _, ⟨(D.several h hinj H B).1, B⟩, ⟨(D.several h hinj H W).1, W⟩, hn⟩

theorem guard (H : Two (C.ExteriorOption e)) (W : C.CommonContact S T f b t)
    (ht : t ∉ extended G F) : ¬ C.Dispensable T {f, b, t} :=
  W.three_guard h hinj ht (D.other_empty h.feasible) D.left D.ef H

theorem large (H : Three (C.ExteriorOption e)) (J : C.PriorityJoin S T f b t)
    (B : C.SideContact T b k a q) (hq : q ∉ extended G F)
    (partner : C.OrdinarySpoke a ∨ ∃ l, C.Calls a l) : q = t :=
  J.three_forces_red h hinj B (D.other_empty h.feasible) D.left D.ef hq H partner

end ShortDuo
end Tuza.ColorPlan
