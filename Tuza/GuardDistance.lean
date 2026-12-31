import Tuza.GuardContact

/-! # Exposing three loose edges away from the input target (§6.4) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R : Finset (Sym2 V)} {m a b r k e f s l t q g d : Sym2 V}

/-- At least one endpoint lies on one of the two singles. -/
def Near (S T : Finset (Sym2 V)) (e : Sym2 V) : Prop :=
  ∃ x ∈ e, OnGroup {S} x ∨ OnGroup {T} x

/-- The target carrying this request has no vertex of either single. -/
def Distant (C : ColorPlan G F) (S T : Finset (Sym2 V)) (d : Sym2 V) : Prop :=
  ∃ j ∈ books F, d ∈ C.zone j ∧ ∀ q ∈ C.zone j, ¬Near S T q

/-- Two disjoint inputs exhaust the four vertices of the target. -/
theorem Paired.distant (P : C.Paired d e) (h : IsFeasible (triangles G) F)
    (hd : ¬Near S T d) (he : ¬Near S T e) : C.Distant S T d := by
  obtain ⟨j,hj,hdj,hej⟩ := P.target
  refine ⟨j,hj,hdj,?_⟩
  obtain ⟨hj,hc⟩ := mem_filter.mp hj
  obtain ⟨u,v,x,y,rfl,_,_⟩ := (h.valid _ hj).shape hc
  let K := ({u,v,x,y} : Finset V)
  have hh {t : Sym2 V} (ht : t ∈ C.zone {tri u v x,tri u v y}) :
      t.toFinset ⊆ K ∧ t.toFinset.card = 2 := by
    constructor
    · intro z hz
      simpa only [K,mem_insert,mem_singleton] using on_pair.mp (zone_on ht (mem_toFinset.mp hz))
    · induction t using Sym2.ind with | h l m =>
      have hne := (show G.Adj l m from zone_edge h hj ht).ne
      rw [Sym2.toFinset_mk_eq,card_pair hne]
  have hdis : Disjoint d.toFinset e.toFinset := disjoint_left.mpr fun a ha hb =>
    P.ends a (mem_toFinset.mp ha) (mem_toFinset.mp hb)
  have heq : d.toFinset ∪ e.toFinset = K := by
    apply eq_of_subset_of_card_le (union_subset (hh hdj).1 (hh hej).1)
    rw [card_union_of_disjoint hdis,(hh hdj).2,(hh hej).2]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right card_le_three _)
  rintro q hq ⟨z,hz,hz'⟩
  have hzK := (hh hq).1 (mem_toFinset.mpr hz)
  rw [← heq,mem_union,mem_toFinset,mem_toFinset] at hzK
  exact hzK.elim (fun hzd => hd ⟨z,hzd,hz'⟩) (fun hze => he ⟨z,hze,hz'⟩)

theorem near_left {W : Finset (Sym2 V)} (hw : W ∈ triangles G)
    (ha : a ∈ S) (haw : a ∈ W) (hew : e ∈ W) : Near S T e := by
  obtain ⟨x,hxe,hxa⟩ := common_vertex_in_triangle hw hew haw
  exact ⟨x,hxe,.inl ⟨_,by simpa using ha,hxa⟩⟩

theorem near_right {W : Finset (Sym2 V)} (hw : W ∈ triangles G)
    (hb : b ∈ T) (hbw : b ∈ W) (hew : e ∈ W) : Near S T e := by
  obtain ⟨x,hxe,hxb⟩ := common_vertex_in_triangle hw hew hbw
  exact ⟨x,hxe,.inr ⟨_,by simpa using hb,hxb⟩⟩

namespace Distant
variable (D : C.Distant S T d)
include D

theorem far : ¬Near S T d := by
  obtain ⟨_,_,hd,h⟩ := D
  exact h _ hd

theorem expose (h : IsOptimal (triangles G) F) (hr : C.Tag r k) (hs : C.Tag s l)
    (ht : C.Tag t q) (hkl : k ≠ l) (hkq : k ≠ q) (hlq : l ≠ q)
    (hnr : Near S T r) (hns : Near S T s) (hnt : Near S T t) :
    ∃ H, IsOptimal (triangles G) H ∧ F \ C.B ⊆ H ∧
      r ∉ occupied H ∧ s ∉ occupied H ∧ t ∉ occupied H ∧
      (d ∈ occupied H → d ∈ occupied (F \ C.B)) := by
  obtain ⟨j,hj,hdj,hfar⟩ := D
  have hzone (i) (hi : i ∈ C.B) : (({d,r,s,t} : Finset _) ∩ C.zone i).card ≤ 1 := by
    by_cases hdi : d ∈ C.zone i
    · obtain rfl := zone_owner h.feasible (mem_filter.mp (C.sub hi)).1 (mem_filter.mp hj).1 hdi hdj
      apply le_trans _ (card_singleton d).le
      refine card_le_card fun a ha => ?_
      obtain ⟨ha,hai⟩ := mem_inter.mp ha
      simp only [mem_insert,mem_singleton] at ha ⊢
      rcases ha with ha|rfl|rfl|rfl
      · exact ha
      · exact False.elim (hfar _ hai hnr)
      · exact False.elim (hfar _ hai hns)
      · exact False.elim (hfar _ hai hnt)
    rw [zone,ite_eq_left hi] at hdi ⊢
    have h₁ := (C.tag_separation h.feasible hr hs hkl).2 i hi
    have h₂ := (C.tag_separation h.feasible hr ht hkq).2 i hi
    have h₃ := (C.tag_separation h.feasible hs ht hlq).2 i hi
    refine card_le_one.mpr fun x hx y hy => ?_
    simp only [mem_inter,mem_insert,mem_singleton] at hx hy
    simp only [mem_insert] at hdi h₁ h₂ h₃
    grind only
  obtain ⟨H,ho,hsub,_,hfree⟩ := C.expose_sparse h hzone
  exact ⟨H,ho,hsub,hfree _ (by simp) (C.tag_out h.feasible hr),
    hfree _ (by simp) (C.tag_out h.feasible hs),hfree _ (by simp) (C.tag_out h.feasible ht),
    fun hm => by_contra fun hn => hfree _ (by simp) hn hm⟩

theorem avoid_choice (h : IsFeasible (triangles G) F) (L : C.Regular S m R)
    (ho : IsFeasible (triangles G) H) (hsub : F \ C.B ⊆ H)
    (hc : d ∉ core (F \ C.B)) (hback : d ∈ occupied H → d ∈ occupied (F \ C.B)) :
    Avoidable H (insert d (R.erase m)) := by
  intro i hi
  by_cases hdi : d ∈ support i
  · obtain ⟨j,hj,hdj,hfar⟩ := D
    obtain ⟨b,hb,hdb⟩ := mem_biUnion.mp (hback (support_subset_occupied hi hdi))
    obtain rfl := ho.owner hi (hsub hb) hdi hdb
    have hd' : d ∈ C.zone i := by rw [zone,ite_eq_right (mem_sdiff.mp hb).2]; exact hdb
    obtain rfl := zone_owner h (mem_sdiff.mp hb).1 (mem_filter.mp hj).1 hd' hdj
    obtain ⟨u,hu,hdu⟩ := (h.mono sdiff_subset).avoid_noncore hc _ hb
    refine ⟨u,hu,disjoint_insert_left.mpr ⟨disjoint_singleton_left.mp hdu,?_⟩⟩
    refine disjoint_left.mpr fun e he heu => hfar e ?_ ?_
    · rw [zone,ite_eq_right (mem_sdiff.mp hb).2]
      exact subset_support hu heu
    · exact near_left L.triangle L.unused L.chosen (mem_erase.mp he).2
  obtain ⟨u,hu,hdu⟩ := L.avoid_in h ho hsub i hi
  exact ⟨_,hu,disjoint_insert_left.mpr ⟨fun hm => hdi (subset_support hu hm),hdu⟩⟩

end Distant
end Tuza.ColorPlan
