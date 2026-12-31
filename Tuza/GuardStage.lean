import Tuza.GuardTrade

/-! # The two choices and the common contact cost at most one point -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F H A : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R U : Finset (Sym2 V)} {m n a b r k e f s l t q : Sym2 V}

/-- Three tagged edges from three different classes can be exposed at once. -/
theorem expose_three_tags (C : ColorPlan G F) (h : IsOptimal (triangles G) F)
    (hr : C.Tag r k) (hs : C.Tag s l) (ht : C.Tag t q)
    (hkl : k ≠ l) (hkq : k ≠ q) (hlq : l ≠ q) :
    ∃ H, IsOptimal (triangles G) H ∧ F \ C.B ⊆ H ∧
      r ∉ occupied H ∧ s ∉ occupied H ∧ t ∉ occupied H := by
  have hzone (i) (hi : i ∈ C.B) : (({r,s,t} : Finset _) ∩ C.zone i).card ≤ 1 := by
    rw [zone,ite_eq_left hi]
    have h₁ := (C.tag_separation h.feasible hr hs hkl).2 i hi
    have h₂ := (C.tag_separation h.feasible hr ht hkq).2 i hi
    have h₃ := (C.tag_separation h.feasible hs ht hlq).2 i hi
    refine card_le_one.mpr fun x hx y hy => ?_
    simp only [mem_inter,mem_insert,mem_singleton] at hx hy
    simp only [mem_insert] at h₁ h₂ h₃
    grind only
  obtain ⟨H,ho,hsub,_,hfree⟩ := C.expose_sparse h hzone
  exact ⟨H,ho,hsub,hfree _ (by simp) (C.tag_out h.feasible hr),
    hfree _ (by simp) (C.tag_out h.feasible hs),hfree _ (by simp) (C.tag_out h.feasible ht)⟩

/-- An ordinary nonbase edge remains a nonbase after the blocks
are changed and the three singles inserted. -/
theorem retain_nonbase (C : ColorPlan G F) (h : IsFeasible (triangles G) H)
    (hsub : F \ C.B ⊆ H) (hb : bases A ⊆ bases H)
    (he : e ∈ occupied (F \ C.B) \ bases (F \ C.B)) : e ∉ bases A := by
  intro hm
  obtain ⟨j,hj,hej⟩ := mem_biUnion.mp (hb hm)
  obtain ⟨i,hi,hei⟩ := mem_biUnion.mp (mem_sdiff.mp he).1
  obtain ⟨hj,hc⟩ := mem_filter.mp hj
  obtain rfl := h.owner hj (hsub hi) (fixed_subset _ hej) hei
  exact (mem_sdiff.mp he).2 (mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hi,hc⟩,hej⟩)

namespace GuardPair
variable (J : C.GuardPair S T m n R U a b r k)
include J

theorem stage (h : IsFeasible (triangles G) F) (ho : IsFeasible (triangles G) H)
    (hsub : F \ C.B ⊆ H) (hr : r ∉ occupied H) :
    ∃ A, IsFeasible (triangles G) A ∧ score H ≤ score A + 1 ∧ bases A ⊆ bases H ∧
      occupied A ⊆ insert r (occupied H) ∧
      (∀ e ∈ S, e ≠ a → e ≠ m → e ∉ occupied A) ∧
      (∀ f ∈ T, f ≠ b → f ≠ n → f ∉ occupied A) := by
  let D : GroupFamily (Sym2 V) := {{S},{T}}
  let W := ({a,b,r} : Finset (Sym2 V))
  let P := ({R,U,W} : Finset (Finset (Sym2 V)))
  let X := R.erase m ∪ U.erase n
  have h3 := triangles_triple G
  have hs := hsub (C.single_ordinary J.left.single)
  have ht := hsub (C.single_ordinary J.right.single)
  have hD : D ⊆ H := insert_subset hs (singleton_subset_iff.mpr ht)
  have hST : ({S} : PageGroup _) ≠ {T} := fun heq => J.sep (singleton_injective heq)
  have hD6 : score D = 6 := by
    rw [show D = {{S}} ∪ {{T}} by simp [D],score_union
      (disjoint_singleton_left.mpr (by simpa using hST)),score_single,score_single]
  have hx : X.card ≤ 4 := (card_union_le _ _).trans
    (by rw [J.left.count,J.right.count])
  have hd₁ := J.separated_choices h
  have hd₂ : Disjoint R W := J.clear_contact h
  have hd₃ : Disjoint U W := by
    dsimp [W]
    rw [insert_comm]
    exact J.flip.clear_contact h
  have hp : IsPacking (triangles G) P := by
    refine IsPacking.insert ?_ J.left.triangle (by simp [hd₁,hd₂])
    refine IsPacking.insert ?_ J.right.triangle (by simpa using hd₃)
    exact (empty_packing _).insert J.triad (by simp)
  have neq {p q : Finset (Sym2 V)} {x} (he : x ∈ p) (hd : Disjoint p q) : p ≠ q :=
    fun heq => disjoint_left.mp hd he (heq ▸ he)
  have hp3 : P.card = 3 := by
    simp [P,neq J.left.chosen hd₁,neq J.left.chosen hd₂,neq J.right.chosen hd₃]
  have hsd : S ⊆ occupied D := IsFeasible.single_sub (by simp [D])
  have htd : T ⊆ occupied D := IsFeasible.single_sub (by simp [D])
  have heq : P.biUnion id = R ∪ (U ∪ W) := by simp [P]
  have hfree (e) (he : e ∈ P.biUnion id) (heo : e ∈ occupied H) :
      e ∈ occupied D ∨ e ∈ X := by
    rw [heq] at he
    rcases mem_union.mp he with hR|he
    · by_cases hm : e = m
      · exact .inl (hsd (hm.symm ▸ J.left.unused))
      exact .inr (mem_union_left _ (mem_erase.mpr ⟨hm,hR⟩))
    rcases mem_union.mp he with hU|he
    · by_cases hn : e = n
      · exact .inl (htd (hn.symm ▸ J.right.unused))
      exact .inr (mem_union_right _ (mem_erase.mpr ⟨hn,hU⟩))
    simp only [W,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · exact .inl (hsd J.first)
    · exact .inl (htd J.second)
    · exact False.elim (hr heo)
  obtain ⟨A,ha,hcost,hb,hoA⟩ := ho.stage_choices h3 hD hp (J.avoid ho hsub)
    hfree (by rw [hD6,hp3]; dsimp [X] at hx; omega)
  rw [heq] at hoA
  have has := IsFeasible.single_sub hs J.first
  have hbt := IsFeasible.single_sub ht J.second
  have hn : Disjoint (occupied D) (occupied (H \ D)) := ho.disjoint_parts hD
  have hmiss {e} (he : e ∈ occupied D) (heA : e ∈ occupied A) :
      e ∈ R ∨ e ∈ U ∨ e = a ∨ e = b ∨ e = r := by
    have hm := (mem_union.mp (hoA heA)).resolve_left (disjoint_left.mp hn he)
    simpa only [mem_union,W,mem_insert,mem_singleton] using hm
  refine ⟨A,ha,hcost,hb,?_,?_,?_⟩
  · intro e he
    refine mem_insert.mpr ?_
    rcases mem_union.mp (hoA he) with h₁|h₁
    · exact .inr (occupied_mono sdiff_subset h₁)
    rcases mem_union.mp h₁ with h₂|h₂
    · exact .inr (occupied_mono hsub (J.left.occupied h₂))
    rcases mem_union.mp h₂ with h₃|h₃
    · exact .inr (occupied_mono hsub (J.right.occupied h₃))
    simp only [W,mem_insert,mem_singleton] at h₃
    grind only
  · intro e he hea hem heA
    have hec : e ∈ core (F \ C.B) :=
      mem_biUnion.mpr ⟨_,C.single_ordinary J.left.single,by simpa using he⟩
    have heR : e ∉ R := fun heR => hem (J.left.only_single heR hec)
    have heU := J.cross_free h he
    have heb : e ≠ b := fun heq => disjoint_left.mp (J.separate h) he (heq.symm ▸ J.second)
    have her : e ≠ r := fun heq => hr (heq ▸ IsFeasible.single_sub hs he)
    exact (hmiss (hsd he) heA).elim heR fun hh => hh.elim heU fun hm =>
      hm.elim hea fun ho => ho.elim heb her
  · intro f hf hfb hfn hfA
    have hfc : f ∈ core (F \ C.B) :=
      mem_biUnion.mpr ⟨_,C.single_ordinary J.right.single,by simpa using hf⟩
    have hfU : f ∉ U := fun hfU => hfn (J.right.only_single hfU hfc)
    have hfR := J.flip.cross_free h hf
    have hfa : f ≠ a := fun heq => disjoint_right.mp (J.separate h) hf (heq.symm ▸ J.first)
    have hfr : f ≠ r := fun heq => hr (heq ▸ IsFeasible.single_sub ht hf)
    exact (hmiss (htd hf) hfA).elim hfR fun hh => hh.elim hfU fun hm =>
      hm.elim hfa fun ho => ho.elim hfb hfr

end GuardPair
end Tuza.ColorPlan
