import Tuza.ConflictPairs

/-!
# At most two conflicting pairs (§3.2)

The two transversals may have any kinds of partners on their remaining
demands. Disjointness within each transversal follows from optimality.
The count gives at least two admissible choices, before the comparison
of the selected sources' targets.
-/

namespace Tuza.ColorPlan
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T : Finset (Sym2 V)}
  {p : S → Finset (Sym2 V)} {q : T → Finset (Sym2 V)}
  {κ : S → Sym2 V} {ℓ : T → Sym2 V} {s₀ : S} {t₀ : T}

omit [Fintype V] in
/-- The Cartesian product of the two remaining demands at each single. -/
def candidatePairs (s₀ : S) (t₀ : T) := (univ.erase s₀) ×ˢ (univ.erase t₀)

omit [Fintype V] in
noncomputable def clashingPairs (p : S → Finset (Sym2 V)) (q : T → Finset (Sym2 V))
    (κ : S → Sym2 V) (ℓ : T → Sym2 V) (s₀ : S) (t₀ : T) : Finset (S × T) := by
  classical
  exact (candidatePairs s₀ t₀).filter fun ij =>
    ¬Disjoint (p ij.1) (q ij.2) ∨ κ ij.1 = ℓ ij.2

omit [Fintype V] in
theorem mem_clashingPairs {ij : S × T} :
    ij ∈ clashingPairs p q κ ℓ s₀ t₀ ↔
      (ij.1 ≠ s₀ ∧ ij.2 ≠ t₀) ∧ (¬Disjoint (p ij.1) (q ij.2) ∨ κ ij.1 = ℓ ij.2) := by
  classical
  simp [clashingPairs,candidatePairs]

variable (h : IsOptimal (triangles G) F) (hs : {S} ∈ F) (ht : {T} ∈ F)
  (hne : S ≠ T) (hp : C.Transversal S p κ) (hq : C.Transversal T q ℓ)
  (hw : p s₀ = q t₀)

include h hs ht hne hp hq hw in
/-- Away from ux paired with uy, every conflict has the class of xy
on both sides. The edge xy itself need not be red. -/
theorem classify_conflicts :
    ∃ u v w x y : V, C.Joined S T (p s₀) u v w x y (κ s₀) ∧
      s₀.val = s(u, v) ∧ t₀.val = s(u, w) ∧ κ s₀ = ℓ t₀ ∧
      ∀ ij ∈ clashingPairs p q κ ℓ s₀ t₀,
        (ij.1.val = s(u, x) ∧ ij.2.val = s(u, y)) ∨
        (C.Tag s(x, y) (κ ij.1) ∧ C.Tag s(x, y) (ℓ ij.2)) := by
  have hq₀ : C.Incidence T (p s₀) t₀.val (ℓ t₀) := by rw [hw]; exact hq.2 t₀
  obtain ⟨u,v,w,x,y,J,he,hf,hk⟩ :=
    joined_contact h.feasible hs ht hne (hp.2 s₀) hq₀
  refine ⟨u,v,w,x,y,J,he,hf,hk,?_⟩
  rintro ⟨i,j⟩ hij
  obtain ⟨⟨hi,hj⟩,hbad⟩ := mem_clashingPairs.mp hij
  obtain ⟨a,ha,hai,hA,hAW,hik⟩ := J.candidate h hp he rfl rfl hi
  obtain ⟨b,hb,hbj,hY,hYW,_⟩ := J.flip.candidate h hq hf hw.symm hk.symm hj
  by_cases hab : a = b
  · have hvw := (tri_distinct (show tri u v w ∈ triangles G by
      rw [← J.contact]; exact J.triangle)).2.1
    have hau : a = u := by grind only
    have hbu := hab.symm.trans hau
    exact .inl ⟨hau ▸ hai,hbu ▸ hbj⟩
  exact .inr (J.outside_key h ha hb hab hA hY hAW hYW hik hbad)

include h hs ht hne hp hq hw in
theorem conflict_count : (clashingPairs p q κ ℓ s₀ t₀).card ≤ 2 := by
  classical
  obtain ⟨u,_,_,x,y,_,_,_,_,hclass⟩ :=
    classify_conflicts h hs ht hne hp hq hw
  let A := clashingPairs p q κ ℓ s₀ t₀
  let common (ij : S × T) := ij.1.val = s(u, x) ∧ ij.2.val = s(u, y)
  have hfirst : (A.filter common).card ≤ 1 := by
    refine card_le_one.mpr fun a ha b hb => ?_
    obtain ⟨ha₁,ha₂⟩ := (mem_filter.mp ha).2
    obtain ⟨hb₁,hb₂⟩ := (mem_filter.mp hb).2
    exact Prod.ext (Subtype.ext (ha₁.trans hb₁.symm)) (Subtype.ext (ha₂.trans hb₂.symm))
  have hsecond : (A.filter fun ij => ¬common ij).card ≤ 1 := by
    refine card_le_one.mpr fun a ha b hb => ?_
    obtain ⟨haA,ha'⟩ := mem_filter.mp ha
    obtain ⟨hbA,hb'⟩ := mem_filter.mp hb
    obtain ⟨ha₁,ha₂⟩ := (hclass a haA).resolve_left ha'
    obtain ⟨hb₁,hb₂⟩ := (hclass b hbA).resolve_left hb'
    exact Prod.ext (hp.1 (C.tag_unique h.feasible ha₁ hb₁))
      (hq.1 (C.tag_unique h.feasible ha₂ hb₂))
  change A.card ≤ 2
  rw [← card_filter_add_card_filter_not common]
  exact Nat.add_le_add hfirst hsecond

include h hs ht in
theorem four_pairs (s₀ : S) (t₀ : T) : (candidatePairs s₀ t₀).card = 4 := by
  have hsc := triangles_triple G _ ((h.feasible.valid _ hs).subset (mem_singleton_self S))
  have htc := triangles_triple G _ ((h.feasible.valid _ ht).subset (mem_singleton_self T))
  rw [candidatePairs,card_product,card_erase_of_mem (mem_univ _),card_erase_of_mem (mem_univ _),
    card_univ,card_univ,Fintype.card_coe,Fintype.card_coe,hsc,htc]

include h hs ht hne hp hq hw in
theorem admissible_count :
    2 ≤ (candidatePairs s₀ t₀ \ clashingPairs p q κ ℓ s₀ t₀).card := by
  have hcount := conflict_count h hs ht hne hp hq hw
  have hfour := four_pairs h hs ht s₀ t₀
  have hsub : clashingPairs p q κ ℓ s₀ t₀ ⊆ candidatePairs s₀ t₀ :=
    filter_subset _ _
  rw [card_sdiff_of_subset hsub,hfour]
  omega

include h hs ht hne hp hq hw in
theorem admissible_pair :
    ∃ i ≠ s₀, ∃ j ≠ t₀, Disjoint (p i) (q j) ∧ κ i ≠ ℓ j := by
  classical
  have hcount := admissible_count h hs ht hne hp hq hw
  obtain ⟨⟨i,j⟩,hm⟩ := card_pos.mp ((by decide : 0 < 2).trans_le hcount)
  obtain ⟨hij,hnij⟩ := mem_sdiff.mp hm
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  have hne₁ := (mem_erase.mp hi).1
  have hne₂ := (mem_erase.mp hj).1
  have hh := fun he => hnij (mem_clashingPairs.mpr ⟨⟨hne₁,hne₂⟩,he⟩)
  exact ⟨i,hne₁,j,hne₂,not_not.mp (fun he => hh (.inl he)),fun he => hh (.inr he)⟩

end Tuza.ColorPlan
