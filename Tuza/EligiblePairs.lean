import Tuza.OmittedSet

/-! # Uniqueness of the omission at one single

If two different edges at a single are eligible, both must be short
edges of a fan. They have the same exterior key. Thus the existing
uniqueness condition on selected keys implies one omission per single.
-/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S E : Finset (Sym2 V)}
    {e f g k l : Sym2 V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

include h hinj in
theorem Eligible.key_unique (L : C.Eligible g) (hk : C.AnyKey g k) (hl : C.AnyKey g l) :
    k = l := by
  obtain ⟨S,hs,hg,e,he,f,hf,hef,heg,hfg,hu⟩ := L
  rcases hu with hu|⟨ha,b,hb,hb'⟩
  · exact False.elim (C.unused h hinj hs he hf hg hef heg hfg hu ⟨_,hk⟩)
  exact ((C.fan_short h hs he hf hg hef heg hfg ha hb hb' hk).1).trans
    (C.fan_short h hs he hf hg hef heg hfg ha hb hb' hl).1.symm

include h hinj in
theorem Eligible.not_two (L : C.Eligible g) : ¬ Two (C.BasicKey g) := by
  rintro ⟨k,l,hk,hl,hne⟩
  exact hne (L.key_unique h hinj hk.any hl.any)

include h hinj in
private theorem other_demand (Lg : C.Eligible g) (Lf : C.Eligible f)
    (hs : {S} ∈ F) (hg : g ∈ S) (hf : f ∈ S) (hne : g ≠ f) :
    (∃ k, C.AnyKey f k) ∧ ((∃ k, C.AnyKey g k) → ∃ k, C.BasicKey g k ∧ C.BasicKey f k) := by
  obtain ⟨T,ht,hgt,e,he,d,hd,hed,heg,hdg,hu⟩ := Lg
  have heq : T = S := singleton_injective (h.feasible.owner ht hs
    (show g ∈ _ by simpa using hgt) (by simpa using hg))
  subst T
  have hS := triangles_triple G _ ((h.feasible.valid _ hs).subset (mem_singleton_self _))
  have heq : ({e,d,g} : Finset _) = S := eq_of_subset_of_card_le
    (insert_subset he (insert_subset hd (singleton_subset_iff.mpr hg)))
    (by simp [card_insert_of_notMem,hed,heg,hdg,hS])
  have hfm : f ∈ ({e,d,g} : Finset _) := heq.symm ▸ hf
  rw [mem_insert,mem_insert,mem_singleton] at hfm
  have hd' : f = d := by
    rcases hfm with rfl|hfd|hfg
    · apply False.elim
      apply Lf.not_two h hinj
      rcases hu with (⟨ha,_⟩|⟨ha,_⟩|⟨⟨i,j,_,hi,hj,_,hij,_⟩,_⟩)|⟨⟨i,j,_,hi,hj,_,hij,_⟩,_⟩
      · exact ha
      · exact ha
      · exact ⟨i,j,hi,hj,hij⟩
      · exact ⟨i,j,hi,hj,hij⟩
    · exact hfd
    · exact False.elim (hne hfg.symm)
  subst d
  rcases hu with hu|⟨_,k,hk,hk'⟩
  · refine ⟨?_,fun hk => False.elim (C.unused h hinj hs he hd hg hed heg hdg hu hk)⟩
    rcases hu with ⟨_,k,_,hk,_⟩|⟨_,⟨k,hk⟩,_⟩|⟨_,k,_,hk,_⟩ <;> exact ⟨k,hk.any⟩
  exact ⟨⟨k,hk.any⟩,fun _ => ⟨k,hk',hk⟩⟩

include h hinj in
theorem Eligible.paired (Lg : C.Eligible g) (Lf : C.Eligible f)
    (hs : {S} ∈ F) (hg : g ∈ S) (hf : f ∈ S) (hne : g ≠ f) :
    ∃ k, C.BasicKey g k ∧ C.BasicKey f k :=
  (other_demand h hinj Lg Lf hs hg hf hne).2 (other_demand h hinj Lf Lg hs hf hg hne.symm).1

include h hinj in
theorem OmittedSet.one (L : C.OmittedSet E) (S) (hs : {S} ∈ F) : (S ∩ E).card ≤ 1 := by
  apply card_le_one.mpr
  intro e he f hf
  obtain ⟨he,heE⟩ := mem_inter.mp he
  obtain ⟨hf,hfE⟩ := mem_inter.mp hf
  by_contra hne
  obtain ⟨k,hk,hk'⟩ := (L.eligible _ heE).paired h hinj (L.eligible _ hfE) hs he hf hne
  exact hne (L.unique _ heE _ hfE k hk hk')

end Tuza.ColorPlan
