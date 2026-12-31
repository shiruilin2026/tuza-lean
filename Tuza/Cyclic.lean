import Tuza.Basic

/-! # Cyclic orientation of a residual triangle -/
namespace Tuza
open Finset

theorem cyclic_triple {E : Type*} [DecidableEq E] {t : Finset E} (ht : t.card = 3)
    (N : E → E → Prop) (hn : ∀ e ∈ t, ∃ f ∈ t, N e f)
    (has : ∀ e ∈ t, ∀ f ∈ t, N e f → ¬N f e)
    (e : E) (he : e ∈ t) : ∃ f g, t = {e,f,g} ∧ N e f ∧ N f g ∧ N g e := by
  obtain ⟨f,hf,hef⟩ := hn e he
  obtain ⟨g,hg,hfg⟩ := hn f hf
  have hef' : e ≠ f := fun h => has e he f hf hef (by simpa [h] using hef)
  have hfg' : f ≠ g := fun h => has f hf g hg hfg (by simpa [h] using hfg)
  have heg' : e ≠ g := fun h => has e he f hf hef (by simpa [h] using hfg)
  have heq : t = {e,f,g} := (eq_of_subset_of_card_le
    (insert_subset he (insert_subset hf (singleton_subset_iff.mpr hg)))
    (by simp [ht,card_insert_of_notMem,hef',hfg',heg'])).symm
  refine ⟨f,g,heq,hef,hfg,?_⟩
  obtain ⟨u,hu,hgu⟩ := hn g hg
  rw [heq,mem_insert,mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl
  · exact hgu
  · exact False.elim (has _ hf _ hg hfg hgu)
  · exact False.elim (has _ hg _ hg hgu hgu)

end Tuza
