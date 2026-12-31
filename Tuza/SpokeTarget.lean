import Tuza.SpokeBlocked
import Tuza.JointInputs

/-! # A base and a spoke force an obstructing ordinary target -/
namespace Tuza
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {S T U : Finset (Sym2 V)}
    {e e' f g r z d : Sym2 V} {b k : PageGroup (Sym2 V)}

theorem IsOptimal.spoke_target (h : IsOptimal (triangles G) F) (hs : {S} ∈ F)
    (he : e ∈ S) (he' : e' ∈ S) (hne : e ≠ e')
    (ht : T ∈ triangles G) (hu : U ∈ triangles G)
    (hT : T = {e,f,r}) (hU : U = {e',g,z})
    (hr : r ∉ occupied F) (hz : z ∉ occupied F) (hrz : r ≠ z)
    (hb : b ∈ books F) (hf : f ∈ fixedEdges b) (hd : d ∈ closings G b)
    (hdf : d ∉ core F) (hg : g ∈ occupied F) (hgn : g ∉ core F) :
    ∃ k ∈ books F, d ∈ support k ∧ g ∈ support k ∧ d ∉ fixedEdges k ∧
      g ∉ fixedEdges k ∧ (∀ t ∈ k, d ∈ t ∨ g ∈ t) := by
  obtain ⟨hb,hbc⟩ := mem_filter.mp hb
  have hn : {S} ≠ b := by rintro rfl; simp at hbc
  have hds : Disjoint S (support b) := by
    rw [← support_singleton S]
    exact h.feasible.disjoint hs hb hn
  have hfout : f ∉ S := disjoint_right.mp hds (fixed_subset _ hf)
  have hgout : g ∉ S := fun hm => hgn (mem_biUnion.mpr ⟨_,hs,by simpa using hm⟩)
  have hfg : f ≠ g := fun hh => hgn (mem_biUnion.mpr ⟨_,hb,hh ▸ hf⟩)
  have hdis : Disjoint T U := by
    have heH := IsFeasible.single_sub hs he
    have heH' := IsFeasible.single_sub hs he'
    have hfH := support_subset_occupied hb (fixed_subset _ hf)
    refine disjoint_left.mpr ?_
    intro x hx hy
    rw [hT,mem_insert,mem_insert,mem_singleton] at hx
    rw [hU,mem_insert,mem_insert,mem_singleton] at hy
    grind only
  have hS := (h.feasible.valid _ hs).subset (mem_singleton_self S)
  have hmiss {Z x} (hZ : Z ∈ triangles G) (hx : x ∈ S) (hxz : x ∈ Z) : d ∉ Z :=
    (h.feasible.valid _ hb).closing_misses hbc hf hd hS hds ht
      (by simp [hT]) he (by simp [hT]) hZ hx hxz
  have hav := h.spoke_blocked hs (mem_filter.mpr ⟨hb,hbc⟩) hd hf ht hu hdis he he'
    hT hU hr hz (hmiss ht he (by simp [hT])) (hmiss hu he' (by simp [hU]))
  obtain ⟨k,hk,hdk,hgk,hall,_⟩ := h.feasible.blocked_at hdf hgn hav
  exact ⟨k,hk,hdk,hgk,fun hh => hdf (mem_biUnion.mpr ⟨_,(mem_filter.mp hk).1,hh⟩),
    fun hh => hgn (mem_biUnion.mpr ⟨_,(mem_filter.mp hk).1,hh⟩),hall⟩

end Tuza
