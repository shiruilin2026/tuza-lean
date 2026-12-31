import Tuza.ReservedPair

/-! # How many reserved marks can one neighboring tip exclude? -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z : V} (M : C.ThreeFrame E a b c x y z)
    (h : IsOptimal (triangles G) F) (hn : C.NoChords x y z)
variable {p q p' q' p'' q'' : V → Prop} {R T J : Finset (Sym2 V)} {r s : Sym2 V}
    {u v : V} {i : PageGroup (Sym2 V)}
variable {l m t : V} {k : Sym2 V}

theorem OpenTip.meets_zone (w : C.OpenTip a x u r) (hi : i ∈ C.B) (hr : r ∈ C.zone i) :
    OnGroup i a ∨ OnGroup i x := by
  rcases w.side with he|he
  · exact .inl (OpenTip.zone_end hi hr (by simp [he]))
  · exact .inr (OpenTip.zone_end hi hr (by simp [he]))

theorem Separate.failed (hs : ¬C.Separate r s) : ∃ i ∈ C.B, r ∈ C.zone i ∧ s ∈ C.zone i := by
  unfold Separate at hs
  push Not at hs
  exact hs

theorem Separate.other (hf : IsFeasible (triangles G) F) (hsep : C.Separate r k)
    (hi : i ∈ C.B) (hr : r ∈ C.zone i) (hs : s ∈ C.zone i) : C.Separate k s := by
  intro j hj hk hsj
  obtain rfl := zone_owner hf (mem_filter.mp (C.sub hi)).1 (mem_filter.mp (C.sub hj)).1 hs hsj
  exact hsep _ hi hr hk

/-- If there is a block conflict at the common terminal, a second
choice with the neighbor's tip would use precisely the conflicting
edge. -/
theorem ReservedFirst.avoid (A : C.ReservedFirst b a x) (hf : IsFeasible (triangles G) F)
    (w : C.OpenTip b z t s)
    (joint : ∀ i ∈ C.B, (OnGroup i b ∨ OnGroup i x) → (OnGroup i b ∨ OnGroup i z) →
      ¬OnGroup i z) :
    ∃ u r, C.OpenTip b x u r ∧ u ≠ t ∧ C.Separate r s := by
  obtain ⟨m,n,r,k,hm,hn,hmn,hsep,_⟩ := A.options hf
  have fallback {m n r k} (hm : C.OpenTip b x m r) (hn : C.OpenTip b x n k)
      (hsep : C.Separate r k) (hno : ¬C.Separate r s) :
      ∃ u r, C.OpenTip b x u r ∧ u ≠ t ∧ C.Separate r s := by
    obtain ⟨i,hi,hr,hs⟩ := Separate.failed hno
    refine ⟨n,k,hn,?_,Separate.other hf hsep hi hr hs⟩
    rintro rfl
    have hz := joint i hi (hm.meets_zone hi hr) (w.meets_zone hi hs)
    have he : s = s(b,n) :=
      w.side.resolve_right fun he => hz (OpenTip.zone_end hi hs (by simp [he]))
    obtain ⟨_,htag⟩ := w.classed
    have hd := tri_distinct hn.triangle
    have heq := hn.forced hf htag (by rw [he]; exact tip_edge _ _ _)
      (by rw [he,ne_eq,Sym2.eq_iff]; grind only)
    exact hsep i hi hr (heq ▸ hs)
  by_cases hr : C.Separate r s
  · by_cases hk : C.Separate k s
    · by_cases hmt : m = t
      · exact ⟨n,k,hn,hmt ▸ hmn.symm,hk⟩
      exact ⟨m,r,hm,hmt,hr⟩
    exact fallback hn hm hsep.flip hk
  exact fallback hm hn hsep hr

namespace ThreeFrame
include M h hn

theorem reserve_avoid (A : C.ReservedFirst b a x) (w : C.OpenTip b z t s) :
    ∃ u r, C.OpenTip b x u r ∧ u ≠ t ∧ C.Separate r s := by
  apply A.avoid h.feasible w
  intro i hi hh _ hz
  have hd := M.nodup
  simp at hd
  rcases hh with hb|hx
  · have := M.one_per_block h.feasible hn hi (by simp) (by simp) hb hz
    grind only
  · have := M.one_per_block h.feasible hn hi (by simp) (by simp) hx hz
    grind only

theorem reserve_far {l' m' : V}
    (hl : s(l,m) ∈ tri a b x ∪ tri a c y ∪ tri b c z)
    (hl' : s(l',m') ∈ tri a b x ∪ tri a c y ∪ tri b c z)
    (hd : l ≠ l' ∧ l ≠ m' ∧ m ≠ l' ∧ m ≠ m')
    (w : C.OpenTip l m u r) (w' : C.OpenTip l' m' v s) : C.Separate r s := by
  intro i hi hr hs
  have h₁ : l ∈ [a,b,c,x,y,z] := endpoint hl (by simp)
  have h₂ : m ∈ [a,b,c,x,y,z] := endpoint hl (by simp)
  have h₃ : l' ∈ [a,b,c,x,y,z] := endpoint hl' (by simp)
  have h₄ : m' ∈ [a,b,c,x,y,z] := endpoint hl' (by simp)
  rcases w.meets_zone hi hr with hp|hp <;> rcases w'.meets_zone hi hs with hq|hq
  · exact hd.1 (M.one_per_block h.feasible hn hi h₁ h₃ hp hq)
  · exact hd.2.1 (M.one_per_block h.feasible hn hi h₁ h₄ hp hq)
  · exact hd.2.2.1 (M.one_per_block h.feasible hn hi h₂ h₃ hp hq)
  · exact hd.2.2.2 (M.one_per_block h.feasible hn hi h₂ h₄ hp hq)

end ThreeFrame
end Tuza.ColorPlan
