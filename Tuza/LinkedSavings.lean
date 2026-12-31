import Tuza.MultipleBits

/-! # Freshness and the saving event on the actual basic tip lists -/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open Tuza.Credits
open scoped BigOperators Classical
include h in
theorem basic_tip_fresh (hs : {S} ∈ F) (he : s(u,x) ∈ S) (ht : c ∈ C.basicTips u x)
    (ho : C.ExteriorOption s(u,x) s(x,y)) :
    ¬ OnGroup {S} c ∧ c ≠ y := by
  obtain ⟨k,H⟩ := C.mem_basicTips.mp ht
  obtain ⟨hT,hk,a,ha,htri⟩ := id H
  have h₀ : {s(u,x),a,k} ∈ triangles G := htri ▸ hT
  obtain ⟨hca,hck⟩ := H.openTip.ends htri
  refine ⟨C.tip_outside h.feasible hs he h₀ (k := k) (.inl ⟨hk,rfl⟩) hca hck,?_⟩
  rintro rfl
  obtain ⟨b,d,hb,hu⟩ := ho.triangle
  have hcb : c ∈ b := by
    obtain ⟨α,β,z,he',hb',hs',hh⟩ := named_contact hu rfl
    have h₁ := tri_distinct (show tri α β z ∈ triangles G from hh ▸ hu)
    rw [hb',Sym2.mem_iff]
    rw [Sym2.eq_iff] at he' hs'
    grind only
  have hh := (C.same_tip_tag h hs he he h₀ hu (.inl ⟨hk,rfl⟩) (.inl ⟨ho.1,rfl⟩)
    hca hck hcb (by simp)).1
  exact C.basic_not_base h hs he (hh ▸ H.basic) ho.2

namespace MultipleLengths
variable (A : C.MultipleLengths u v x)
include h A

theorem fresh (hy : C.ExteriorOption s(u,x) s(x,y)) (hy' : C.ExteriorOption s(v,x) s(x,y)) :
    ∀ c ∈ C.basicTips u x ∪ C.basicTips v x, c ∉ [u,v,x,y] := by
  intro c hc
  obtain ⟨hf,he,_⟩ := A.arms h
  have H : ¬OnGroup {tri u v x} c ∧ c ≠ y :=
    (mem_union.mp hc).elim (fun ht => basic_tip_fresh h A.single he ht hy)
      (fun ht => basic_tip_fresh h A.single hf ht hy')
  simp only [List.mem_cons,List.not_mem_nil]
  rintro (rfl|rfl|rfl|hcy|h₀)
  · exact H.1 ⟨_,by simpa using he,by simp⟩
  · exact H.1 ⟨_,by simpa using hf,by simp⟩
  · exact H.1 ⟨_,by simpa using he,by simp⟩
  · exact H.2 hcy
  exact h₀

theorem savings (D : C.DoubleLinked (tri u v x) s(v,x) s(u,x)) :
    ∃ y z, s(x,y) ≠ s(x,z) ∧
      C.ExteriorOption s(u,x) s(x,y) ∧ C.ExteriorOption s(v,x) s(x,y) ∧
      C.ExteriorOption s(u,x) s(x,z) ∧ C.ExteriorOption s(v,x) s(x,z) ∧
      (1/64 : ℚ) ≤ 𝔼 c : V → Bool, bit
        (twoSavingsEvent (G := G) (F := F) (C.basicTips u x ∪ C.basicTips v x) u v x y z c) := by
  have H (r) (hf : C.ExteriorOption s(v,x) r) (he : C.ExteriorOption s(u,x) r) :
      ∃ c, r = s(x,c) ∧ c ∉ [u,v,x] := by
    obtain ⟨_,_,_,_,P⟩ := linked_of_exterior D.first D.second D.diff.symm hf he
    have hs := A.single
    rw [← tri_rotate x u v] at hs P
    rw [eq_swap (a := v) (b := x),eq_swap (a := u) (b := x)] at P
    obtain ⟨c,hc,_,_,ho⟩ := P.shape h.feasible hs
    exact ⟨_,hc,by simp at ho ⊢; grind only⟩
  obtain ⟨r,s,⟨hf,he⟩,⟨hf',he'⟩,hne⟩ := D.both
  obtain ⟨y,rfl,hy⟩ := H _ hf he
  obtain ⟨z,rfl,hz⟩ := H _ hf' he'
  refine ⟨_,_,hne,he,hf,he',hf',savings_chance ?_ ?_ ?_⟩
  · have hn := tri_distinct ((h.feasible.valid _ A.single).subset (mem_singleton_self _))
    simp at hy hz ⊢
    rw [ne_eq,Sym2.eq_iff] at hne
    grind only
  · intro c hc
    have h₁ := A.fresh h he hf c hc
    have h₂ := A.fresh h he' hf' c hc
    simp at h₁ h₂ ⊢
    grind only
  refine (card_union_le ..).trans ?_
  rw [C.card_basicTips,C.card_basicTips,A.short,A.two]

end MultipleLengths
end Tuza.ColorPlan
