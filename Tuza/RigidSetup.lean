import Tuza.Repeated

/-!
# The ordinary choice exchange in Lemma 4.2

The three incoming triangles share no edges, and the closing of the
released base meets none of them. If a closing and two ordinary spokes
on different books cannot all be freed, one of those two books must
block the closing together with its own spoke.
-/

namespace Tuza
open Finset Sym2

section Packing

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {P T U : Finset (Sym2 V)}
    {x y z d : V} {e f r w t : Sym2 V} {b : PageGroup (Sym2 V)}

/-- Disjointness and closing avoidance for the three triangles inserted
by the rigidity exchange, after exposing both red edges. -/
theorem IsOptimal.rigid_setup (h : IsOptimal (triangles G) F)
    (hs : {tri x y z} ∈ F) (hp : {P} ∈ F) (hpne : P ≠ tri x y z)
    (hR : tri x y d ∈ triangles G)
    (hxn : s(x,d) ∉ core F) (hyn : s(y,d) ∉ core F)
    (hx : s(x,d) ∈ occupied F) (hy : s(y,d) ∈ occupied F)
    (ht : T ∈ triangles G) (hu : U ∈ triangles G)
    (hT : T = {s(x,z),f,r}) (hU : U = {s(y,z),w,t})
    (hw : w ∈ P) (hr : r ∉ occupied F) (ht' : t ∉ occupied F) (hrt : r ≠ t)
    (hb : b ∈ books F) (hf : f ∈ fixedEdges b) (he : e ∈ closings G b) :
    Disjoint T U ∧ Disjoint T (tri x y d) ∧ Disjoint U (tri x y d) ∧
      e ∉ T ∧ e ∉ U ∧ e ∉ tri x y d := by
  obtain ⟨hbF,hbc⟩ := mem_filter.mp hb
  have hsb : {tri x y z} ≠ b := by rintro rfl; simp at hbc
  have hpb : {P} ≠ b := by rintro rfl; simp at hbc
  have hds : Disjoint (tri x y z) (support b) := by
    rw [← support_singleton (tri x y z)]
    exact h.feasible.disjoint hs hbF hsb
  have hdP : Disjoint P (support b) := by
    rw [← support_singleton P]
    exact h.feasible.disjoint hp hbF hpb
  have hPS : Disjoint P (tri x y z) := by
    rw [← support_singleton P,← support_singleton (tri x y z)]
    exact h.feasible.disjoint hp hs (fun heq => hpne (singleton_injective heq))
  have hS := (h.feasible.valid _ hs).subset (mem_singleton_self (tri x y z))
  have hxy : s(x,y) ∈ tri x y z := by simp [tri]
  have hxz : s(x,z) ∈ tri x y z := by rw [Sym2.eq_swap]; simp [tri]
  have hyz : s(y,z) ∈ tri x y z := by simp [tri]
  have hmiss {Z a} (hZ : Z ∈ triangles G) (ha : a ∈ tri x y z) (haz : a ∈ Z) : e ∉ Z :=
    (h.feasible.valid _ hbF).closing_misses hbc hf he hS hds ht
      (by simp [hT]) hxz (by simp [hT]) hZ ha haz
  have hfS := disjoint_right.mp hds (fixed_subset _ hf)
  have hfP := disjoint_right.mp hdP (fixed_subset _ hf)
  have hwS := disjoint_left.mp hPS hw
  have hfc : f ∈ core F := mem_biUnion.mpr ⟨_,hbF,hf⟩
  have hwc : w ∈ core F := mem_biUnion.mpr ⟨_,hp,by simpa using hw⟩
  have hxc : s(x,z) ∈ core F := mem_biUnion.mpr ⟨_,hs,by simpa using hxz⟩
  have hyc : s(y,z) ∈ core F := mem_biUnion.mpr ⟨_,hs,by simpa using hyz⟩
  have hfo := core_subset F hfc
  have hwo := core_subset F hwc
  have hxo := core_subset F hxc
  have hyo := core_subset F hyc
  have hxyO := IsFeasible.single_sub hs hxy
  obtain ⟨h₁,h₂,h₃⟩ := tri_distinct hS
  have hz : s(x,z) ≠ s(y,z) := by simp only [Ne,Sym2.eq_iff]; grind only
  have hz' : s(x,z) ≠ s(x,y) := by simp only [Ne,Sym2.eq_iff]; grind only
  have hz'' : s(y,z) ≠ s(x,y) := by simp only [Ne,Sym2.eq_iff]; grind only
  have hchoice : tri x y d = {s(x,y),s(y,d),s(x,d)} := by
    rw [tri,Sym2.eq_swap (a := d) (b := x)]
  refine ⟨?_,?_,?_,hmiss ht hxz (by simp [hT]),hmiss hu hyz (by simp [hU]),
    hmiss hR hxy (by simp [tri])⟩
  all_goals
    refine disjoint_left.mpr ?_
    intro a ha ha'
    simp only [hT,hU,hchoice,mem_insert,mem_singleton] at ha ha'
    grind only

end Packing

section Blocking

variable {E : Type*} [DecidableEq E] {H : Finset (Finset E)}
    {F : GroupFamily E} {i j : PageGroup E} {e g₁ g₂ : E}

/-- A third request can obstruct two independently avoidable spokes
only on the book of one of those spokes. -/
theorem IsFeasible.rigid_blocker (h : IsFeasible H F)
    (he : e ∉ core F) (hg₁ : g₁ ∉ core F) (hg₂ : g₂ ∉ core F)
    (hi : i ∈ books F) (hj : j ∈ books F) (hne : i ≠ j)
    (h₁ : g₁ ∈ support i) (h₂ : g₂ ∈ support j) (hav : ¬Avoidable F {e,g₁,g₂}) :
    ∃ k ∈ books F, e ∈ support k ∧
      ((k = i ∧ (∀ t ∈ k, e ∈ t ∨ g₁ ∈ t)) ∨ (k = j ∧ (∀ t ∈ k, e ∈ t ∨ g₂ ∈ t))) := by
  unfold Avoidable at hav
  push Not at hav
  obtain ⟨k,hk,hh⟩ := hav
  have hall (t) (ht : t ∈ k) : e ∈ t ∨ g₁ ∈ t ∨ g₂ ∈ t := by
    obtain ⟨a,ha,hat⟩ := not_disjoint_iff.mp (hh t ht)
    simp only [mem_insert,mem_singleton] at ha
    grind only
  have forced {g} (hg : g ∉ core F) (hit : ∀ t ∈ k, e ∈ t ∨ g ∈ t) :
      e ∈ support k := by
    obtain ⟨t,ht,hgt⟩ := h.avoid_noncore hg k hk
    exact subset_support ht ((hit t ht).resolve_right (disjoint_singleton_left.mp hgt))
  have own₁ (t) (ht : t ∈ k) (hm : g₁ ∈ t) : k = i :=
    h.owner hk (mem_filter.mp hi).1 (subset_support ht hm) h₁
  have own₂ (t) (ht : t ∈ k) (hm : g₂ ∈ t) : k = j :=
    h.owner hk (mem_filter.mp hj).1 (subset_support ht hm) h₂
  obtain ⟨u,hu,heu⟩ := h.avoid_noncore he k hk
  rcases (hall u hu).resolve_left (disjoint_singleton_left.mp heu) with h₁|h₂
  · have hki := own₁ u hu h₁
    have hit (t) (ht : t ∈ k) : e ∈ t ∨ g₁ ∈ t :=
      (hall t ht).imp_right fun hor =>
        hor.resolve_right fun hm => hne (hki.symm.trans (own₂ t ht hm))
    exact ⟨k,hki.symm ▸ hi,forced hg₁ hit,.inl ⟨hki,hit⟩⟩
  · have hkj := own₂ u hu h₂
    have hit (t) (ht : t ∈ k) : e ∈ t ∨ g₂ ∈ t :=
      (hall t ht).imp_right fun hor =>
        hor.resolve_left fun hm => hne ((own₁ t ht hm).symm.trans hkj)
    exact ⟨k,hkj.symm ▸ hj,forced hg₂ hit,.inr ⟨hkj,hit⟩⟩

end Blocking
end Tuza
