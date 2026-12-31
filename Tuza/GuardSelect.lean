import Tuza.GuardTags

/-! # Witness selection for compatible choices (Lemma 6.2)

If a pair conflicts in class or partner, the demands meet at the
common vertex. A class conflict uses that vertex on the loose edge.
A partner conflict uses it on the partner instead. Thus the two
obstructions cannot rule out two different classes on the other demand.
-/
namespace Tuza.ColorPlan
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R U : Finset (Sym2 V)} {m n a b r k e f g p s l t q : Sym2 V}

/-- A loose witness with the partner, exposed edge and class displayed. -/
structure LooseWitness (C : ColorPlan G F) (e g s l : Sym2 V) : Prop where
  partner : g ∈ occupied (F \ C.B) \ bases (F \ C.B)
  tag : C.Tag s l
  triangle : {e,g,s} ∈ triangles G

theorem LooseKey.witness (hw : C.LooseKey e l) : ∃ g s, C.LooseWitness e g s l := by
  obtain ⟨g,hg,s,hs,ht⟩ := hw
  exact ⟨_,_,hg,hs,ht⟩

theorem LooseWitness.key (hw : C.LooseWitness e g s l) : C.LooseKey e l :=
  ⟨g,hw.partner,s,hw.tag,hw.triangle⟩

theorem LooseWitness.fixed_partner (A : C.LooseWitness e g s l)
    (B : C.LooseWitness e g t q) (h : IsFeasible (triangles G) F) : l = q := by
  have heq := partner_of_same_red
    (show {e,s,g} ∈ triangles G by rw [pair_comm s g]; exact A.triangle)
    (show {e,t,g} ∈ triangles G by rw [pair_comm t g]; exact B.triangle)
  exact C.tag_unique h A.tag (heq.symm ▸ B.tag)

namespace GuardPair
variable (J : C.GuardPair S T m n R U a b r k)
  (h : IsOptimal (triangles G) F) (he : e ∈ S) (hf : f ∈ T)
  (A : C.LooseWitness e g s l) (B : C.LooseWitness f p t q)
include J h he hf

include A B in
theorem shared_tag_end (hkl : k ≠ l) (hlq : l = q) :
    ∃ u ∈ e, u ∈ f ∧ u ∈ s := by
  obtain ⟨x,hxe,hxs⟩ := common_vertex_in_triangle A.triangle (by simp : e ∈ _) (by simp : s ∈ _)
  obtain ⟨y,hyf,hyt⟩ := common_vertex_in_triangle B.triangle (by simp : f ∈ _) (by simp : t ∈ _)
  have hxy : x = y := by
    by_contra hn
    obtain ⟨hG,ht⟩ := C.tag_join h.feasible A.tag (hlq.symm ▸ B.tag)
      (triangle_subset_edges G A.triangle (by simp)) hxs hyt hn
    exact hkl (J.cross_class h he hf hxe hyf hG ht)
  exact ⟨x,hxe,hxy.symm ▸ hyf,hxs⟩

include A B in
theorem shared_partner_end (hkl : k ≠ l) (hgp : g = p) :
    ∃ u ∈ e, u ∈ f ∧ u ∈ g := by
  subst p
  obtain ⟨x,y,z,rfl,rfl,rfl,_⟩ := named_contact A.triangle rfl
  obtain ⟨x',y',z',rfl,hxz,_,_⟩ := named_contact B.triangle rfl
  rcases Sym2.eq_iff.mp hxz with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact ⟨x,by simp,by simp [h₁],by simp⟩
  · exact False.elim (hkl (J.cross_class h he hf (by simp : y ∈ _)
      (by simp [h₂] : z ∈ _) (triangle_subset_edges G A.triangle (by simp)) A.tag))

include A in
theorem conflicts_exclusive
    (h₁ : ∃ u ∈ e, u ∈ f ∧ u ∈ s) (h₂ : ∃ v ∈ e, v ∈ f ∧ v ∈ g) : False := by
  obtain ⟨u,hue,huf,hus⟩ := h₁
  obtain ⟨v,hve,hvf,hvg⟩ := h₂
  have huv : u = v := by
    by_contra hn
    exact disjoint_left.mp (J.separate h.feasible)
      (triangle_ends ((h.feasible.valid _ J.left.single).subset (mem_singleton_self _))
        he he hue hve hn)
      (triangle_ends ((h.feasible.valid _ J.right.single).subset (mem_singleton_self _))
        hf hf huf hvf hn)
  subst v
  exact C.tip_outside h.feasible J.left.single he A.triangle A.tag hvg hus
    ⟨e,by simpa using he,hue⟩

include A in
/-- A fixed witness outside the common class is compatible with
some witness on the other demand. -/
theorem select_second (hkl : k ≠ l) (hfb : f ≠ b) (hfn : f ≠ n) :
    ∃ p t q, C.LooseWitness f p t q ∧ k ≠ q ∧ l ≠ q ∧ g ≠ p := by
  by_contra! hn
  have bad {p t q} (B : C.LooseWitness f p t q) (hkq : k ≠ q) : l = q ∨ g = p := by
    by_cases heq : l = q
    · exact .inl heq
    exact .inr (hn p t q B hkq heq)
  obtain ⟨q,hq,hqk⟩ := (J.right.lists f hf hfn).avoid k
  obtain ⟨p,t,B⟩ := hq.witness
  have hu : ∃ u ∈ e, u ∈ f := by
    rcases bad B hqk.symm with hlq|hgp
    · obtain ⟨u,hue,huf,_⟩ := J.shared_tag_end h he hf A B hkl hlq
      exact ⟨u,hue,huf⟩
    obtain ⟨u,hue,huf,_⟩ := J.shared_partner_end h he hf A B hkl hgp
    exact ⟨u,hue,huf⟩
  obtain ⟨u,hue,huf⟩ := hu
  obtain ⟨q',hq',hne⟩ := (J.right.lists f hf hfn).avoid q
  obtain ⟨p',t',B'⟩ := hq'.witness
  have hkq' : k ≠ q' := fun hh => J.flip.no_common_tag h hf he hfb huf hue (hh.symm ▸ hq')
  have hpp : p ≠ p' := by
    rintro rfl
    exact hne (B'.fixed_partner B h.feasible)
  rcases bad B hqk.symm with hlq|hgp <;> rcases bad B' hkq' with hlq'|hgp'
  · exact hne (hlq'.symm.trans hlq)
  · exact J.conflicts_exclusive h he hf A (J.shared_tag_end h he hf A B hkl hlq)
      (J.shared_partner_end h he hf A B' hkl hgp')
  · exact J.conflicts_exclusive h he hf A (J.shared_tag_end h he hf A B' hkl hlq')
      (J.shared_partner_end h he hf A B hkl hgp)
  · exact hpp (hgp.symm.trans hgp')

end GuardPair
end Tuza.ColorPlan
