import Tuza.Unused

/-! # From basic tips to exterior keys (§4.3)

The two short contacts of a fan share their red edge. On each fixed
demand, different basic tips give different keys and conversely.
-/

namespace Tuza
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {S : Finset (Sym2 V)}
    {a x y u v : V} {f g k l : Sym2 V}

/-- On a fixed edge the triangle determines its third vertex. -/
theorem tri_tip_inj (ht : tri x y u ∈ triangles G) (heq : tri x y u = tri x y v) :
    u = v := by
  have hm : s(x, u) ∈ tri x y v := heq ▸ tip_edge x y u
  have hh := endpoint_of_tri hm (by simp : u ∈ s(x, u))
  obtain ⟨_,hyu,hux⟩ := tri_distinct ht
  exact (hh.resolve_left hux).resolve_left hyu.symm

/-- Distinct tips force distinct red edges, even before checking the
colors of the three edges. -/
theorem tip_key_ne (ht : tri x y u ∈ triangles G) (hu : tri x y v ∈ triangles G)
    (hT : tri x y u = {s(x, y),f,k}) (hU : tri x y v = {s(x, y),g,l}) (hne : u ≠ v) :
    k ≠ l := by
  rintro rfl
  exact hne (tri_tip_inj ht (contact_of_same_red ht hu hT hU))

/-- A triangle on an edge of a single has another occupied edge. -/
theorem IsOptimal.single_side (h : IsOptimal (triangles G) F)
    (hs : {S} ∈ F) (he : s(x, y) ∈ S) (ht : tri x y u ∈ triangles G) :
    s(x, u) ∈ occupied F ∨ s(y, u) ∈ occupied F := by
  have h2 := h.single_two (triangles_triple G) hs he ht (by simp [tri])
  by_contra! hn
  have hsub : tri x y u ∩ occupied F ⊆ {s(x, y)} := by
    intro e hm
    simp only [mem_inter,tri_edges,mem_insert,mem_singleton] at hm ⊢
    grind only
  have hle := card_le_card hsub
  rw [card_singleton] at hle
  omega

namespace ColorPlan
variable (C : ColorPlan G F)

/-- A common tip on two edges of a single yields the same exterior
edge on both contacts. It joins the common vertex to the tip. -/
theorem fan_tips (h : IsOptimal (triangles G) F) (hs : {tri a x y} ∈ F)
    (h₁ : tri a x u ∈ triangles G) (h₂ : tri a y u ∈ triangles G)
    (h₁eq : tri a x u = {s(a, x),f,k}) (h₂eq : tri a y u = {s(a, y),g,l})
    (hf : f ∈ occupied (F \ C.B)) (hg : g ∈ occupied (F \ C.B))
    (hk : k ∉ extended G F) (hl : l ∉ extended G F) :
    k = s(a, u) ∧ l = s(a, u) := by
  have hx : s(a, x) ∈ occupied F := IsFeasible.single_sub hs (by simp [tri])
  have hy : s(a, y) ∈ occupied F := IsFeasible.single_sub hs (tip_edge _ _ _)
  have hS := (h.feasible.valid _ hs).subset (mem_singleton_self _)
  have ht : tri x y u ∈ triangles G := triangle_mem G
    (triangle_subset_edges G hS (by simp [tri] : s(x, y) ∈ _))
    (triangle_subset_edges G h₂ (by simp [tri] : s(y, u) ∈ _))
    (show G.Adj x u from triangle_subset_edges G h₁ (by simp [tri] : s(x, u) ∈ _)).symm
  have hau : s(a, u) ∉ occupied F := by
    intro hm
    rcases h.single_side hs (by simp [tri]) ht with hxu|hyu
    · have hmem : k ∈ tri a x u := by rw [h₁eq]; simp
      rw [tri_edges,mem_insert,mem_insert,mem_singleton] at hmem
      apply hk
      apply mem_union_left
      rcases hmem with rfl|rfl|rfl
      · exact hx
      · exact hxu
      · exact hm
    · have hmem : l ∈ tri a y u := by rw [h₂eq]; simp
      rw [tri_edges,mem_insert,mem_insert,mem_singleton] at hmem
      apply hl
      apply mem_union_left
      rcases hmem with rfl|rfl|rfl
      · exact hy
      · exact hyu
      · exact hm
  have ha₁ := tip_edge a x u
  have ha₂ := tip_edge a y u
  rw [h₁eq,mem_insert,mem_insert,mem_singleton] at ha₁
  rw [h₂eq,mem_insert,mem_insert,mem_singleton] at ha₂
  have hf' := in_old_support hf
  have hg' := in_old_support hg
  grind only

/-- On any fixed edge the basic tips and their exterior keys are in
one-to-one correspondence. One exterior hypothesis suffices. -/
theorem basic_tip_iff (hs : {S} ∈ F) (he : s(x, y) ∈ S)
    (ht : tri x y u ∈ triangles G) (hu : tri x y v ∈ triangles G)
    (hT : tri x y u = {s(x, y),f,k}) (hU : tri x y v = {s(x, y),g,l})
    (hg : g ∈ occupied (F \ C.B)) (hk : k ∉ extended G F) :
    k = l ↔ u = v := by
  rw [C.basic_triangle_iff hs he ht hu hT hU hg hk]
  exact ⟨tri_tip_inj ht,fun hh => by rw [hh]⟩

/-- A basic witness with both its tip and its key recorded. -/
def BasicTipKey (x y u : V) (k : Sym2 V) : Prop :=
  tri x y u ∈ triangles G ∧ k ∉ extended G F ∧
    ∃ f ∈ occupied (F \ C.B) \ bases (F \ C.B), tri x y u = {s(x, y),f,k}

def HasBasicTip (x y u : V) : Prop := ∃ k, C.BasicTipKey x y u k

variable {C}

theorem BasicTipKey.basic (hu : C.BasicTipKey x y u k) : C.BasicKey s(x, y) k := by
  obtain ⟨ht,hk,f,hf,hT⟩ := hu
  exact ⟨hk,f,hf,hT ▸ ht⟩

theorem BasicKey.tip (hk : C.BasicKey s(x, y) k) : ∃ u, C.BasicTipKey x y u k := by
  obtain ⟨hk,f,hf,ht⟩ := hk
  obtain ⟨a,b,c,_,_,_,heq⟩ := (mem_triangles G).mp ht
  have hxy : s(x, y) ∈ tri a b c := by rw [← heq]; simp
  obtain ⟨u,hform⟩ := page_form hxy
  have hU := heq.trans hform
  exact ⟨u,hU ▸ ht,hk,f,hf,hU.symm⟩

theorem BasicTipKey.ne (hu : C.BasicTipKey x y u k) (hv : C.BasicTipKey x y v l)
    (hne : u ≠ v) : k ≠ l := by
  obtain ⟨ht,_,_,_,hT⟩ := hu
  obtain ⟨ht',_,_,_,hU⟩ := hv
  exact tip_key_ne ht ht' hT hU hne

theorem BasicTipKey.eq_iff (hu : C.BasicTipKey x y u k) (hv : C.BasicTipKey x y v l)
    (hs : {S} ∈ F) (he : s(x, y) ∈ S) : k = l ↔ u = v := by
  obtain ⟨ht,hk,_,_,hT⟩ := hu
  obtain ⟨ht',_,_,hg,hU⟩ := hv
  exact C.basic_tip_iff hs he ht ht' hT hU (mem_sdiff.mp hg).1 hk

theorem BasicTipKey.fan (hx : C.BasicTipKey a x u k) (hy : C.BasicTipKey a y u l)
    (h : IsOptimal (triangles G) F) (hs : {tri a x y} ∈ F) :
    k = s(a, u) ∧ l = s(a, u) := by
  obtain ⟨ht,hk,_,hf,hT⟩ := hx
  obtain ⟨ht',hl,_,hg,hU⟩ := hy
  exact C.fan_tips h hs ht ht' hT hU (mem_sdiff.mp hf).1 (mem_sdiff.mp hg).1 hk hl

theorem Two.basic_keys (ht : Two (C.HasBasicTip x y)) : Two (C.BasicKey s(x, y)) := by
  obtain ⟨u,v,⟨k,hk⟩,⟨l,hl⟩,hne⟩ := ht
  exact ⟨k,l,hk.basic,hl.basic,hk.ne hl hne⟩

theorem Three.basic_keys (ht : Three (C.HasBasicTip x y)) : Three (C.BasicKey s(x, y)) := by
  obtain ⟨u,v,w,⟨k,hk⟩,⟨l,hl⟩,⟨m,hm⟩,huv,huw,hvw⟩ := ht
  exact ⟨k,l,m,hk.basic,hl.basic,hm.basic,hk.ne hl huv,hk.ne hm huw,hl.ne hm hvw⟩

theorem Two.basic_tips (ht : Two (C.BasicKey s(x, y))) (hs : {S} ∈ F) (he : s(x, y) ∈ S) :
    Two (C.HasBasicTip x y) := by
  obtain ⟨k,l,hk,hl,hne⟩ := ht
  obtain ⟨u,hu⟩ := hk.tip
  obtain ⟨v,hv⟩ := hl.tip
  exact ⟨u,v,⟨k,hu⟩,⟨l,hv⟩,fun heq => hne ((hu.eq_iff hv hs he).mpr heq)⟩

theorem Three.basic_tips (ht : Three (C.BasicKey s(x, y))) (hs : {S} ∈ F) (he : s(x, y) ∈ S) :
    Three (C.HasBasicTip x y) := by
  obtain ⟨k,l,m,hk,hl,hm,hkl,hkm,hlm⟩ := ht
  obtain ⟨u,hu⟩ := hk.tip
  obtain ⟨v,hv⟩ := hl.tip
  obtain ⟨w,hw⟩ := hm.tip
  exact ⟨u,v,w,⟨k,hu⟩,⟨l,hv⟩,⟨m,hw⟩,mt (hu.eq_iff hv hs he).mpr hkl,
    mt (hu.eq_iff hw hs he).mpr hkm,mt (hv.eq_iff hw hs he).mpr hlm⟩

variable (C)

/-- A common basic tip gives basic witnesses with the same key on
the two short edges. -/
theorem fan_basic_keys (h : IsOptimal (triangles G) F) (hs : {tri a x y} ∈ F)
    (hx : C.HasBasicTip a x u) (hy : C.HasBasicTip a y u) :
    C.BasicKey s(a, x) s(a, u) ∧ C.BasicKey s(a, y) s(a, u) := by
  obtain ⟨k,hk⟩ := hx
  obtain ⟨l,hl⟩ := hy
  obtain ⟨rfl,rfl⟩ := hk.fan hl h hs
  exact ⟨hk.basic,hl.basic⟩

/-- The tip formulation implies eligibility of both short edges.
Choosing which one may become latent requires separate conditions. -/
theorem fan_eligible (h : IsOptimal (triangles G) F) (hs : {tri a x y} ∈ F)
    (hx : C.HasBasicTip a x u) (hy : C.HasBasicTip a y u)
    (hlong : Three (C.HasBasicTip x y)) : C.Eligible s(a, x) ∧ C.Eligible s(a, y) := by
  obtain ⟨hk,hl⟩ := C.fan_basic_keys h hs hx hy
  obtain ⟨hax,hxy,hya⟩ := tri_distinct ((h.feasible.valid _ hs).subset (mem_singleton_self _))
  have he : s(x, y) ∈ tri a x y := by simp [tri]
  have hf : s(a, x) ∈ tri a x y := by simp [tri]
  have hg := tip_edge a x y
  have hef : s(x, y) ≠ s(a, x) := by rw [ne_eq,Sym2.eq_iff]; grind only
  have heg : s(x, y) ≠ s(a, y) := by rw [ne_eq,Sym2.eq_iff]; grind only
  have hfg : s(a, x) ≠ s(a, y) := by rw [ne_eq,Sym2.eq_iff]; grind only
  exact ⟨⟨_,hs,hf,_,he,_,hg,heg,hef,hfg.symm,.inr ⟨hlong.basic_keys,_,hl,hk⟩⟩,
    ⟨_,hs,hg,_,he,_,hf,hef,heg,hfg,.inr ⟨hlong.basic_keys,_,hk,hl⟩⟩⟩

end ColorPlan
end Tuza
