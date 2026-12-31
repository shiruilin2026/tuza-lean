import Tuza.ConflictGeometry
import Tuza.Transit

/-! # Classification of pairs of competing demands (§3.2) -/

namespace Tuza.ColorPlan
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T A Y W : Finset (Sym2 V)} {u v w x y a b : V}
  {k q l e f : Sym2 V}

theorem joined_contact (h : IsFeasible (triangles G) F)
    (hs : {S} ∈ F) (ht : {T} ∈ F) (hne : S ≠ T)
    (he : C.Incidence S W e k) (hf : C.Incidence T W f l) :
    ∃ u v w x y : V, C.Joined S T W u v w x y k ∧
      e = s(u, v) ∧ f = s(u, w) ∧ k = l := by
  have hes := he.2.2.1
  have hft := hf.2.2.1
  have hst : Disjoint S T := by
    simpa using (show Disjoint (support {S}) (support {T}) from
      h.disjoint hs ht (by simpa using hne))
  have hef : e ≠ f := fun hh => disjoint_left.mp hst hes (hh ▸ hft)
  obtain ⟨u,v,w,hW,rfl,rfl⟩ := triangle_common_order he.1 he.demand_mem hf.demand_mem hef
  have hs' := (h.valid _ hs).subset (mem_singleton_self S)
  have ht' := (h.valid _ ht).subset (mem_singleton_self T)
  obtain ⟨d₁,d₂,d₃,_,_,_,rfl⟩ := (mem_triangles G).mp hs'
  obtain ⟨g₁,g₂,g₃,_,_,_,rfl⟩ := (mem_triangles G).mp ht'
  obtain ⟨x,hx⟩ := page_form hes
  obtain ⟨y,hy⟩ := page_form hft
  obtain ⟨hr,htag⟩ := he.red_third h (mem_sdiff.mp he.2.2.2.1).1
    (mem_sdiff.mp hf.2.2.2.1).1 (hW.trans (book_sides _ _ _))
  have htag' := hf.key_of_red h (by rw [hW]; simp [tri] : s(v, w) ∈ _) hr
  exact ⟨u,v,w,x,y,⟨hs,ht,hne,hx,hy,hW,he.1,hr,htag⟩,rfl,rfl,C.tag_unique h htag htag'⟩

/-- Distinct demands in one transversal give disjoint triangles, including
when one or both of their red edges are marked block edges. -/
theorem Transversal.separated {p : S → Finset (Sym2 V)} {κ : S → Sym2 V}
    (hp : C.Transversal S p κ) (h : IsOptimal (triangles G) F) (hs : {S} ∈ F)
    {i j : S} (hne : i ≠ j) : Disjoint (p i) (p j) := by
  choose f hf r hr _ heq using fun i => (hp.2 i).2.2.2.2
  obtain ⟨H,ho,hsub,hout,_⟩ := C.expose_transversal h hs hp hr heq
  have hi := C.transversal_injective h hs hp hr heq
  have hpack := (C.transversal_packing h hs hp hf hr heq ho hsub hout).1
  exact hpack.2 (mem_image_of_mem p (mem_univ i)) (mem_image_of_mem p (mem_univ j))
    (hi.ne hne)

namespace Joined

variable (J : C.Joined S T W u v w x y k)
include J

theorem outside_key (h : IsOptimal (triangles G) F)
    (ha : a = u ∨ a = v) (hb : b = u ∨ b = w) (hne : a ≠ b)
    (hA : C.Incidence S A s(a, x) q) (hY : C.Incidence T Y s(b, y) l)
    (hAW : Disjoint A W) (hYW : Disjoint Y W) (hk : q ≠ k)
    (hbad : ¬Disjoint A Y ∨ q = l) : C.Tag s(x, y) q ∧ C.Tag s(x, y) l := by
  have hedge (he : ¬Disjoint A Y) : C.Tag s(x, y) q ∧ C.Tag s(x, y) l := by
    obtain ⟨d,hda,hdy⟩ := not_disjoint_iff.mp he
    obtain ⟨rfl,_,hq,hl⟩ := J.share_edge h ha hb hne hA hY hAW hYW hda hdy
    exact ⟨hq,hl⟩
  rcases hbad with he | rfl
  · exact hedge he
  have ham := hA.demand_mem
  have hym := hY.demand_mem
  obtain ⟨hta,_,_,_,_,_,r,_,hr,heq⟩ := hA
  obtain ⟨hty,_,_,_,_,_,r',_,hr',heq'⟩ := hY
  have hra : r ∈ A := by simp [heq]
  have hry : r' ∈ Y := by simp [heq']
  rcases C.equal_keys hr hr' with rfl | ⟨i,hi,hri,hri'⟩
  · exact hedge (not_disjoint_iff.mpr ⟨_,hra,hry⟩)
  have hiq := C.tag_block h.feasible hi hri hr
  have hki : k ≠ C.extra i := fun he => hk (hiq.trans he.symm)
  obtain ⟨p,hp,hpr⟩ := common_vertex_in_triangle hta ham hra
  obtain ⟨t,ht,htr⟩ := common_vertex_in_triangle hty hym hry
  have hxy := J.shared_block h hi hki ha hb hne
    ⟨p,hp,block_endpoint (C.closes i hi).1 hri hpr⟩
    ⟨t,ht,block_endpoint (C.closes i hi).1 hri' htr⟩
  have htag : C.Tag s(x, y) q := .inr ⟨i,hi,hiq,hxy⟩
  exact ⟨htag,htag⟩

theorem candidate (h : IsOptimal (triangles G) F)
    {p : S → Finset (Sym2 V)} {κ : S → Sym2 V}
    (hp : C.Transversal S p κ) {s₀ i : S} (hs : s₀.val = s(u, v))
    (hw : p s₀ = W) (hk : κ s₀ = k) (hne : i ≠ s₀) :
    ∃ a : V, (a = u ∨ a = v) ∧ i.val = s(a, x) ∧ C.Incidence S (p i) s(a, x) (κ i) ∧
      Disjoint (p i) W ∧ κ i ≠ k := by
  have hi : i.val ≠ s₀.val := fun hh => hne (Subtype.ext hh)
  have hi' : κ i ≠ κ s₀ := hp.1.ne hne
  have haw : Disjoint (p i) W := by rw [← hw]; exact hp.separated h J.left hne
  have hkey : κ i ≠ k := hk ▸ hi'
  rw [hs] at hi
  have him : i.val ∈ tri u v x := (congrArg (fun A => i.val ∈ A) J.s).mp i.property
  rw [book_sides,mem_insert,mem_insert,mem_singleton] at him
  rcases him.resolve_left hi with he | he
  · exact ⟨u,.inl rfl,he,he ▸ hp.2 i,haw,hkey⟩
  · exact ⟨v,.inr rfl,he,he ▸ hp.2 i,haw,hkey⟩

end Joined
end Tuza.ColorPlan
