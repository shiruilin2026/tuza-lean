import Tuza.OrdinaryEntry

/-! # Obtaining both designations at a paired-tip single (§14) -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k l m r : Sym2 V} {a x y z u v w : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable {p q t : Sym2 V}

theorem Primary.label (A : C.Primary s(a,x) p s(a,u)) (hx : C.basicTips a x = {u}) :
    p = s(x,u) ∧ tri a x u ∈ triangles G := by
  have he := short_unique hx A.basic
  have ht := he ▸ A.triangle
  have hw : s(x,u) ∈ ({s(a,x),p,s(a,u)} : Finset _) := by rw [he]; simp [tri]
  have hn := tri_distinct ht
  rw [mem_insert,mem_insert,mem_singleton] at hw
  have h₁ : s(x,u) ≠ s(a,x) := by rw [ne_eq,Sym2.eq_iff]; grind only
  have h₂ : s(x,u) ≠ s(a,u) := by rw [ne_eq,Sym2.eq_iff]; grind only
  exact ⟨((hw.resolve_left h₁).resolve_right h₂).symm,ht⟩

include h

theorem paired_spokes (D : C.ThreeLists (tri a x y) s(x,y) s(a,x) s(a,y) r r)
    (A : C.Primary s(a,x) p r) (B : C.Primary s(a,y) q r)
    (hp : C.OrdinarySpoke p) (hq : C.OrdinarySpoke q) :
    C.SingleListAt (tri a x y) s(x,y) := by
  obtain ⟨u,rfl,hx,hy⟩ := D.fixed_pair h
  obtain ⟨rfl,ht⟩ := A.label hx
  obtain ⟨rfl,hu⟩ := B.label hy
  obtain ⟨P,hP,hf,hn⟩ := hp
  obtain ⟨Q,hQ,hg,hm⟩ := hq
  have W : C.SpokeFan a x y u P Q := ⟨D.single,A.outer,hP,hQ,hf,hg,hn,hm,ht,hu⟩
  exact fun _ hw => W.long_single h hw

theorem paired_designations (D : C.ThreeLists (tri a x y) s(x,y) s(a,x) s(a,y) r r)
    (A : C.Primary s(a,x) p r) (B : C.Primary s(a,y) q r) :
    (SinglePartner F (tri a x y) {s(a,x),p,r} ∧ SinglePartner F (tri a x y) {s(a,y),q,r}) ∨
    ((∀ k, ¬C.BaseKey s(x,y) k) ∧
      (C.SingleListAt (tri a x y) s(x,y) ∨
       ((SinglePartner F (tri a x y) {s(a,x),p,r} ∨ SinglePartner F (tri a x y) {s(a,y),q,r}) ∧
         C.HasSingleContact (tri a x y) s(x,y)))) := by
  have hh := (C.two_basic_iff D.single D.long).mp D.wide
  rcases A.other h D.single D.first with ha|ha <;> rcases B.other h D.single D.second with hb|hb
  · exact .inr ⟨D.no_long_base h A ha,.inl (paired_spokes h D A B ha hb)⟩
  · exact .inr ⟨D.no_long_base h A ha,.inr ⟨.inr hb,
      A.spoke_long h D.single D.first D.long hh (D.short_one h) ha⟩⟩
  · exact .inr ⟨D.flip.no_long_base h B hb,.inr ⟨.inl ha,
      B.spoke_long h D.single D.second D.long hh (D.flip.short_one h) hb⟩⟩
  exact .inl ⟨ha,hb⟩

theorem no_base_head (hf : ∀ k, ¬C.BaseKey e k)
    {K : C.BlockKit} {c : V → Bool} {σ : C.B → Fin 3}
    (I : C.Incidence S T e k) (hn : ¬K.secured true σ c T) : T ∈ C.basicTriangles e := by
  obtain ⟨g,hg,t,htag,hm,heq⟩ := I.2.2.2.2
  have he := (I.unpaid hn).1
  have hc : Cut.same c g = false := Bool.eq_false_iff.mpr
    fun hh => hn ⟨g,by simp [heq],.inl ⟨hg,hh⟩⟩
  rcases htag with ht'|hm'
  · have hh := C.tag_exterior ht' hm
    subst t
    apply I.from_basic
    obtain ⟨f,hf',r,hr,hred,ht⟩ := (C.incidence_key I).resolve_right (hf _)
    rw [C.exterior_tag hr ht'] at ht
    exact ⟨ht',f,hf',ht⟩
  have hh := K.paid_head h.feasible σ hm' (Trial.red_same (heq ▸ I.1) he hc)
  exact False.elim (hn ⟨t,by simp [heq],.inr hh⟩)

end
end Tuza.ColorPlan
