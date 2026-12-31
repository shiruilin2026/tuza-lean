import Tuza.ThirdPartners
import Tuza.Assign

/-! # A certifying transversal and the exceptional long incidence (§17) -/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)


theorem SideBase.at_single (B : C.SideBase S f e a d r)
    (hf : IsFeasible (triangles G) F) (hs : {S} ∈ F) (ht : C.Tag r k) :
    C.Incidence S {e,a,r} e k := by
  have he := C.single_edge_blue hf hs B.edge
  have ha := B.call.blue hf
  refine ⟨B.triangle,?_,B.edge,he,a,ha,r,B.red,ht,rfl⟩
  obtain ⟨i,hi,hai⟩ := B.contact.partner
  obtain ⟨hi,hc⟩ := mem_filter.mp hi
  exact ⟨r,by simp,B.red,e,he,a,ha,rfl,_,C.single_ordinary hs,_,hi,
    by rintro rfl; simp at hc,by simpa using B.edge,hai⟩

theorem CommonContact.at_first (A : C.CommonContact S T f g r)
    (hf : IsFeasible (triangles G) F) (ht : C.Tag r k) : C.Incidence S {f,g,r} f k :=
  ⟨A.triad,A.contact hf,A.left,C.single_edge_blue hf A.first A.left,
    g,C.single_edge_blue hf A.second A.right,r,A.red,ht,rfl⟩

namespace ThirdGrowth
variable (A : C.ThirdGrowth S f g m r)
include A h

theorem certify (ht : C.Incidence S T f p) (hw : C.Incidence S W g q) (hr : C.Incidence S R m k)
    (hpq : p ≠ q) (hpk : p ≠ k) (hqk : q ≠ k) (hs : SinglePartner F S T) :
    C.Dispensable S T := by
  have hS := triangles_triple G S ((h.feasible.valid _ A.single).subset (mem_singleton_self _))
  have he : ({f,g,m} : Finset _) = S := eq_of_subset_of_card_le
    (insert_subset A.first (insert_subset A.second (singleton_subset_iff.mpr A.last)))
    (by simp [card_insert_of_notMem,A.fg,A.fm,A.gm,hS])
  let κ (i : S) := if i.val = f then p else if i.val = g then q else k
  let P (i : S) := if i.val = f then T else if i.val = g then W else R
  have hc (i : S) : (i.val = f ∧ κ i = p ∧ P i = T) ∨ (i.val = g ∧ κ i = q ∧ P i = W) ∨
      (i.val = m ∧ κ i = k ∧ P i = R) := by
    have hi : i.val ∈ ({f,g,m} : Finset _) := he.symm ▸ i.property
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with hi|hi|hi <;> simp [κ,P,hi,A.fg.symm,A.fm.symm,A.gm.symm]
  refine ⟨hs,P,κ,⟨?_,?_⟩,⟨f,A.first⟩,by simp [P]⟩
  · intro i j hij
    apply Subtype.ext
    have hi := hc i
    have hj := hc j
    grind only
  intro i
  rcases hc i with ⟨hi,hk,hh⟩|⟨hi,hk,hh⟩|⟨hi,hk,hh⟩ <;> rw [hi,hk,hh] <;> assumption

theorem dispensable_long (H : C.SideBase S f m a d s) (ho : s ∉ extended G F)
    (J : C.SideBase S f g b l t) (hk : C.Tag t k)
    (W : C.CommonContact S T f n p) (hp : C.Tag p q) (hq : q ≠ s) (hne : q ≠ k) :
    C.Dispensable S {f,n,p} :=
  A.certify h (W.at_first h.feasible hp) (J.at_single h.feasible A.single hk)
    (H.at_single h.feasible A.single (.inl ⟨ho,rfl⟩ : C.Tag s s)) hne hq
    (A.short_distinct h H ho J hk).2 ⟨T,W.second,W.ne.symm,not_disjoint_iff.mpr ⟨n,by simp,W.right⟩⟩

include hinj

/-- In the different-tip case, the long contact with the short basic
red has no dispensable incidence at its opposite end. -/
theorem different_required (H : C.SideBase S f m a d s) (ho : s ∉ extended G F)
    (hn : s ≠ r) (J : C.SideBase S f g b l t)
    (W : C.CommonContact S T f n r) : ¬ C.Dispensable T {f,n,r} := by
  obtain ⟨k,hk⟩ := C.tag_of_red J.red
  have hc := A.dispensable_long h H ho J hk W (.inl ⟨A.basic.1,rfl⟩ : C.Tag r r)
    hn.symm (A.short_distinct h H ho J hk).1.symm
  exact fun hd => W.ne (assign h hinj W.first W.second hc hd)

/-- When the red is shared with the third addition, every long
incidence outside J's class admits the displayed transversal. -/
theorem shared_required (H : C.SideBase S f m a d r) (J : C.SideBase S f g b l t)
    (hk : C.Tag t k) (W : C.CommonContact S T f n p) (hp : C.Tag p q) (hne : q ≠ k) :
    C.Dispensable S {f,n,p} ∧ ¬ C.Dispensable T {f,n,p} := by
  have hq : q ≠ r := by
    rintro rfl
    exact A.missed h (.inr (H.exterior A.basic.1).2)
      (.inl ⟨n,C.single_nonbase h.feasible W.second W.right,p,hp,W.triad⟩)
  have hc := A.dispensable_long h H A.basic.1 J hk W hp hq hne
  exact ⟨hc,fun hd => W.ne (assign h hinj W.first W.second hc hd)⟩

theorem shared_geometry (H : C.SideBase S f m a d r) (J : C.SideBase S f g b l t)
    (W : C.CommonContact S T f n t) (ht : t ∉ extended G F) :
    ∃ u v x w y z, S = tri u v x ∧ T = tri u w y ∧ f = s(u,v) ∧ g = s(v,x) ∧
      m = s(u,x) ∧ n = s(u,w) ∧ t = s(v,w) ∧ r = s(x,z) ∧ a = s(u,z) ∧ b = s(x,w) ∧
      C.SharedR u v x w y z d l := by
  have L := W.join ht
  obtain ⟨u,v,w,x,y,rfl,rfl,rfl,rfl,rfl,hn⟩ := L.shape h.feasible
  obtain rfl := (J.join_red hn).1
  obtain rfl := H.contact.side.resolve_right (Ne.symm A.gm)
  obtain ⟨z,rfl,rfl,rfl,Q⟩ := A.shared_shape h hinj H J L hn
  exact ⟨u,v,x,w,y,z,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,Q⟩

theorem shared_basic (H : C.SideBase S f m a d r) (J : C.SideBase S f g b l t)
    (W : C.CommonContact S T f n p) (hp : p ∉ extended G F) :
    (p = t ∨ C.Dispensable S {f,n,p}) ∧ ¬ C.Dispensable T {f,n,p} := by
  by_cases he : p = t
  · subst t
    obtain ⟨_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,Q⟩ :=
      A.shared_geometry h hinj H J W hp
    exact ⟨.inl rfl,Q.indispensable h hinj⟩
  obtain ⟨k,hk⟩ := C.tag_of_red J.red
  have hn : p ≠ k := by rintro rfl; exact he (C.exterior_tag hk hp).symm
  exact (A.shared_required h hinj H J hk W (.inl ⟨hp,rfl⟩ : C.Tag p p) hn).imp_left Or.inr

end ThirdGrowth
end Tuza.ColorPlan
