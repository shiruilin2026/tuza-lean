import Tuza.OfferedPart

/-! # Removing the incidence opposite the two distinct base classes (§17)
On the different-tip list this saves a separate permission when the
additional contact is on either the short or the long demand. -/

namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {o u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open FullCut
variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
  {U : Bool → Edges V → Prop} {P Q : ℚ} {N M : ℕ}

namespace ThirdGrowth

variable {W : Edges V} (A : C.ThirdGrowth S f g m r) (H : C.SideBase S f m a d s)
    (ho : s ∉ extended G F) (hn : s ≠ r)
include A

theorem short_basic (B : C.Primary g p r) (ht : T ∈ C.basicTriangles g) : T = {g,p,r} := by
  obtain ⟨ht,w,hw,q,hq,rfl⟩ := C.mem_basicTriangles.mp ht
  obtain rfl := A.unique _ ⟨hq,w,hw,ht⟩
  exact contact_of_same_red ht B.triangle rfl rfl

theorem third_light (H : C.SideBase S f m a d s) (ho : s ∉ extended G F) :
    C.LightEligible S {m,a,s} := by
  refine ⟨m,A.last,mem_exteriorBases.mpr ⟨C.mem_baseTriangles.mpr
    ⟨H.triangle,_,_,_,H.call,H.red,rfl⟩,s,by simp,ho⟩,?_⟩
  rintro ⟨T,ht⟩
  obtain ⟨ht,b,hb,r,hr,rfl⟩ := C.mem_basicTriangles.mp ht.basic
  apply A.empty r
  exact ⟨hr,b,hb,ht⟩

include h
theorem location (he : e ∈ S) : e = f ∨ e = g ∨ e = m := by
  have hc := triangles_triple G _ ((h.feasible.valid _ A.single).subset (mem_singleton_self _))
  have heq : S = {f,g,m} := (eq_of_subset_of_card_le
    (insert_subset A.first (insert_subset A.second (singleton_subset_iff.mpr A.last)))
    (by simp [card_insert_of_notMem,A.fg,A.fm,A.gm,hc])).symm
  simpa only [heq,mem_insert,mem_singleton] using he

theorem certify_other (ht : C.Incidence S T f p) (hw : C.Incidence S W g q)
    (hr : C.Incidence S R m k) (hpq : p ≠ q) (hpk : p ≠ k) (hqk : q ≠ k)
    (hs : SinglePartner F S W) : C.Dispensable S W := by
  let κ (i : S) := if i.val = f then p else if i.val = g then q else k
  let π (i : S) := if i.val = f then T else if i.val = g then W else R
  have hc (i : S) : (i.val = f ∧ κ i = p ∧ π i = T) ∨ (i.val = g ∧ κ i = q ∧ π i = W) ∨
      (i.val = m ∧ κ i = k ∧ π i = R) := by
    rcases A.location h i.property with hi|hi|hi <;> simp [κ,π,hi,A.fg.symm,A.fm.symm,A.gm.symm]
  refine ⟨hs,π,κ,⟨?_,?_⟩,⟨g,A.second⟩,by simp [π,A.fg.symm]⟩
  · intro i j hij
    apply Subtype.ext
    have hi := hc i
    have hj := hc j
    grind only
  intro i
  rcases hc i with ⟨hi,hk,hh⟩|⟨hi,hk,hh⟩|⟨hi,hk,hh⟩ <;> rw [hi,hk,hh] <;> assumption

include H ho hn

theorem long_basic (B : C.Primary f p r) (Z : C.Primary f q s) (ht : T ∈ C.basicTriangles f) :
    T = {f,p,r} ∨ T = {f,q,s} := by
  obtain ⟨_,_,hk⟩ := A.different h (.inr (H.exterior ho).2) hn
  obtain ⟨ht,b,hb,t,ho',rfl⟩ := C.mem_basicTriangles.mp ht
  have hm := (C.mem_basicKeys (e := f) (k := t)).mpr ⟨ho',b,hb,ht⟩
  rw [hk,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl
  · exact .inl (contact_of_same_red ht B.triangle rfl rfl)
  exact .inr (contact_of_same_red ht Z.triangle rfl rfl)

theorem skip_short (J : C.SideBase S m f b l t) (B : C.Primary g p r)
    (I : C.Incidence S {g,p,r} g k) : C.Dispensable S {g,p,r} := by
  obtain rfl := C.tag_exterior A.basic.1 (I.key_of_red h.feasible (by simp) (.inl A.basic.1))
  obtain ⟨q,hq⟩ := C.tag_of_red J.red
  have hb : C.BaseKey f q := ⟨b,l,t,J.call,hq,J.red,J.triangle⟩
  obtain ⟨hr,hs,_⟩ := A.two_long h H ho hn
  exact A.certify_other h (J.at_single h.feasible A.single hq) I
    (H.at_single h.feasible A.single (.inl ⟨ho,rfl⟩ : C.Tag s s))
    (fun he => C.basic_not_base h A.single A.first hr (he ▸ hb))
    (fun he => C.basic_not_base h A.single A.first hs (he ▸ hb)) hn.symm
    (A.different_partners h H ho hn (.inr rfl) B.triangle B.partner)

theorem skip_long (J : C.SideBase S f g b l t) (B : C.Primary f p r)
    (I : C.Incidence S {f,p,r} f k) : C.Dispensable S {f,p,r} := by
  obtain rfl := C.tag_exterior A.basic.1 (I.key_of_red h.feasible (by simp) (.inl A.basic.1))
  obtain ⟨q,hq⟩ := C.tag_of_red J.red
  obtain ⟨hr,hs⟩ := A.short_distinct h H ho J hq
  exact A.certify h I (J.at_single h.feasible A.single hq)
    (H.at_single h.feasible A.single (.inl ⟨ho,rfl⟩ : C.Tag s s)) hr.symm hn.symm hs
    (A.different_partners h H ho hn (.inl rfl) B.triangle B.partner)

end ThirdGrowth
end
end Tuza.ColorPlan
