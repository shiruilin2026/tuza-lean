import Tuza.RouteTail
import Tuza.TripleReduction

/-! # Recording the exterior contact on each designated short list -/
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

variable {U Z : Finset (Sym2 V)}

def OpenTriad (G : SimpleGraph V) (F : GroupFamily (Sym2 V)) (T : Finset (Sym2 V)) :=
  ∃ r ∈ T, r ∉ extended G F

theorem open_basic (H : T ∈ C.basicTriangles e) : OpenTriad G F T := by
  obtain ⟨_,_,_,r,hr,rfl⟩ := C.mem_basicTriangles.mp H
  exact ⟨r,by simp,hr⟩

theorem Primary.open_triad (A : C.Primary e f r) : OpenTriad G F {e,f,r} :=
  ⟨r,by simp,A.outer⟩

def OuterDesignations (C : ColorPlan G F) (S : Finset (Sym2 V)) : Prop :=
  (∃ T U, C.PatternP S T U ∧ OpenTriad G F T ∧ OpenTriad G F U) ∨
  (∃ T, C.PatternO S T ∧ OpenTriad G F T) ∨
  (∃ T U W Z e r, C.PatternM S T U W Z e r ∧ C.AtM S e ∧ OpenTriad G F T)

theorem OuterDesignations.real (H : C.OuterDesignations S) : C.RealDesignations S := by
  rcases H with ⟨_,_,A,_⟩|⟨_,A,_⟩|⟨_,_,_,_,_,_,A,B,_⟩
  · exact .inl ⟨_,_,A⟩
  · exact .inr (.inl ⟨_,A⟩)
  exact .inr (.inr ⟨_,_,_,_,_,_,A,B⟩)

private theorem four (A : C.PayTogether T U r) (B : C.PayTogether W Z t)
    (hT : OpenTriad G F T) (hU : OpenTriad G F U) (hW : OpenTriad G F W) (hZ : OpenTriad G F Z)
    (hd : SinglePartner F S T ∨ SinglePartner F S U ∨ SinglePartner F S W ∨ SinglePartner F S Z)
    (H : ∀ ⦃R g k⦄, C.Incidence S R g k → R = T ∨ R = U ∨ R = W ∨ R = Z) :
    C.OuterDesignations S := by
  have step {T U W Z r t} (A : C.PayTogether T U r) (B : C.PayTogether W Z t)
      (ht : SinglePartner F S T) (ho : OpenTriad G F T)
      (H : ∀ ⦃R g k⦄, C.Incidence S R g k → R = T ∨ R = U ∨ R = W ∨ R = Z) :
      C.OuterDesignations S := .inr (.inl ⟨_,⟨ht,_,_,_,_,_,A,B,H⟩,ho⟩)
  rcases hd with hh|hh|hh|hh
  · exact step A B hh hT H
  · apply step A.flip B hh hU
    intro R g k I
    have := H I; tauto
  · apply step B A hh hW
    intro R g k I
    have := H I; tauto
  apply step B.flip A hh hZ
  intro R g k I
  have := H I; tauto

include h

private theorem two_at (hs : {S} ∈ F) (he : e ∈ S) (hf : f ∈ S) (hl : C.basicSize e = 2)
    (H : C.StableList S e) (A : C.SingleListAt S e)
    (hh : ∀ ⦃R g k⦄, C.Incidence S R g k → g = e ∨ g = f) : C.OuterDesignations S := by
  obtain ⟨T,U,X,Y,hl,D⟩ := list_payment h hs he hl
  have hT := open_basic (show T ∈ C.basicTriangles e by simp [hl])
  have hU := open_basic (show U ∈ C.basicTriangles e by simp [hl])
  refine .inl ⟨T,U,⟨A _ (by rw [hl]; simp),A _ (by rw [hl]; simp),f,e,triangle_subset_edges G
    ((h.feasible.valid _ hs).subset (mem_singleton_self _)) hf,⟨X,Y,D⟩,?_⟩,hT,hU⟩
  intro R g k I
  rcases hh I with rfl|rfl
  · exact .inr (by simpa only [hl,mem_insert,mem_singleton] using H I)
  exact .inl rfl

private theorem pair_of_pairs (hs : {S} ∈ F) (he : e ∈ S) (hf : f ∈ S)
    (hl : C.basicSize e = 2) (hl' : C.basicSize f = 2)
    (A : C.StableList S e) (B : C.StableList S f)
    (hd : C.HasSingleContact S e ∨ C.HasSingleContact S f)
    (hh : ∀ ⦃R g k⦄, C.Incidence S R g k → g = e ∨ g = f) :
    C.OuterDesignations S := by
  obtain ⟨T,U,X,Y,he',D⟩ := list_payment h hs he hl
  obtain ⟨W,Z,L,M,hf',E⟩ := list_payment h hs hf hl'
  apply four (T := T) (U := U) (W := W) (Z := Z) (r := e) (t := f) ⟨X,Y,D⟩ ⟨L,M,E⟩
    (open_basic (show T ∈ C.basicTriangles e by simp [he']))
    (open_basic (show U ∈ C.basicTriangles e by simp [he']))
    (open_basic (show W ∈ C.basicTriangles f by simp [hf']))
    (open_basic (show Z ∈ C.basicTriangles f by simp [hf']))
  · rcases hd with ⟨R,hR,hd⟩|⟨R,hR,hd⟩
    · rw [he',mem_insert,mem_singleton] at hR
      rcases hR with rfl|rfl <;> tauto
    rw [hf',mem_insert,mem_singleton] at hR
    rcases hR with rfl|rfl <;> tauto
  intro R g k I
  rcases hh I with rfl|rfl
  · have H := A I
    rw [he',mem_insert,mem_singleton] at H
    tauto
  exact .inr (.inr (by simpa only [hf',mem_insert,mem_singleton] using B I))

private theorem as_M (D : C.AtM S e) (A : C.PayTogether T U r)
    (hT : OpenTriad G F T) (hU : OpenTriad G F U)
    (hs : {S} ∈ F) (he : e ∈ S) (hl : C.basicSize e = 2) (hb : ∀ k, ¬C.BaseKey e k)
    (hd : C.SingleListAt S e ∨
      ((SinglePartner F S T ∨ SinglePartner F S U) ∧ C.HasSingleContact S e))
    (H : ∀ ⦃R g k⦄, C.Incidence S R g k → R = T ∨ R = U ∨ g = e) :
    C.OuterDesignations S := by
  obtain ⟨W,Z,L,M,hlist,B⟩ := list_payment h hs he hl
  have he' := triangle_subset_edges G ((h.feasible.valid _ hs).subset (mem_singleton_self _)) he
  have step {T U W Z} (A : C.PayTogether T U r) (B : C.PayTogether W Z e)
      (ho : OpenTriad G F T) (L : C.basicTriangles e = {W,Z}) (hW : SinglePartner F S W)
      (hZT : SinglePartner F S Z ∨ SinglePartner F S T)
      (H : ∀ ⦃R g k⦄, C.Incidence S R g k → R = T ∨ R = U ∨ g = e) :
      C.OuterDesignations S := .inr (.inr ⟨_,_,_,_,_,_,⟨A,B,he',⟨hW,hZT⟩,H,hb,L⟩,D,ho⟩)
  have BW : C.PayTogether W Z e := ⟨_,_,B⟩
  rcases hd with h₁|⟨h₁,V,hV,h₃⟩
  · exact step A BW hT hlist (h₁ W (by rw [hlist]; simp)) (.inl (h₁ Z (by rw [hlist]; simp))) H
  have H' : ∀ ⦃R g k⦄, C.Incidence S R g k → R = U ∨ R = T ∨ g = e := by
    intro R g k I
    have := H I; tauto
  have hlist' := hlist.trans (pair_comm _ _)
  rw [hlist,mem_insert,mem_singleton] at hV
  rcases hV with rfl|rfl <;> rcases h₁ with h₁|h₁
  · exact step A BW hT hlist h₃ (.inr h₁) H
  · exact step A.flip BW hU hlist h₃ (.inr h₁) H'
  · exact step A BW.flip hT hlist' h₃ (.inr h₁) H
  exact step A.flip BW.flip hU hlist' h₃ (.inr h₁) H'

theorem ThreeLists.outer_actual (D : C.ThreeLists (tri o x y) s(x,y) s(o,x) s(o,y) k l)
    (weak : C.Weak (tri o x y)) : C.OuterDesignations (tri o x y) := by
  obtain ⟨p,A⟩ := D.left.primary
  obtain ⟨q,B⟩ := D.right.primary
  have hh {R g m} (I : C.Incidence (tri o x y) R g m) :
      R = {s(o,x),p,k} ∨ R = {s(o,y),q,l} ∨ g = s(x,y) := by
    have hg := I.2.2.1
    rw [tri,mem_insert,mem_insert,mem_singleton,Sym2.eq_swap (a := y) (b := o)] at hg
    rcases hg with rfl|rfl|rfl
    · exact .inl (A.singleton (D.short_one h) (D.short_fixed h I).2)
    · exact .inr (.inr rfl)
    exact .inr (.inl (B.singleton (D.flip.short_one h) (D.flip.short_fixed h I).2))
  by_cases hkl : k = l
  · subst l
    have P := A.payment h B D.single D.first D.second D.fg
    by_cases hp : SinglePartner F (tri o x y) {s(o,x),p,k} ∧
        SinglePartner F (tri o x y) {s(o,y),q,k}
    · refine .inl ⟨_,_,⟨hp.1,hp.2,s(x,y),k,triangle_subset_edges G
        ((h.feasible.valid _ D.single).subset (mem_singleton_self _)) D.long,⟨_,_,P⟩,?_⟩,
        A.open_triad,B.open_triad⟩
      intro R g m I
      have := hh I; tauto
    have hm : C.AtM (tri o x y) s(x,y) := by
      rcases A.other h D.single D.first with ha|ha
      · exact ⟨_,_,_,_,D,A,ha⟩
      exact ⟨_,_,_,_,D.flip,B,(B.other h D.single D.second).resolve_right fun hb => hp ⟨ha,hb⟩⟩
    obtain ⟨hb,hd⟩ := (paired_designations h D A B).resolve_left hp
    exact as_M h hm ⟨_,_,P⟩ A.open_triad B.open_triad D.single D.long (D.weak_long h weak) hb hd (fun _ _ _ => hh)
  obtain ⟨d,U⟩ := (D.both h hkl).1.primary
  obtain ⟨t,V⟩ := (D.both h hkl).2.primary
  have H := U.both V D.single D.long hkl (D.long_two h hkl)
  have P := A.payment h U D.single D.first D.long D.ef.symm
  have Q := B.payment h V D.single D.second D.long D.eg.symm
  refine four ⟨_,_,P⟩ ⟨_,_,Q⟩ A.open_triad U.open_triad B.open_triad V.open_triad ?_ ?_
  · rcases D.designation h with ⟨T,hT,ht⟩|⟨T,hT,ht⟩
    · rw [A.singleton (D.short_one h) hT] at ht
      exact .inl ht
    rw [H,mem_insert,mem_singleton] at hT
    rcases hT with rfl|rfl <;> tauto
  intro R g m I
  rcases hh I with hR|hR|rfl
  · exact .inl hR
  · exact .inr (.inr (.inl hR))
  have hR := D.long_fixed h hkl I
  rw [H,mem_insert,mem_singleton] at hR
  tauto

include hinj in
theorem OrderedLists.outer_actual (D : C.OrderedLists o x y) (hl : 2 ≤ C.basicSize s(x,y))
    (hw : 2 ≤ C.basicSize s(o,x) ∨ 1 ≤ C.basicSize s(o,y)) :
    C.Overlapping (tri o x y) ∨ C.OuterDesignations (tri o x y) := by
  rcases hw with hf|hw
  case inr =>
    obtain ⟨k,l,A⟩ := D.three h hl hw
    exact .inr (A.outer_actual h D.weak)
  obtain ⟨h₁,h₂,_⟩ := D.big_pair hf
  have he : s(o,x) ∈ tri o x y := by simp [tri]
  have hg : s(x,y) ∈ tri o x y := by simp [tri]
  have HH : ∀ ⦃R g k⦄, C.Incidence (tri o x y) R g k → g = s(o,x) ∨ g = s(x,y) := by
    intro R g k I
    have hh := I.2.2.1
    rw [tri,mem_insert,mem_insert,mem_singleton,Sym2.eq_swap (a := y) (b := o)] at hh
    rcases hh with h₃|h₃|h₃
    · exact .inl h₃
    · exact .inr h₃
    exact False.elim (D.empty_full h hinj hf ⟨R,k,h₃ ▸ I⟩)
  rcases D.two_pair h hf with ⟨A,B⟩|⟨A,B⟩|⟨A,B⟩
  · by_cases hd : Disjoint (C.basicTips o x) (C.basicTips y x)
    · exact .inr (pair_of_pairs h D.single he hg h₁ h₂ A B
        (disjoint_designation h D.single h₁ h₂ hd) HH)
    exact .inl (D.overlap h hinj hf A B hd)
  · exact .inr (two_at h D.single hg he h₂ A B fun _ _ _ I => (HH I).symm)
  exact .inr (two_at h D.single he hg h₁ A B HH)

end
end Tuza.ColorPlan

