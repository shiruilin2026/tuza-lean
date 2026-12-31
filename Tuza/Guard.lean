import Tuza.GuardBranch

/-! # A full contact at a regular single is indispensable at the other single

Lemma 6.4 uses the dispensability predicate from the fair cut. Extract
its certifying transversal, label the common contact, and apply the
two incompatible conclusions about the location of its input target.
-/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {m : Sym2 V}

private theorem name_single {u v : V} (ht : T ∈ triangles G) (he : s(u,v) ∈ T) :
    ∃ y, T = tri u v y := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := (mem_triangles G).mp ht
  exact page_form he

/-- Lemma 6.4. A certificate of dispensability already includes the
contact, its incidence at T and the fact that it is a graph triangle. -/
theorem guard (C : ColorPlan G F) (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
    (L : C.Regular S m R) (ht : {T} ∈ F) (hne : S ≠ T)
    (hw : ¬ Disjoint W S) : ¬ C.Dispensable T W := by
  rintro ⟨hpartner,p,κ,hp,i₀,hp₀⟩
  obtain ⟨a,b,c,B⟩ := C.branch_at h ht hp hinj i₀ (by rwa [hp₀])
  have hsep : Disjoint S T := by
    simpa using (show Disjoint (support {S}) (support {T}) from
      h.feasible.disjoint L.single ht (by simpa using hne))
  have hrS : b i₀ ∉ S := fun he => C.red_out h.feasible (B.red i₀)
    (IsFeasible.single_sub (C.single_ordinary L.single) he)
  obtain ⟨e,hew,hes⟩ := not_disjoint_iff.mp hw
  rw [← hp₀,B.eq,mem_insert,mem_insert,mem_singleton] at hew
  have heq : e = a i₀ := (hew.resolve_left (fun he =>
    disjoint_left.mp hsep hes (he.symm ▸ i₀.property))).resolve_right (fun he => hrS (he ▸ hes))
  have haS : a i₀ ∈ S := heq ▸ hes
  have hform : p i₀ = {a i₀,i₀.val,b i₀} := (B.eq i₀).trans (insert_comm _ _ _)
  obtain ⟨u,v,w,huv,huw,hvw,hw'⟩ := named_contact (hp.2 i₀).1 hform
  have huv' : s(u,v) ∈ S := huv ▸ haS
  have huw' : s(u,w) ∈ T := huw ▸ i₀.property
  obtain ⟨x,hS⟩ := name_single ((h.feasible.valid _ L.single).subset (mem_singleton_self _)) huv'
  obtain ⟨y,hT⟩ := name_single ((h.feasible.valid _ ht).subset (mem_singleton_self _)) huw'
  subst S T
  have M : C.GuardAt (tri u v x) (tri u w y) m R s(u,v) s(u,w) s(v,w) (κ i₀) :=
    ⟨L,ht,hne,huv',huw',by rw [← huv,← huw,← hvw,← hform]; exact (hp.2 i₀).1,
      hvw ▸ B.tag i₀⟩
  exact M.no_branch h hinj B huw hw' hvw

/-- A full contact meeting a regular single is retained at the other
single, with its original class and demand. -/
theorem guard_retained (C : ColorPlan G F) (h : IsOptimal (triangles G) F)
    (hinj : C.DistinctInputs) (L : C.Regular S m R) (ht : {T} ∈ F) (hne : S ≠ T)
    (hw : ¬ Disjoint W S) {e k : Sym2 V} (hi : C.Incidence T W e k) : C.retained T e k :=
  ⟨W,hi,C.guard h hinj L ht hne hw⟩

end Tuza.ColorPlan
