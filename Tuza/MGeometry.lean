import Tuza.YLedger
import Tuza.OptionInput
import Tuza.MultipleSpoke

/-! # The long designation at M (§14)
The third list and the two short lists are recorded before payment
choices. The unlisted short partner can be a single or a spoke. -/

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


structure MSpoke (C : ColorPlan G F) (T : Finset (Sym2 V)) (g k m b s : Sym2 V) : Prop where
  lists : C.ThreeLists T g k m s s
  short : C.Primary k b s
  ordinary : C.OrdinarySpoke b

def AtM (C : ColorPlan G F) (T : Finset (Sym2 V)) (g : Sym2 V) : Prop :=
  ∃ k m b s, C.MSpoke T g k m b s

namespace MSpoke
variable (B : C.MSpoke T g k m b s)
include B

theorem side : C.SideContact T g k b s := by
  obtain ⟨i,hi,hb,_⟩ := B.ordinary
  exact ⟨B.lists.first,B.lists.ef.symm,B.short.triangle,⟨i,hi,hb⟩,.inl B.short.outer⟩

theorem face (hf : IsFeasible (triangles G) F) : T = {k,m,g} := by
  symm
  refine eq_of_subset_of_card_le (by
    rw [insert_subset_iff,insert_subset_iff,singleton_subset_iff]
    exact ⟨B.lists.first,B.lists.second,B.lists.long⟩) ?_
  rw [triangles_triple G _ ((hf.valid _ B.lists.single).subset (mem_singleton_self _)),
    card_insert_of_notMem (by simp [B.lists.fg,B.lists.ef.symm]),card_pair B.lists.eg.symm]

include h

theorem apart : Apart s g := by
  obtain ⟨a,x,y,rfl,rfl,rfl,rfl⟩ := named_contact
    ((h.feasible.valid _ B.lists.single).subset (mem_singleton_self _)) (B.face h.feasible)
  obtain ⟨u,rfl,hx,hy⟩ := B.lists.fixed_pair h
  have hn := tri_distinct (B.short.label hx).2
  obtain ⟨q,Q⟩ := B.lists.right.primary
  have hn' := tri_distinct (Q.label hy).2
  intro z hz hz'
  rw [Sym2.mem_iff] at hz hz'
  grind only

theorem off_join (J : C.PriorityJoin S T f g t) : s ≠ t := by
  obtain ⟨p,hp,hp'⟩ := common_vertex_in_triangle J.contact
    (by simp : t ∈ _) (by simp : g ∈ _)
  exact fun he => B.apart h p (he.symm ▸ hp) hp'

theorem no_Y (J : C.PriorityJoin S T f g t) (A : C.FacesY f) : False := by
  obtain ⟨o,x,y,u,i,j,W,hij,rfl⟩ := A
  have H : C.FanJoin o x y u i j T g t := ⟨W,J.right,J.second,J.outer,J.contact⟩
  exact H.no_paired_long h hij B.lists ⟨_,B.short,B.ordinary⟩

include hinj in
theorem guard (J : C.PriorityJoin T S g f t) : ¬ C.Dispensable S {g,f,t} := by
  intro hd
  obtain ⟨e,he,hne,p,hp,ht⟩ := J.guard_spoke h hinj hd B.side B.ordinary B.short.outer
  have heq : C.BasicKey e t := ⟨J.outer,p,hp.nonbase,ht⟩
  rw [B.face h.feasible,mem_insert,mem_insert,mem_singleton] at he
  apply B.off_join h J.flip
  rcases he with rfl|rfl|rfl
  · exact (B.lists.short_only h heq.any).symm
  · exact (B.lists.flip.short_only h heq.any).symm
  exact False.elim (hne rfl)

end MSpoke

namespace PriorityJoin
variable (J : C.PriorityJoin S T f g t) (B : C.MSpoke T g k m b s)
include J h B

/-- The red paired at M is disjoint in vertices from the priority single.
The fixed-tip exclusion also rules out the priority single's third vertex. -/
theorem M_red_far (X : C.NoBasicOff S f) (he : e ∈ S) : Apart e s := by
  obtain ⟨u,v,w,x,y,rfl,rfl,rfl,rfl,rfl,hn⟩ := J.shape h.feasible
  obtain ⟨q,p,c,hk,hb,hs,_⟩ := named_contact B.short.triangle rfl
  have hc := J.fixed_tip_out h B.side hn X B.short.outer (B.off_join h J)
    (by simp [hb] : c ∈ _) (by simp [hs])
  have hp : p ≠ u ∧ p ≠ w :=
    ⟨fun hh => B.apart h p (by simp [hs]) (by simp [hh]),
      fun hh => B.apart h p (by simp [hs]) (by simp [hh])⟩
  have hy := endpoint_of_tri B.lists.first (by simp [hk] : p ∈ _)
  intro z hz hz'
  have hzS := endpoint_of_tri he hz
  rw [hs,Sym2.mem_iff] at hz'
  simp at hn
  grind only

/-- Equality of an option input with the short spoke would give
a basic spoke at the priority single. -/
theorem M_input_ne (A : C.SideBase S f e a d r) (Y : C.NoBasicSpoke S) : d ≠ b := by
  obtain ⟨u,v,w,x,y,rfl,rfl,rfl,rfl,rfl,hn⟩ := J.shape h.feasible
  rintro rfl
  obtain ⟨q,p,c,hk,hb,hs,_⟩ := named_contact B.short.triangle rfl
  have hqu : q ≠ u := fun hh => A.misses_single h.feasible J.left (by simp [hb] : q ∈ _)
    ⟨_,by simpa using J.first,by simp [hh]⟩
  have hpu : p ≠ u := fun hh => B.apart h p (by simp [hs]) (by simp [hh])
  have hpw : p ≠ w := fun hh => B.apart h p (by simp [hs]) (by simp [hh])
  have hk' := B.side.side
  rw [hk,OffPriority,Sym2.eq_iff,Sym2.eq_iff] at hk'
  have hqw : q = w := by grind only
  obtain ⟨z,hze,hza⟩ := common_vertex_in_triangle A.triangle
    (by simp : e ∈ _) (by simp : a ∈ _)
  obtain ⟨W,_⟩ := A.call.leg h.feasible hza (by simp [hb,← hqw] : w ∈ _)
  have hzv : z ≠ v := fun hh => C.red_out h.feasible (r := s(v,w)) (.inl J.outer)
    (hh ▸ (mem_sdiff.mp W.nonbase).1)
  have htri := (h.feasible.valid _ J.left).subset (mem_singleton_self _)
  exact Y.cone h.feasible J.left (triangle_ends htri A.edge J.first hze
    (by simp : v ∈ s(u,v)) hzv) W (triangle_subset_edges G J.contact (by simp)) J.outer

end PriorityJoin
end
end Tuza.ColorPlan
