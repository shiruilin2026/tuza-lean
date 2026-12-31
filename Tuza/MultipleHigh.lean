import Tuza.MultipleTips

/-! # Exclusions at a long demand with many additions beside it (Lemma 16.1) -/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

namespace GuardLink
variable (J : C.GuardLink u v x w y) (hn : [u,v,w,x,y].Nodup)
    (X : C.MultipleHigh (tri u v x) s(u,v) e s(v,w))
include h J hn X

theorem lost_option (A : C.SideBase (tri u v x) s(u,v) e a d r)
    (B : C.SideContact (tri u w y) s(u,w) k b s)
    (hr : r ∉ extended G F) (hlost : ¬ Retained s(v,w) b s a r)
    (hb : b = s(α,c)) (hs : s = s(β,c)) (hk : k = s(α,β)) :
    (e = s(v,x) ∧ r = s(v,w)) ∨ (e = s(u,x) ∧ {e,a,r} = tri u x c) := by
  by_cases hrt : r = s(v,w)
  · subst r
    exact .inl ⟨(A.join_red hn).1,rfl⟩
  have he : e = s(v,x) → C.basicTriangles s(u,x) = ∅ := by
    intro he
    apply X.empty _ (tip_edge u v x)
    all_goals simp at hn; simp only [he,ne_eq,Sym2.eq_iff]; grind only
  obtain ⟨i,j,z,hij,ha,hr',ht⟩ := named_contact A.triangle rfl
  have hz := J.exterior_tip h hn A hr hrt he hij ha hr'
  have ha' : r = s ∨ a = b := by
    by_contra! h₀
    exact hlost ⟨hrt,h₀.1,h₀.2⟩
  have hu := A.contact.side
  have hv := B.side
  have hshape : e = s(u,x) ∧ z = c := by
    rw [hij] at hu
    rw [hk] at hv
    rw [ha,hr',hb,hs] at ha'
    rw [hij]
    clear * - hn hz ha' hu hv
    simp only [OffPriority,Sym2.eq_iff,List.mem_cons,List.not_mem_nil,
      List.nodup_cons,List.nodup_nil] at *
    grind (splits := 16) only
  refine .inr ⟨hshape.1,?_⟩
  rw [ht,hshape.2]
  rcases Sym2.eq_iff.mp (hij.symm.trans hshape.1) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact tri_swap ..

include hinj

theorem high_red (B : C.SideContact (tri u w y) s(u,w) k b s) (hs : s ∉ extended G F)
    (hb : C.OrdinarySpoke b ∨ ∃ l, C.Calls b l) : s = s(v,w) := by
  by_contra hst
  obtain ⟨α,β,c,hk,hb',hs',_⟩ := named_contact B.triangle rfl
  let Q := fun r => ∃ a d, C.SideBase (tri u v x) s(u,v) e a d r ∧ Retained s(v,w) b s a r
  have lost (r) (hr : C.ExteriorOption e r) (hq : ¬ Q r) :
      (e = s(v,x) ∧ r = s(v,w)) ∨ (e = s(u,x) ∧ ∃ a, {e,a,r} = tri u x c ∧
        a ∈ occupied (F \ C.B)) := by
    obtain ⟨a,d,A⟩ := hr.side X.edge X.other
    rcases J.lost_option h hn X A B hr.1 (fun hh => hq ⟨a,d,A,hh⟩) hb' hs' hk with H|⟨he,hu⟩
    · exact .inl H
    exact .inr ⟨he,_,hu,A.contact.occupied⟩
  have H : Two (fun r => C.ExteriorOption e r ∧ Q r) := by
    rcases X.many with hh|⟨hh,hbasic⟩
    · apply hh.keep_two
      intro r q hr hq hr' hq'
      have hne : s(u,x) ≠ s(v,x) := by simp at hn; rw [ne_eq,Sym2.eq_iff]; grind only
      rcases lost _ hr hr' with ⟨h₁,rfl⟩|⟨h₁,a,ha,_⟩ <;>
        rcases lost _ hq hq' with ⟨h₂,rfl⟩|⟨h₂,p,hp,hocc⟩
      · rfl
      · exact (hne (h₂.symm.trans h₁)).elim
      · exact (hne (h₁.symm.trans h₂)).elim
      have hm : r ∈ ({e,p,q} : Finset _) := by rw [hp,← ha]; simp
      rw [mem_insert,mem_insert,mem_singleton] at hm
      have hro : r ∉ occupied F := fun H => hr.1 (mem_union_left _ H)
      exact (hm.resolve_left (ne_of_mem_of_not_mem
        (IsFeasible.single_sub J.left X.edge) hro).symm).resolve_left
        (ne_of_mem_of_not_mem (in_old_support hocc) hro).symm
    have all (r) (hr : C.ExteriorOption e r) : Q r := by
      by_contra hq
      rcases lost _ hr hq with ⟨_,rfl⟩|⟨he,_⟩
      · exact C.basic_not_base h J.left X.edge hbasic hr.2
      subst e
      obtain ⟨_,_,_,ht⟩ := hbasic
      obtain ⟨z,hz,hz'⟩ := common_vertex_in_triangle ht (by simp : s(u,x) ∈ _) (by simp : s(v,w) ∈ _)
      rw [Sym2.mem_iff] at hz hz'
      simp at hn
      grind only
    obtain ⟨r,q,hr,hq,hne⟩ := hh
    exact ⟨r,q,⟨hr,all r hr⟩,⟨hq,all q hq⟩,hne⟩
  obtain ⟨r,q,⟨hr,_,_,A,ha⟩,⟨hq,_,_,A',ha'⟩,hne⟩ := H
  exact J.two_exterior h hinj A A' B hs hb hst ha ha' hr.1 hq.1 hne

end GuardLink

namespace MultipleHigh
variable (X : C.MultipleHigh S f e t) (J : C.PriorityJoin S T f g t)
include X J h hinj

theorem book_red (B : C.SideContact T g k b s) (hs : s ∉ extended G F)
    (hb : C.OrdinarySpoke b ∨ ∃ l, C.Calls b l) : s = t := by
  obtain ⟨_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,hn⟩ := J.shape h.feasible
  exact GuardLink.high_red h hinj J hn X B hs hb

theorem indispensable : ¬ C.Dispensable T {f,g,t} := by
  intro hd
  have W : C.CommonContact S T f g t :=
    ⟨J.left,J.right,fun he => disjoint_left.mp (J.separate h.feasible) J.first (he ▸ J.first),
      J.first,J.second,.inl J.outer,J.contact⟩
  have hb := W.guard_options h hinj J.outer hd X.edge X.other X.empty
  rw [← card_exteriorOptions J.left X.edge] at hb
  have ht : Two (C.ExteriorOption e) := by
    rcases X.many with ⟨a,b,_,ha,hb,_,hne,_⟩|⟨hh,_⟩
    · exact ⟨_,_,ha,hb,hne⟩
    exact hh
  obtain ⟨a,b,ha,hb',hne⟩ := ht
  exact hne (card_le_one.mp hb _ (mem_exteriorOptions.mpr ha) _ (mem_exteriorOptions.mpr hb'))

theorem no_L (L : C.PriorityL T g k r) : False := by
  have ht : Two (C.ExteriorOption e) := by
    rcases X.many with ⟨a,b,_,ha,hb,_,hne,_⟩|⟨hh,_⟩
    · exact ⟨_,_,ha,hb,hne⟩
    exact hh
  obtain ⟨a,ha,hne⟩ := ht.avoid t
  exact hne (J.flip.force_L_red h hinj L X.edge X.other ha)

theorem no_P (L : C.PriorityP T g) : False := by
  obtain ⟨_,he,hn,_,ha,hne⟩ := L.away h J.flip
  obtain ⟨_,_,A⟩ := ha.side he hn
  exact hne (X.book_red h hinj J A.contact ha.1 (.inr ⟨_,A.call⟩))

theorem no_BC (L : C.PriorityBC T g) : False := by
  obtain ⟨_,he,hn,hh⟩ := L.options
  obtain ⟨_,ha,hne⟩ := hh.avoid t
  obtain ⟨_,_,A⟩ := ha.side he hn
  exact hne (X.book_red h hinj J A.contact ha.1 (.inr ⟨_,A.call⟩))

end MultipleHigh
end Tuza.ColorPlan
