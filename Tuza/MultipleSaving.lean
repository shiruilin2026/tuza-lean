import Tuza.MultipleTail

/-! # The shared spoke payment with two inactive exterior additions (§16.1) -/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)


open Tuza.Tickets Tuza.Requests

include h in
theorem two_and_two (hs : {S} ∈ F) (he : e ∈ S) (hf : f ∈ S) (hne : e ≠ f)
    (ht : {e,a,r} ∈ triangles G) (hu : {f,b,r} ∈ triangles G)
    (hj : {e,p,s} ∈ triangles G) (hk : {e,q,t} ∈ triangles G)
    (hr : C.Tag r r) (hz : C.Tag s s) (hw : C.Tag t t) (hrs : r ≠ s)
    (hrt : r ≠ t) (hst : s ≠ t) :
    mass (fun c => act e a c ∧ act f b c ∧ ¬act e p c ∧ ¬act e q c) = 1/32 := by
  have hh := (two_and_extra h hs he hf hne ht hu hj hr hz hrs).2
  have hs' : mass (fun c => act e a c ∧ act f b c) = 1/8 := by
    apply Tuza.Requests.together ht hu
    intro hh
    have hm : e ∈ ({f,b,r} : Finset _) := by rw [← hh]; simp
    rw [mem_insert,mem_insert,mem_singleton] at hm
    rcases hm with hh|rfl|rfl
    · exact hne hh
    · exact C.tagged_partner_out h.feasible hs hf hu hr he
    exact C.tag_out h.feasible hr (IsFeasible.single_sub (C.single_ordinary hs) he)
  have h₁ := Tickets.partition (fun c => act e a c ∧ act f b c) (act e p)
  rw [show (fun c => (act e a c ∧ act f b c) ∧ act e p c) =
    (fun c => act e a c ∧ act e p c ∧ act f b c) by ext; tauto,hh,hs'] at h₁
  obtain ⟨x,y,z,rfl,rfl,rfl,hform⟩ := named_contact hk rfl
  have hz' := C.tip_outside h.feasible hs he hk hw (v := z) (by simp) (by simp)
  have hoff {q} (hq : q ∈ S) : z ∉ q :=
    fun hz => hz' ⟨q,by simpa using hq,hz⟩
  have hfix {q d k} (hq : q ∈ S) (ht : {q,d,k} ∈ triangles G) (hr : C.Tag k k)
      (hne : k ≠ s(y,z)) : Fixed z (act q d) := by
    apply act_fixed (hoff hq)
    intro hzd
    have hqr : q ≠ k := ne_of_mem_of_not_mem
      (IsFeasible.single_sub (C.single_ordinary hs) hq) (C.tag_out h.feasible hr)
    have hzr := (triangle_two_edges ht (by simp : d ∈ _) hzd
      (by simp : q ∈ _) (by simp : k ∈ _) hqr).resolve_left (hoff hq)
    exact hne (C.same_tip_tag h hs hq he ht hk hr hw hzd hzr (by simp) (by simp)).1
  have htest (c : V → Bool) : act s(x,y) a c →
      (¬act s(x,y) s(x,z) c ↔ spin x z true c) := by
    intro hc
    simp only [act,Simultaneous,hc.1,true_and,Cut.same_mk,spin]
    cases c x <;> cases c z <;> decide
  have heq : (fun c => act s(x,y) a c ∧ act f b c ∧ ¬act s(x,y) p c ∧ ¬act s(x,y) s(x,z) c) =
      (fun c => ((act s(x,y) a c ∧ act f b c) ∧ ¬act s(x,y) p c) ∧ spin x z true c) := by
    ext c
    by_cases hc : act s(x,y) a c
    · rw [htest c hc]; tauto
    simp [hc]
  have hzx : z ≠ x := fun heq => hoff he (by simp [heq])
  rw [heq,spin_half (((hfix he ht hr hrt).and (hfix hf hu hr hrt)).and
    (show Fixed z (fun c => ¬act s(x,y) p c) from fun c =>
      not_congr (hfix he hj hz hst c))) hzx true]
  linarith only [h₁]

namespace MultipleLengths
variable (A : C.MultipleLengths u v x)
include h A

theorem shared_discount (hc : 3 ≤ (C.baseTriangles s(u,x)).card)
    (hy : 2 ≤ (C.exteriorBases s(u,x)).card) :
    ∃ r a b p q s t, {s(u,x),a,r} ∈ C.basicTriangles s(u,x) ∧
      {s(v,x),b,r} ∈ C.basicTriangles s(v,x) ∧
      {s(u,x),p,s} ∈ C.exteriorBases s(u,x) ∧ {s(u,x),q,t} ∈ C.exteriorBases s(u,x) ∧
      s ≠ t ∧ mass (fun c => act s(u,x) a c ∧ act s(v,x) b c ∧
        ¬act s(u,x) p c ∧ ¬act s(u,x) q c) = 1/32 := by
  obtain ⟨hf,he,hef⟩ := A.arms h
  obtain ⟨z,H,K⟩ := A.shared h hc
  obtain ⟨a,ha,ht⟩ := H.2
  obtain ⟨b,hb,hu⟩ := K.2
  rw [← card_exteriorOptions A.single he] at hy
  obtain ⟨s,t,hs,ht',hne⟩ := one_lt_card_iff.mp hy
  have J := mem_exteriorOptions.mp hs
  have L := mem_exteriorOptions.mp ht'
  obtain ⟨p,d,hp,hp'⟩ := J.triangle
  obtain ⟨q,l,hq,hq'⟩ := L.triangle
  refine ⟨_,a,b,p,q,s,t,C.mem_basicTriangles.mpr ⟨ht,a,ha,_,H.1,rfl⟩,
    C.mem_basicTriangles.mpr ⟨hu,b,hb,_,K.1,rfl⟩,
    mem_exteriorBases.mpr ⟨C.mem_baseTriangles.mpr ⟨hp',_,_,_,hp,.inl J.1,rfl⟩,s,by simp,J.1⟩,
    mem_exteriorBases.mpr ⟨C.mem_baseTriangles.mpr ⟨hq',_,_,_,hq,.inl L.1,rfl⟩,t,by simp,L.1⟩,
    hne,?_⟩
  exact two_and_two h A.single he hf hef ht hu hp' hq' (.inl ⟨H.1,rfl⟩ : C.Tag _ _)
    (.inl ⟨J.1,rfl⟩) (.inl ⟨L.1,rfl⟩)
    (fun hh => C.basic_not_base h A.single he (hh ▸ H) J.2)
    (fun hh => C.basic_not_base h A.single he (hh ▸ H) L.2) hne

end MultipleLengths
end Tuza.ColorPlan
