import Tuza.MultipleSaving
import Tuza.DemandPayment
import Tuza.WeakPartners

/-! # Common red discount at two unchanged overlapping pairs (§14) -/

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
theorem common_pair_discount (hs : {S} ∈ F) (he : e ∈ S) (hf : f ∈ S) (hne : e ≠ f)
    (ht : {e,a,r} ∈ triangles G) (hu : {f,b,r} ∈ triangles G)
    (hj : {e,p,s} ∈ triangles G) (hk : {f,q,t} ∈ triangles G)
    (hr : C.Tag r r) (hz : C.Tag s s) (hw : C.Tag t t) (hrs : r ≠ s)
    (hrt : r ≠ t) :
    1/32 ≤ mass (fun c => act e a c ∧ act f b c ∧ ¬act e p c ∧ ¬act f q c) := by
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
  by_cases hst : s = t
  · subst t
    have H : (fun c => act e a c ∧ act f b c ∧ ¬act e p c ∧ ¬act f q c) =
        (fun c => (act e a c ∧ act f b c) ∧ ¬act e p c) := by
      ext c
      refine ⟨fun hc => ⟨⟨hc.1,hc.2.1⟩,hc.2.2.1⟩,?_⟩
      rintro ⟨⟨ha,hb⟩,hp⟩
      refine ⟨ha,hb,hp,fun hq => hp ?_⟩
      have hr' := Requests.red_same hk c hq
      have he' := ha.1
      obtain ⟨x,y,z,rfl,rfl,rfl,_⟩ := named_contact hj rfl
      simp only [act,Simultaneous,Cut.same_mk] at he' hr' ⊢
      cases ha : c x <;> cases hb : c y <;> cases hc : c z <;>
        simp [ha,hb,hc] at he' hr' ⊢
    rw [H]
    linarith only [h₁]
  obtain ⟨x,y,z,rfl,rfl,rfl,hform⟩ := named_contact hk rfl
  have hz' := C.tip_outside h.feasible hs hf hk hw (v := z) (by simp) (by simp)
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
    exact hne (C.same_tip_tag h hs hq hf ht hk hr hw hzd hzr (by simp) (by simp)).1
  have htest (c : V → Bool) : act s(x,y) b c →
      (¬act s(x,y) s(x,z) c ↔ spin x z true c) := by
    intro hc
    simp only [act,Simultaneous,hc.1,true_and,Cut.same_mk,spin]
    cases c x <;> cases c z <;> decide
  have heq : (fun c => act e a c ∧ act s(x,y) b c ∧ ¬act e p c ∧ ¬act s(x,y) s(x,z) c) =
      (fun c => ((act e a c ∧ act s(x,y) b c) ∧ ¬act e p c) ∧ spin x z true c) := by
    ext c
    by_cases hc : act s(x,y) b c
    · rw [htest c hc]; tauto
    simp [hc]
  have hzx : z ≠ x := fun heq => hoff hf (by simp [heq])
  rw [heq,spin_half (((hfix he ht hr hrt).and (hfix hf hu hr hrt)).and
    (show Fixed z (fun c => ¬act e p c) from fun c =>
      not_congr (hfix he hj hz hst c))) hzx true]
  linarith only [h₁]

end Tuza.ColorPlan
