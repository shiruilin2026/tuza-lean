import Tuza.ThirdDispensable
import Tuza.RequestBits

/-! # Double purchases and substitutions on the third-demand lists (§17)

The two contacts sharing a red give a sole-activation event and a
joint event. On either, the extra contact at the first demand is
decided by one independent tip bit.
-/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open Tuza.Requests Tuza.Tickets

omit [Fintype V] in
theorem act_fixed {i : V} (he : i ∉ e) (hf : i ∉ f) : Fixed i (act e f) := by
  induction e using Sym2.ind with | h α β =>
  induction f using Sym2.ind with | h x y =>
  rw [Sym2.mem_iff,not_or] at he hf
  intro c
  simp only [act,Simultaneous,Cut.same_mk,Tickets.flip,Ne.symm he.1,Ne.symm he.2,Ne.symm hf.1,Ne.symm hf.2,
    ↓reduceIte]

include h in
theorem two_and_extra (hs : {S} ∈ F) (he : e ∈ S) (hf : f ∈ S) (hne : e ≠ f)
    (ht : {e,a,r} ∈ triangles G) (hu : {f,b,r} ∈ triangles G)
    (hj : {e,p,s} ∈ triangles G)
    (hr : C.Tag r k) (hz : C.Tag s l) (hrs : r ≠ s) :
    mass (fun c => act e a c ∧ act e p c ∧ ¬act f b c) = 1/16 ∧
    mass (fun c => act e a c ∧ act e p c ∧ act f b c) = 1/16 := by
  have htu : ({e,a,r} : Finset _) ≠ {f,b,r} := by
    intro hh
    have hm : e ∈ ({f,b,r} : Finset _) := by rw [← hh]; simp
    rw [mem_insert,mem_insert,mem_singleton] at hm
    rcases hm with hh|rfl|rfl
    · exact hne hh
    · exact C.tagged_partner_out h.feasible hs hf hu hr he
    exact C.tag_out h.feasible hr (IsFeasible.single_sub (C.single_ordinary hs) he)
  have H₁ := Requests.sole ht hu htu
  have H₂ := Requests.together ht hu htu
  obtain ⟨x,y,z,rfl,rfl,rfl,hform⟩ := named_contact hj rfl
  have hz' := C.tip_outside h.feasible hs he hj hz (v := z) (by simp) (by simp)
  have hoff {q} (hq : q ∈ S) : z ∉ q :=
    fun hz => hz' ⟨q,by simpa using hq,hz⟩
  have hnew {q d} (hq : q ∈ S) (ht : {q,d,r} ∈ triangles G) : z ∉ d := by
    intro hzd
    have hqr : q ≠ r := ne_of_mem_of_not_mem
      (IsFeasible.single_sub (C.single_ordinary hs) hq) (C.tag_out h.feasible hr)
    have hzr := (triangle_two_edges ht (by simp : d ∈ _) hzd
      (by simp : q ∈ _) (by simp : r ∈ _) hqr).resolve_left (hoff hq)
    exact hrs (C.same_tip_tag h hs hq he ht hj hr hz hzd hzr (by simp) (by simp)).1
  have ht' := act_fixed (hoff he) (hnew he ht)
  have hu' := act_fixed (hoff hf) (hnew hf hu)
  have hzx : z ≠ x := fun heq => hoff he (by simp [heq])
  have hs₁ := spin_half (ht'.and (show Fixed z (fun c => ¬act f b c) from
    fun c => not_congr (hu' c))) hzx false
  have hs₂ := spin_half (ht'.and hu') hzx false
  have htest (c : V → Bool) : act s(x,y) a c →
      (act s(x,y) s(x,z) c ↔ spin x z false c) := by
    intro hc
    simp only [act,Simultaneous,hc.1,true_and,Cut.same_mk,spin]
    cases c x <;> cases c z <;> decide
  have heq (P : Event V) :
      (fun c => act s(x,y) a c ∧ act s(x,y) s(x,z) c ∧ P c) =
      (fun c => (act s(x,y) a c ∧ P c) ∧ spin x z false c) := by
    ext c
    by_cases hc : act s(x,y) a c
    · simp only [hc,htest c hc,true_and,and_comm]
    simp [hc]
  rw [heq,heq,hs₁,hs₂,H₁,H₂]
  norm_num

namespace ThirdGrowth
variable (A : C.ThirdGrowth S f g m r)
include A h

theorem short_saving (H : C.SideBase S f m a d s) (ho : s ∉ extended G F)
    (J : C.SideBase S f g b l t) (ht : {g,p,r} ∈ triangles G)
    (he : e ∈ S) (hne : g ≠ e) (hu : {e,q,r} ∈ triangles G) :
    mass (fun c => act g p c ∧ act g b c ∧ ¬act e q c) = 1/16 ∧
    mass (fun c => act g p c ∧ act g b c ∧ act e q c) = 1/16 := by
  obtain ⟨k,hk⟩ := C.tag_of_red J.red
  have hr : C.Tag r r := .inl ⟨A.basic.1,rfl⟩
  have hn : r ≠ t := fun hh => (A.short_distinct h H ho J hk).1 (C.tag_unique h.feasible hk (hh ▸ hr))
  exact two_and_extra h A.single A.second he hne ht hu J.triangle hr hk hn

theorem long_saving (H : C.SideBase S f m a d s) (ho : s ∉ extended G F) (hn : s ≠ r)
    (J : C.SideBase S g f b l t) (ht : {f,p,s} ∈ triangles G) :
    mass (fun c => act f p c ∧ act f b c ∧ ¬act m a c) = 1/16 := by
  obtain ⟨k,hk⟩ := C.tag_of_red J.red
  have hr : C.Tag s s := .inl ⟨ho,rfl⟩
  have hst : s ≠ t := by
    rintro rfl
    exact C.basic_not_base h A.single A.first (A.two_long h H ho hn).2.1
      ⟨_,_,_,J.call,hr,J.red,J.triangle⟩
  exact (two_and_extra h A.single A.first A.last A.fm ht H.triangle J.triangle hr hk hst).1

end ThirdGrowth
end Tuza.ColorPlan
