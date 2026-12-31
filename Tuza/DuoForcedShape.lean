import Tuza.DuoForcedShared

/-! # The two shared reds and their three base contacts -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


variable {α x y z w u v : V}
open Tuza.Requests
open scoped Classical

theorem TicketUse.duo_option (A : C.TicketUse x u α) (hv : IsFeasible (triangles G) F) :
    C.ExteriorOption s(α,x) s(α,u) := by
  obtain ⟨d,hd⟩ := A.base
  refine ⟨A.red.rev.out,_,_,_,hd,.inl ⟨A.red.rev.out,rfl⟩,.inl A.red.rev.out,?_⟩
  rw [←tri_edges,tri_rotate]
  exact A.triangle hv

structure DuoTriple (C : ColorPlan G F) (α x y u v : V) : Prop where
  single : {tri α x y} ∈ F
  xu : C.TicketUse x u α
  xv : C.TicketUse x v α
  yu : C.TicketUse y u α
  yv : C.Primary s(α,y) s(y,v) s(α,v)
  ne : u ≠ v

include h hi in
theorem ShortDuo.triple_form (A : C.ShortDuo S e f g r s)
    (he : 2 ≤ (C.exteriorBases e).card) (hf : 1 ≤ (C.exteriorBases f).card)
    (hp : C.DuoPriority S f s) :
    ∃ α x y u v, S = tri α x y ∧ e = s(α,x) ∧ f = s(α,y) ∧ s = s(α,v) ∧
      C.DuoTriple α x y u v := by
  obtain ⟨α,x,y,rfl,rfl,rfl⟩ := triangle_common_order
    ((h.feasible.valid _ A.single).subset (mem_singleton_self _)) A.left A.right A.ef
  have hxy := (show G.Adj x y from h.feasible.occupied_edges
    (IsFeasible.single_sub A.single (by simp [tri] : s(x,y) ∈ _))).ne
  obtain ⟨_,hsub,_⟩ := A.both_grow h hi he hf
  have hu := A.priority_exterior h hi he hf hp
  rw [←card_exteriorOptions A.single A.right] at hf
  obtain ⟨k,hk⟩ := card_pos.mp hf
  obtain ⟨u,rfl,XU,YU⟩ := DoubleOption.from_options A.single
    (mem_exteriorOptions.mp (hsub hk)) (mem_exteriorOptions.mp hk) hxy
  have hn := A.swap.different h (mem_exteriorOptions.mp hk).2
  obtain ⟨_,_,U⟩ := hu.side A.left A.ef
  obtain ⟨q,H⟩ := A.second.basic.primary
  obtain ⟨v,rfl,rfl,rfl⟩ := two_red_sides A.single hu.1 U.triangle H.triangle hxy
  have Y : TicketOuter G F α v := ⟨triangle_subset_edges G U.triangle (by simp : s(α,v) ∈ _),hu.1⟩
  exact ⟨_,_,_,_,_,rfl,rfl,rfl,rfl,A.single,XU,⟨⟨_,U.call⟩,XU.single,Y.rev⟩,YU,H,
    fun he => hn (by rw [he])⟩

namespace DuoTriple
variable (hs : {tri α x y} ∈ F) (XU : C.TicketUse x u α) (XV : C.TicketUse x v α)
include hs XU XV h

theorem inactive_left (A : C.Primary s(α,x) p r) :
    ∃ z b, z ∈ p ∧ z ∈ r ∧ α ≠ z ∧ x ≠ z ∧ y ≠ z ∧ z ≠ u ∧ z ≠ v ∧
      ∀ c, spin α x false c → spin α z b c → ¬act s(α,x) p c := by
  have hx : s(α,x) ∈ tri α x y := by simp [tri]
  have hy : s(α,y) ∈ tri α x y := tip_edge _ _ _
  obtain ⟨i,j,z,hij,hp,hr,_⟩ := named_contact A.triangle rfl
  have hzp : z ∈ p := by rw [hp]; simp
  have hzr : z ∈ r := by rw [hr]; simp
  have hz := C.tip_outside h.feasible hs hx A.triangle A.tag hzp hzr
  have hα : α ≠ z := fun he => hz ⟨_,by simpa using hx,by rw [←he]; simp⟩
  have h₁ : x ≠ z := fun he => hz ⟨_,by simpa using hx,by rw [←he]; simp⟩
  have h₂ : y ≠ z := fun he => hz ⟨_,by simpa using hy,by rw [←he]; simp⟩
  rcases Sym2.eq_iff.mp hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have ho : s(α,z) ∈ occupied (F \ C.B) := hp ▸ (mem_sdiff.mp A.partner).1
    refine ⟨_,true,hzp,hzr,hα,h₁,h₂,?_,?_,?_⟩
    · rintro rfl
      exact XU.red.rev.out (mem_union_left _ (in_old_support ho))
    · rintro rfl
      exact XV.red.rev.out (mem_union_left _ (in_old_support ho))
    intro c _ hb
    simp only [spin,act,Simultaneous,Cut.same_mk,hp] at *
    cases hc : c α <;> simp [hc] at hb <;> simp [hb]
  have hn : s(α,z) ≠ s(α,u) ∧ s(α,z) ≠ s(α,v) := by
    rw [←hr]
    exact ⟨fun he => C.basic_not_base h hs hx A.key (he.symm ▸ (XU.duo_option h.feasible).2),
      fun he => C.basic_not_base h hs hx A.key (he.symm ▸ (XV.duo_option h.feasible).2)⟩
  refine ⟨_,false,hzp,hzr,hα,h₁,h₂,fun he => hn.1 (by rw [he]),fun he => hn.2 (by rw [he]),?_⟩
  intro c hc hb
  simp only [spin,act,Simultaneous,Cut.same_mk,hp] at hc hb ⊢
  cases hf : c α <;> simp [hf] at hc hb <;> simp [hc,hb]

end DuoTriple
end
end Tuza.ColorPlan
