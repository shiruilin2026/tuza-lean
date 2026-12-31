import Tuza.Giant
import Tuza.AlphaAway
import Tuza.SingleMark

/-! # A base contact off the priority demand cannot target the spoke book (§9.1)

The restriction is valid for every such contact J, including a marked red.
First expose the red while leaving both ordinary books in place.
-/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S : Finset (Sym2 V)}
    {f g m w r e a t d : Sym2 V} {P : PageGroup (Sym2 V)} {z : V}

/-- The ordinary target of a released base contact misses every
vertex of that triangle. -/
theorem Calls.ordinary_target (hc : C.Calls a d) (h : IsOptimal (triangles G) F)
    (hs : {S} ∈ F) (he : e ∈ S) (hr : C.Red t) (ht : {e,a,t} ∈ triangles G)
    (hP : P ∈ books (F \ C.B)) (hdP : d ∈ support P)
    (hz : z ∈ e ∨ z ∈ a ∨ z ∈ t) : ¬ OnGroup P z := by
  obtain ⟨b,hb,ha,hd⟩ := hc
  obtain ⟨k,hk⟩ := C.tag_of_red hr
  obtain ⟨H,ho,hsub,_,hfree⟩ := C.expose_tagged h hk
  obtain ⟨x,y,u,rfl,rfl,rfl,heq⟩ := named_contact ht rfl
  have sub {j} (hj : j ∈ books (F \ C.B)) : j ∈ books H := by
    obtain ⟨hj,n⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hsub hj,n⟩
  have W : Adjacent.Side G H S b P x y u d :=
    ⟨heq ▸ ht,he,hfree,sub (C.ordinary hb),ha,hd,hdP⟩
  have hP' := sub hP
  obtain ⟨hx,hu⟩ := W.target_away ho.feasible hP'
  have hy := W.alpha_away ho (hsub (C.single_ordinary hs)) hP'
  simp only [Sym2.mem_iff] at hz
  grind only

namespace Giant
variable (A : C.Giant S f g m w r P) (h : IsOptimal (triangles G) F)
include A h

/-- Every base contact away from f has a target other than P. -/
theorem target_ne (he : e ∈ S) (hne : e ≠ f) (hc : C.Calls a d)
    (hr : C.Red t) (ht : {e,a,t} ∈ triangles G) : d ∉ support P := by
  intro hd
  have miss {z} := hc.ordinary_target h A.single he hr ht A.book hd (z := z)
  rw [A.face,mem_insert,mem_insert,mem_singleton] at he
  rcases he.resolve_left hne with rfl|rfl
  · obtain ⟨z,hz,hzw⟩ := common_vertex_in_triangle A.triangle
      (by simp : e ∈ _) (by simp : w ∈ _)
    exact miss (.inl hz) ⟨_,A.spoke,hzw⟩
  obtain ⟨k,hk⟩ := C.tag_of_red hr
  have hkr := A.shares k ⟨a,d,t,hc,hk,hr,ht⟩
  have htr : t = r := C.exterior_tag (hkr ▸ hk) A.outer
  obtain ⟨z,hz,hzw⟩ := common_vertex_in_triangle A.triangle
    (by simp : r ∈ _) (by simp : w ∈ _)
  exact miss (.inr (.inr (htr.symm ▸ hz))) ⟨_,A.spoke,hzw⟩

end Giant
end Tuza.ColorPlan
