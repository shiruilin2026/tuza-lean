import Tuza.RigidEnds
import Tuza.RigidSetup

/-! # Identifying the target and the fixed base at an ordinary choice -/
namespace Tuza
open Finset Sym2 Adjacent
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {x y z r d α β p q m n : V}
    {b i j : PageGroup (Sym2 V)} {e : Sym2 V}

theorem IsOptimal.rigid_geometry (h : IsOptimal (triangles G) F)
    (hs : {tri x y z} ∈ F) (hx : s(β,α) = s(x,z))
    (ht : tri β α r ∈ triangles G) (hr : s(α,r) ∉ occupied F)
    (hb : b ∈ books F) (hf : s(β,r) ∈ fixedEdges b) (he : e ∈ closings G b)
    (hR : tri x y d ∈ triangles G)
    (hen : e ∉ core F) (hxn : s(x,d) ∉ core F) (hyn : s(y,d) ∉ core F)
    (hi : i ∈ books F) (hj : j ∈ books F) (hne : i ≠ j)
    (hxi : s(x,d) ∈ support i) (hyj : s(y,d) ∈ support j)
    (hav : ¬Avoidable F {e,s(x,d),s(y,d)}) :
    b = i ∧ β = x ∧ d ∈ e ∧ e ∈ support j ∧ ∃ l, s(d,l) ∈ fixedEdges j := by
  obtain ⟨k,hk,hek,hcase⟩ := h.feasible.rigid_blocker hen hxn hyn hi hj hne hxi hyj hav
  have A : Side G F (tri x y z) b k β α r e :=
    ⟨ht,by rw [hx]; exact tip_edge _ _ _,hr,hb,hf,he,hek⟩
  rcases hcase with ⟨rfl,_⟩|⟨rfl,hall⟩
  · have hβ := (A.target_away h.feasible hk).1
    have hα := A.alpha_away h hs hk
    have hxk : OnGroup k x := ⟨_,hxi,by simp⟩
    rw [Sym2.eq_iff] at hx
    grind only
  obtain ⟨hkF,hkc⟩ := mem_filter.mp hk
  have hnf {f} (hn : f ∉ core F) : f ∉ fixedEdges k :=
    fun hh => hn (mem_biUnion.mpr ⟨k,hkF,hh⟩)
  obtain ⟨p,m,q,n,rfl,rfl,hreq⟩ :=
    (h.feasible.valid _ hkF).two_requests hkc (hnf hen) (hnf hyn) hall
  have hdp := A.rigid_tip h hs hx hk hyj hR hreq hxn
  subst p
  obtain ⟨hβ,hbi⟩ := A.rigid_source h hs hx hi hxi hxn (by simp)
  refine ⟨hbi,hβ,by simp,hek,m,?_⟩
  simp [pairBook,fixed_pair,tri]

end Tuza
