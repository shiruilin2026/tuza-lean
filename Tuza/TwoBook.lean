import Tuza.BaseSpokeExpose
import Tuza.SameEdgeClass
import Tuza.SameEdgeInputs
import Tuza.SpokeFrame
import Tuza.SpokeTarget

/-! # Restrictions on book partners (Lemma 4.1)

A spoke is an ordinary occupied edge outside the ordinary core.
Only its class tag is needed on the loose edge of the second contact,
so the argument includes reserves on unmarked block edges.
-/
namespace Tuza
open Finset Sym2 Adjacent
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {S T U : Finset (Sym2 V)}
    {e e' f g r z d : Sym2 V} {b k : PageGroup (Sym2 V)}

theorem IsOptimal.no_base_spoke (h : IsOptimal (triangles G) F) (hs : {S} ∈ F)
    (he : e ∈ S) (he' : e' ∈ S) (hne : e ≠ e')
    (ht : T ∈ triangles G) (hu : U ∈ triangles G)
    (hT : T = {e,f,r}) (hU : U = {e',g,z})
    (hr : r ∉ occupied F) (hz : z ∉ occupied F) (hrz : r ≠ z)
    (hb : b ∈ books F) (hf : f ∈ fixedEdges b) (hd : d ∈ closings G b)
    (hdf : d ∉ core F) (hg : g ∈ occupied F) (hgn : g ∉ core F) : False := by
  obtain ⟨k,hk,hdk,hgk,hd',hg',hh⟩ := h.spoke_target hs he he' hne ht hu hT hU
    hr hz hrz hb hf hd hdf hg hgn
  obtain ⟨β,α,u,rfl,rfl,rfl,rfl⟩ := named_contact ht hT
  obtain ⟨y,a,v,rfl,rfl,rfl,rfl⟩ := named_contact hu hU
  obtain ⟨c,m,d,n,rfl,rfl,hg'⟩ := (h.feasible.valid _ (mem_filter.mp hk).1).two_requests
    (mem_filter.mp hk).2 hd' hg' hh
  have A : Side G F S b (pairBook c m d n) β α u s(c,d) :=
    ⟨ht,he,hr,hb,hf,hd,hdk⟩
  exact A.spoke_frame h hs hk he' hu hgk hg' hz

namespace ColorPlan
variable (C : ColorPlan G F) {l l' : Sym2 V}

/-- Lemma 4.1(2), including the reserve variant. -/
theorem base_spoke_class (h : IsOptimal (triangles G) F) (hs : {S} ∈ F)
    (he : e ∈ S) (he' : e' ∈ S) (hne : e ≠ e')
    (ht : T ∈ triangles G) (hu : U ∈ triangles G)
    (hT : T = {e,f,r}) (hU : U = {e',g,z})
    (hf : C.Calls f d) (hr : C.Red r) (htag : C.Tag r l) (htag' : C.Tag z l')
    (hg : g ∈ occupied (F \ C.B)) (hgn : g ∉ core (F \ C.B)) : l = l' := by
  by_contra hkl
  obtain ⟨H,ho,hsub,hr',hz',hd',hg'⟩ :=
    C.expose_base_spoke h hs he he' ht hu hT hU hf hr htag htag' hkl hg hgn
  obtain ⟨b,hb,hfb,hdb⟩ := hf
  obtain ⟨hb,hc⟩ := mem_filter.mp (C.ordinary hb)
  have hrz := (C.tag_separation h.feasible htag htag' hkl).1
  exact ho.no_base_spoke (hsub (C.single_ordinary hs)) he he' hne ht hu hT hU hr' hz' hrz
    (mem_filter.mpr ⟨hsub hb,hc⟩) hfb hdb hd' (occupied_mono hsub hg) hg'

/-- Lemma 4.1(1) and the two-base part of 4.1(2), combined. -/
theorem two_book (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
    (hs : {S} ∈ F) (he : e ∈ S) (he' : e' ∈ S)
    (ht : T ∈ triangles G) (hu : U ∈ triangles G) (hne : T ≠ U)
    (hT : T = {e,f,r}) (hU : U = {e',g,z})
    {d' : Sym2 V} (hf : C.Calls f d) (hg : C.Calls g d')
    (hr : C.Red r) (hz : C.Red z) (htg : C.Tag r l) (htg' : C.Tag z l') :
    (e = e' → l ≠ l' ∧ Apart d d') ∧
    (e ≠ e' → l ≠ l' → C.Paired d d' ∧ Apart f g) := by
  constructor
  · rintro rfl
    exact ⟨C.same_edge_class h hs he ht hu hne hT hU hf hg hr hz htg htg',
      C.same_edge_inputs h hinj ht hu hne hT hU hf hg hz⟩
  · intro hee hll
    exact C.two_base_contacts_apart h hinj hs he he' hee ht hu hT hU hf hg hr hz htg htg' hll

end ColorPlan
end Tuza
