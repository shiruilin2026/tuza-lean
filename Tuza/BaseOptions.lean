import Tuza.Medium
import Tuza.FullCycle
import Tuza.SparseSix

/-! # Options on a released base with explicit inputs and red edges -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z : V} (M : C.ThreeFrame E a b c x y z)
    (h : IsOptimal (triangles G) F) (hn : C.NoChords x y z)
variable {p q p' q' p'' q'' : V → Prop} {R T J : Finset (Sym2 V)} {r s : Sym2 V}
    {u v : V} {i : PageGroup (Sym2 V)}
variable {d d' f k l : Sym2 V} {hinj : C.DistinctInputs}

structure BaseOption (C : ColorPlan G F) (a x u : V) (d r : Sym2 V) : Prop where
  triangle : tri a x u ∈ triangles G
  data : ∃ f, C.Calls f d ∧ tri a x u = {s(a,x),f,r}
  red : C.Red r

def InputOK (C : ColorPlan G F) (d r : Sym2 V) : Prop :=
  ∀ i ∈ C.B, d ∈ C.zone i → r ∈ C.zone i → ¬ Apart d r

theorem BaseKey.option (hk : C.BaseKey s(a,x) k) :
    ∃ u d r, C.BaseOption a x u d r ∧ C.Tag r k := by
  obtain ⟨f,d,r,hc,hk,hr,ht⟩ := hk
  obtain ⟨b,c,z,_,_,_,he⟩ := (mem_triangles G).mp ht
  obtain ⟨u,hu⟩ := page_form (show s(a,x) ∈ tri b c z by rw [← he]; simp)
  have hx := he.trans hu
  exact ⟨u,d,r,⟨hx ▸ ht,⟨f,hc,hx.symm⟩,hr⟩,hk⟩

theorem BaseOption.tip (w : C.BaseOption a x u d r) : C.HasBaseTip a x u := by
  obtain ⟨f,hf,he⟩ := w.data
  exact ⟨w.triangle,f,d,r,hf,w.red,he⟩

theorem BaseOption.tag (w : C.BaseOption a x u d r) : ∃ k, C.Tag r k :=
  C.tag_of_red w.red

theorem BaseOption.extended_mem (w : C.BaseOption a x u d r) : d ∈ extended G F := by
  obtain ⟨f,hf,_⟩ := w.data
  exact hf.extended_mem

theorem Calls.cannot_be_red (hc : C.Calls f d) : ¬C.Red d := by
  intro hr
  have hm := hr.resolve_left (not_not.mpr hc.extended_mem)
  obtain ⟨i,hi,_,hd⟩ := hc
  exact disjoint_left.mp (C.noInput i (C.ordinary hi)) hm hd

theorem BaseOption.off_red (w : C.BaseOption a x u d r) : ¬C.Red d := by
  obtain ⟨f,hf,_⟩ := w.data
  exact hf.cannot_be_red

theorem InputOK.outside (hr : r ∉ extended G F) : C.InputOK d r := by
  intro i hi _ hm
  rw [zone,ite_eq_left hi] at hm
  exact False.elim (hr (C.block_subset_extended hi hm))

variable {S : Finset (Sym2 V)}

include h in
theorem BaseOption.compatible (w : C.BaseOption a x u d r) (hs : {S} ∈ F)
    (he : s(a,x) ∈ S) : C.InputOK d r := by
  obtain ⟨f,hf,heq⟩ := w.data
  intro i hi hd hr
  have ht : {s(a,x),f,r} ∈ triangles G := heq ▸ w.triangle
  exact False.elim (hf.block_misses h hs he w.red ht hi hd ht he (by simp) (by simp) hr)

include h in
theorem BaseOption.ne (w : C.BaseOption a x u d r) (w' : C.BaseOption a x v d' s)
    (hs : {S} ∈ F) (he : s(a,x) ∈ S) (hr : C.Tag r k) (hz : C.Tag s l) (hne : k ≠ l) :
    u ≠ v := by
  obtain ⟨f,hf,hT⟩ := w.data
  obtain ⟨g,hg,hU⟩ := w'.data
  exact fun hh => hne ((C.base_triangle_iff h hs he w.triangle w'.triangle hT hU hf hg
    w.red w'.red hr hz).mpr (by rw [hh]))

include h in
theorem BaseOption.apart (w : C.BaseOption a x u d r) (w' : C.BaseOption a x v d' s)
    (hi : C.DistinctInputs) (hne : u ≠ v) : Apart d d' := by
  obtain ⟨f,hf,hT⟩ := w.data
  obtain ⟨g,hg,hU⟩ := w'.data
  exact C.same_edge_inputs h hi w.triangle w'.triangle
    (fun hh => hne (tri_tip_inj w.triangle hh)) hT hU hf hg w'.red

end Tuza.ColorPlan
