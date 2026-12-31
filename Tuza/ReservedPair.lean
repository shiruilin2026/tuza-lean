import Tuza.OrdinaryCycle
import Tuza.PairOrdinary

/-! # Reserve-strong singles without medium neighbors (§5)

For the nonbase exchanges it suffices to have two marked reserves in
different blocks. The condition on inputs is not needed here.
-/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z : V} (M : C.ThreeFrame E a b c x y z)
    (h : IsOptimal (triangles G) F) (hn : C.NoChords x y z)
variable {p q p' q' p'' q'' : V → Prop} {R T J : Finset (Sym2 V)} {r s : Sym2 V}
    {u v : V} {i : PageGroup (Sym2 V)}

def Separate (C : ColorPlan G F) (r s : Sym2 V) : Prop :=
  ∀ i ∈ C.B, r ∈ C.zone i → s ∉ C.zone i

theorem Separate.flip (h : C.Separate r s) : C.Separate s r :=
  fun i hi hs hr => h i hi hr hs

theorem Separate.of_out (hr : r ∉ extended G F) : C.Separate r s := by
  intro i hi hri
  rw [zone,ite_eq_left hi] at hri
  exact False.elim (hr (C.block_subset_extended hi hri))

theorem Separate.of_distinct (hf : IsFeasible (triangles G) F)
    {j} (hi : i ∈ C.B) (hj : j ∈ C.B) (hne : i ≠ j)
    (hr : r ∈ C.zone i) (hs : s ∈ C.zone j) : C.Separate r s := by
  intro k hk hrk hsk
  have H {b} (hb : b ∈ C.B) := (mem_filter.mp (C.sub hb)).1
  exact hne ((zone_owner hf (H hi) (H hk) hr hrk).trans (zone_owner hf (H hk) (H hj) hsk hs))

theorem MarkedReserve.open_in (hm : C.MarkedReserve s(a,x) i) :
    ∃ u r, r ∈ C.zone i ∧ C.OpenTip a x u r := by
  obtain ⟨hi,f,hf,r,hr,_,ht⟩ := hm
  obtain ⟨p,q,w,_,_,_,heq⟩ := (mem_triangles G).mp ht
  obtain ⟨u,htri⟩ := page_form (show s(a,x) ∈ tri p q w by rw [← heq]; simp)
  have he := heq.trans htri
  refine ⟨u,r,hr,he ▸ ht,⟨C.extra i,.inr ⟨i,hi,rfl,?_⟩⟩,f,hf,he.symm⟩
  rwa [zone,ite_eq_left hi] at hr

/-- The first demand has two reserved marks. -/
structure ReservedFirst (C : ColorPlan G F) (a b x : V) : Prop where
  noBasic : ¬ ∃ u, C.HasBasicTip a x u
  long : Three (C.HasBasicTip b x)
  marks : ∃ i j, C.MarkedReserve s(a,x) i ∧ C.MarkedReserve s(a,x) j ∧ i ≠ j

def ReservePair (C : ColorPlan G F) (a b x : V) : Prop :=
  C.ReservedFirst a b x ∨ C.ReservedFirst b a x

def NonbasePair (C : ColorPlan G F) (a b x : V) : Prop :=
  C.OrdinaryPair a b x ∨ C.ReservePair a b x

theorem NonbasePair.flip (A : C.NonbasePair a b x) : C.NonbasePair b a x :=
  A.imp OrdinaryPair.flip Or.symm

theorem OpenTip.forced {k t : Sym2 V} (w : C.OpenTip a x u r)
    (hf : IsFeasible (triangles G) F) (hk : C.Tag t k)
    (ht : t ∈ tri a x u) (hne : t ≠ s(a,x)) : t = r := by
  obtain ⟨f,hm,he⟩ := w.edge
  rw [he,mem_insert,mem_insert,mem_singleton] at ht
  rcases ht.resolve_left hne with rfl|htr
  · exact False.elim (C.tag_out hf hk (mem_sdiff.mp hm).1)
  exact htr

theorem OpenTip.unique_red (w : C.OpenTip a x u r) (w' : C.OpenTip a x u s)
    (hf : IsFeasible (triangles G) F) : r = s := by
  obtain ⟨k,hk⟩ := w.classed
  refine w'.forced hf hk (by obtain ⟨_,_,he⟩ := w.edge; simp [he]) ?_
  have hd := tri_distinct w.triangle
  rcases w.side with he|he <;> rw [he,ne_eq,Sym2.eq_iff] <;> grind only

theorem ReservedFirst.options (A : C.ReservedFirst a b x)
    (hf : IsFeasible (triangles G) F) :
    ∃ u v r s, C.OpenTip a x u r ∧ C.OpenTip a x v s ∧
      u ≠ v ∧ C.Separate r s ∧ r ∈ extended G F ∧ s ∈ extended G F := by
  obtain ⟨i,j,hi,hj,hne⟩ := A.marks
  obtain ⟨u,r,hr,wu⟩ := hi.open_in
  obtain ⟨v,s,hs,wv⟩ := hj.open_in
  have hsep := Separate.of_distinct hf hi.1 hj.1 hne hr hs
  refine ⟨u,v,r,s,wu,wv,?_,hsep,?_,?_⟩
  · rintro rfl
    exact hsep i hi.1 hr ((wu.unique_red wv hf) ▸ hr)
  · rw [zone,ite_eq_left hi.1] at hr
    exact C.block_subset_extended hi.1 hr
  · rw [zone,ite_eq_left hj.1] at hs
    exact C.block_subset_extended hj.1 hs

end Tuza.ColorPlan
