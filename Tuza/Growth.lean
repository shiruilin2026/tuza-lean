import Tuza.FanTips
import Tuza.ListBridge
import Tuza.BlockExclusions

/-! # From the list bounds to the actual contact triangles (Lemma 4.3) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} (C : ColorPlan G F) {S : Finset (Sym2 V)}
    {e f g a b c l k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs) (hs : {S} ∈ F)
    (he : e ∈ S) (hf : f ∈ S) (hg : g ∈ S) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
variable {T : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}

/-- A reserve can use any block edge, including an input. -/
def Reserve (e : Sym2 V) (i : PageGroup (Sym2 V)) : Prop :=
  i ∈ C.B ∧ ∃ f ∈ occupied (F \ C.B) \ bases (F \ C.B), ∃ r ∈ C.zone i,
    {e,f,r} ∈ triangles G

def MarkedReserve (e : Sym2 V) (i : PageGroup (Sym2 V)) : Prop :=
  i ∈ C.B ∧ ∃ f ∈ occupied (F \ C.B) \ bases (F \ C.B), ∃ r ∈ C.zone i,
    C.Red r ∧ {e,f,r} ∈ triangles G

theorem reserve_key (hr : C.Reserve g i) : C.LooseKey g (C.extra i) := by
  obtain ⟨hi,f,hf,r,hr,ht⟩ := hr
  rw [zone,ite_eq_left hi] at hr
  exact ⟨f,hf,r,.inr ⟨i,hi,rfl,hr⟩,ht⟩

theorem marked_key (hr : C.MarkedReserve g i) : C.PlainKey g (C.extra i) := by
  obtain ⟨hi,f,hf,r,hr,hred,ht⟩ := hr
  rw [zone,ite_eq_left hi] at hr
  exact ⟨f,hf,r,.inr ⟨i,hi,rfl,hr⟩,hred,ht⟩

include h hinj in
theorem eligible_no_reserve (hu : C.Eligible g) : ¬ ∃ i, C.Reserve g i := by
  rintro ⟨i,hr⟩
  have hb := (C.eligible_basic h hinj hu (.inl (C.reserve_key hr))).1
  exact hb.1 (C.block_subset_extended hr.1 (mem_insert_self _ _))

include h hinj in
theorem eligible_no_addition (hu : C.Eligible g) (ht : C.Incidence S T g c) :
    T ∈ C.basicTriangles g := by
  obtain ⟨hc,f,hf,hT⟩ := (C.eligible_basic h hinj hu ht.any).1
  obtain ⟨ht,_,_,_,m,_,r,_,htag,heq⟩ := ht
  rw [C.exterior_tag htag hc] at heq
  have hh := contact_of_same_red ht hT heq rfl
  exact C.mem_basicTriangles.mpr ⟨ht,f,hf,c,hc,hh⟩

include h hinj hs he hf hg hef heg hfg in
theorem unused_exclusion (hl : C.UnusedLists e f g) :
    (¬ ∃ T c, C.Incidence S T g c) ∧ (¬ ∃ i, C.Reserve g i) := by
  constructor
  · rintro ⟨T,c,ht⟩
    exact C.unused h hinj hs he hf hg hef heg hfg hl ⟨c,ht.any⟩
  · exact C.eligible_no_reserve h hinj ⟨_,hs,hg,_,he,_,hf,hef,heg,hfg,.inl hl⟩

end Tuza.ColorPlan
