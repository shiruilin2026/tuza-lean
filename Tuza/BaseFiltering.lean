import Tuza.MixedCycle
import Tuza.MediumLists

/-! # Filtering base options against one prescribed mark -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z : V} (M : C.ThreeFrame E a b c x y z)
    (h : IsOptimal (triangles G) F) (hn : C.NoChords x y z)
variable {p q p' q' p'' q'' : V → Prop} {R T J : Finset (Sym2 V)} {r s : Sym2 V}
    {u v : V} {i : PageGroup (Sym2 V)}
variable {d d' f k l : Sym2 V} {hinj : C.DistinctInputs}

def OffBase (C : ColorPlan G F) (R : Finset (Sym2 V)) (a x : V) : Prop :=
  ∀ ⦃u d r⦄, C.BaseOption a x u d r → ∀ s ∈ R, C.Separate r s

def AllowedKey (C : ColorPlan G F) (R : Finset (Sym2 V)) (a x : V) (k : Sym2 V) : Prop :=
  ∃ u d r, C.BaseOption a x u d r ∧ C.Tag r k ∧ ∀ s ∈ R, C.InputOK d s

def ShortOption (C : ColorPlan G F) (R : Finset (Sym2 V)) (a x u : V) : Prop :=
  C.HasBasicTip a x u ∨ C.FundedBase R a x u

theorem BaseOption.allow (w : C.BaseOption a x u d r) (hr : C.Tag r k)
    (hR : ∀ s ∈ R, C.InputOK d s) : C.AllowedKey R a x k :=
  ⟨u,d,r,w,hr,hR⟩

theorem InputOK.bad (hh : ¬C.InputOK d s) :
    ∃ i ∈ C.B, d ∈ C.zone i ∧ s ∈ C.zone i ∧ Apart d s := by
  unfold InputOK at hh
  push Not at hh
  exact hh

include h in
theorem InputOK.either (hd : Apart d d')  : C.InputOK d s ∨ C.InputOK d' s := by
  by_contra! hn
  obtain ⟨i,hi,hdz,hsz,had⟩ := InputOK.bad hn.1
  obtain ⟨j,hj,hdz',hsz',had'⟩ := InputOK.bad hn.2
  obtain rfl := zone_owner h.feasible (mem_filter.mp (C.sub hi)).1
    (mem_filter.mp (C.sub hj)).1 hsz hsz'
  have heq := unique_opposite h.feasible (C.sub hi) hsz hdz hdz' had.symm had'.symm
  have hh : ∃ v, v ∈ d := by
    induction d using Sym2.ind with | h u v => exact ⟨u,by simp⟩
  obtain ⟨v,hv⟩ := hh
  exact hd v hv (heq ▸ hv)

variable (hi : C.DistinctInputs) (hc : R.card ≤ 1)

include h hi hc in
theorem BaseKey.either (hk : C.BaseKey s(a,x) k) (hl : C.BaseKey s(a,x) l) (hne : k ≠ l) :
    C.AllowedKey R a x k ∨ C.AllowedKey R a x l := by
  obtain ⟨u,d,r,w,hr⟩ := hk.option
  obtain ⟨v,d',s,w',hs⟩ := hl.option
  by_cases H : ∀ t ∈ R, C.InputOK d t
  · exact .inl (w.allow hr H)
  push Not at H
  obtain ⟨t,ht,hn⟩ := H
  obtain ⟨_,hf,hT⟩ := w.data
  obtain ⟨_,hg,hU⟩ := w'.data
  have hd := C.same_edge_inputs_of_tags h hi w.triangle w'.triangle hT hU hf hg
    w.red w'.red hr hs hne
  refine .inr (w'.allow hs ?_)
  intro t' ht'
  rw [card_le_one.mp hc _ ht' _ ht]
  exact (InputOK.either h hd).resolve_left hn

include h hi hc in
theorem Two.allowed (hk : Two (C.BaseKey s(a,x))) : ∃ k, C.AllowedKey R a x k := by
  obtain ⟨k,l,hk,hl,hne⟩ := hk
  rcases hk.either h hi hc hl hne with hk|hl
  · exact ⟨k,hk⟩
  · exact ⟨l,hl⟩

include h hi hc in
theorem Three.allowed (hk : Three (C.BaseKey s(a,x))) : Two (C.AllowedKey R a x) := by
  obtain ⟨k,l,m,hk,hl,hm,hkl,hkm,hlm⟩ := hk
  by_cases hh : C.AllowedKey R a x k
  · rcases hl.either h hi hc hm hlm with hl|hm
    · exact ⟨k,l,hh,hl,hkl⟩
    · exact ⟨k,m,hh,hm,hkm⟩
  exact ⟨l,m,(hk.either h hi hc hl hkl).resolve_left hh,(hk.either h hi hc hm hkm).resolve_left hh,hlm⟩

theorem AllowedKey.use (hk : C.AllowedKey R a x k) (sep : C.OffBase R a x) :
    ∃ u, C.FundedBase R a x u ∧ ∃ d r, C.BaseOption a x u d r ∧ C.Tag r k := by
  obtain ⟨u,d,r,w,hr,hc⟩ := hk
  exact ⟨u,⟨d,r,w,fun s hs => ⟨hc s hs,sep w s hs⟩⟩,d,r,w,hr⟩

end Tuza.ColorPlan
