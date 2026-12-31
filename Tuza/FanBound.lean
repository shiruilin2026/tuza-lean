import Tuza.FanJoin
import Tuza.GiantData

/-! # Long edges of fans with two paired spokes (Lemma 10.1)

The exchange forces each book request at the neighboring single to
belong to both paired books, unless the red edge is the joining red.
This simultaneously handles equal tips and repeated spoke partners.
-/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {T : Finset (Sym2 V)}
    {a x y u a' x' y' u' : V} {g t e b r d k l f m w : Sym2 V}
    {P Q i P' Q' : PageGroup (Sym2 V)}

/-- The three kinds of priority neighbors. They have two bases on
one demand (B,C,L), a base on each demand (P), or a base and a
basic spoke contact off the priority edge (U). -/
inductive FanPriority (C : ColorPlan G F) (T : Finset (Sym2 V)) (g : Sym2 V) : Prop
  | double {e : Sym2 V} : e ∈ T → e ≠ g → Two (C.BaseKey e) → C.FanPriority T g
  | both {e f k l : Sym2 V} : e ∈ T → f ∈ T → e ≠ g → f ≠ g → e ≠ f →
      C.BaseKey e k → C.BaseKey f l → C.FanPriority T g
  | mixed {e f k b r : Sym2 V} : e ∈ T → f ∈ T → e ≠ g → f ≠ g → C.BaseKey e k →
      C.OrdinarySpoke b → r ∉ extended G F → {f,b,r} ∈ triangles G → C.FanPriority T g

theorem Giant.priority (A : C.Giant T g f m w r P) (h : IsFeasible (triangles G) F) :
    C.FanPriority T g := by
  obtain ⟨hf,hm,_⟩ := A.distinct h
  rcases A.added with ⟨k,hk⟩|hk
  · exact .mixed A.second A.second hf.symm hf.symm hk A.ordinary A.outer A.triangle
  exact .mixed A.last A.second hm.symm hf.symm hk A.ordinary A.outer A.triangle

namespace FanJoin
variable (J : C.FanJoin a x y u P Q T g t) (h : IsOptimal (triangles G) F)
include J h

theorem spoke_in_book (he : e ∈ T) (heg : e ≠ g) (hb : C.OrdinarySpoke b)
    (hr : r ∉ extended G F) (ht : {e,b,r} ∈ triangles G) (hrt : r ≠ t) :
    b ∈ support P := by
  by_cases hbx : b = s(x,u)
  · exact hbx.symm ▸ J.fan.left
  obtain ⟨i,hi,hbi,_⟩ := id hb
  have R := J.requests h.feasible he heg hi hbi (.inl hr) ht hrt hbx
  obtain ⟨j,hj,hbj,hxj,_⟩ := R.spokes h hb J.fan.spoke
  exact (h.feasible.owner (mem_sdiff.mp (mem_filter.mp hj).1).1
    (mem_sdiff.mp (mem_filter.mp J.fan.first).1).1 hxj J.fan.left) ▸ hbj

theorem input_in_book (he : e ∈ T) (heg : e ≠ g) (hc : C.Calls b d)
    (hr : C.Red r) (ht : {e,b,r} ∈ triangles G) (hrt : r ≠ t) :
    d ∈ support P := by
  by_cases hdx : d = s(x,u)
  · exact hdx.symm ▸ J.fan.left
  have hbx := ne_of_mem_of_not_mem hc.base_core J.fan.offLeft
  obtain ⟨i,hi,hbi,_⟩ := id hc
  have R := J.requests h.feasible he heg (C.ordinary hi) (fixed_subset i hbi) hr ht hrt hbx
  have hsep : C.Separate r d := fun j hj hrj hdj =>
    hc.block_misses h J.other he hr ht hj hdj ht he (by simp) (by simp) hrj
  obtain ⟨j,hj,hdj,hxj,_⟩ := R.base_spoke h hc J.fan.spoke hsep hdx
  exact (h.feasible.owner (mem_sdiff.mp (mem_filter.mp hj).1).1
    (mem_sdiff.mp (mem_filter.mp J.fan.first).1).1 hxj J.fan.left) ▸ hdj

variable (hpq : P ≠ Q)
include hpq

theorem priority_base (he : e ∈ T) (heg : e ≠ g) (hk : C.BaseKey e k) : k = t := by
  obtain ⟨b,d,r,hc,htag,hr,ht⟩ := hk
  by_cases hrt : r = t
  · exact (C.tag_exterior J.exterior (q := k) (hrt ▸ htag)).symm
  have hdP := J.input_in_book h he heg hc hr ht hrt
  have hdQ := J.flip.input_in_book h he heg hc hr ht hrt
  exact False.elim (hpq (h.feasible.owner (mem_sdiff.mp (mem_filter.mp J.fan.first).1).1
    (mem_sdiff.mp (mem_filter.mp J.fan.second).1).1 hdP hdQ))

theorem priority_spoke (he : e ∈ T) (heg : e ≠ g) (hb : C.OrdinarySpoke b)
    (hr : r ∉ extended G F) (ht : {e,b,r} ∈ triangles G) : r = t := by
  by_contra hrt
  have hbP := J.spoke_in_book h he heg hb hr ht hrt
  have hbQ := J.flip.spoke_in_book h he heg hb hr ht hrt
  exact hpq (h.feasible.owner (mem_sdiff.mp (mem_filter.mp J.fan.first).1).1
    (mem_sdiff.mp (mem_filter.mp J.fan.second).1).1 hbP hbQ)

/-- Lemma 10.1, the priority-neighbor exclusion. -/
theorem no_priority (hp : C.FanPriority T g) : False := by
  have key : C.BasicKey g t := ⟨J.exterior,_,C.single_nonbase h.feasible J.fan.single
    (by simp [tri] : s(x,y) ∈ _),by rw [insert_comm]; exact J.contact⟩
  cases hp with
  | double he heg hd =>
    obtain ⟨k,l,hk,hl,hkl⟩ := hd
    exact hkl ((J.priority_base h hpq he heg hk).trans (J.priority_base h hpq he heg hl).symm)
  | both he hf heg hfg hef hk hl =>
    rw [J.priority_base h hpq he heg hk] at hk
    rw [J.priority_base h hpq hf hfg hl] at hl
    exact C.exterior_pair h J.other J.demand he hf heg.symm hfg.symm hef key.any
      (.inr hk) (.inr hl) J.exterior
  | @mixed e f k b r he hf heg hfg hk hb hr ht =>
    rw [J.priority_base h hpq he heg hk] at hk
    rw [J.priority_spoke h hpq hf hfg hb hr ht] at ht
    have key' : C.BasicKey f t := ⟨J.exterior,_,hb.nonbase,ht⟩
    by_cases hh : e = f
    · exact C.basic_not_base h J.other he (hh.symm ▸ key') hk
    exact C.exterior_pair h J.other J.demand he hf heg.symm hfg.symm hh key.any
      (.inr hk) key'.any J.exterior

end FanJoin

/-- Lemma 10.1, the two long edges cannot be partners in a basic contact. -/
theorem SpokeFan.no_common (A : C.SpokeFan a x y u P Q)
    (B : C.SpokeFan a' x' y' u' P' Q') (h : IsOptimal (triangles G) F)
    (ht : t ∉ extended G F) (hw : {s(x,y),s(x',y'),t} ∈ triangles G) : False := by
  have J : C.FanJoin a x y u P Q (tri a' x' y') s(x',y') t :=
    ⟨A,B.single,by simp [tri],ht,hw⟩
  have hn := B.distinct h.feasible
  simp at hn
  have hrt := B.red_ne (e := s(x,y)) (r := t) (by rw [insert_comm]; exact hw)
  have hx : s(a',x') ∈ tri a' x' y' := by simp [tri]
  have hy := tip_edge a' x' y'
  have hnx : s(a',x') ≠ s(x',y') := by rw [ne_eq,Sym2.eq_iff]; grind only
  have hny : s(a',y') ≠ s(x',y') := by rw [ne_eq,Sym2.eq_iff]; grind only
  have hxP := J.spoke_in_book h hx hnx B.spoke B.outer B.contact hrt
  have hxQ := J.flip.spoke_in_book h hx hnx B.spoke B.outer B.contact hrt
  have hyP := J.spoke_in_book h hy hny B.flip.spoke B.outer B.flip.contact hrt
  obtain ⟨hP,hc⟩ := mem_filter.mp A.first
  have hp := (mem_sdiff.mp hP).1
  obtain rfl := h.feasible.owner hp (mem_sdiff.mp (mem_filter.mp A.second).1).1 hxP hxQ
  obtain rfl := h.feasible.owner hp (mem_sdiff.mp (mem_filter.mp B.first).1).1 hxP B.left
  have hne := card_le_one.mp ((h.feasible.valid _ hp).closings_card hc) _
    (A.closure h.feasible A.right) _ (B.closure h.feasible hyP)
  exact disjoint_left.mp (J.separate h.feasible) (by simp [tri] : s(x,y) ∈ _)
    (hne.symm ▸ J.demand)

end Tuza.ColorPlan
