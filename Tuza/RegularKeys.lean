import Tuza.ListKeys

/-!
# The nonregularity conclusions of Lemma 4.3

At an ordinary choice, a base contact and an opposite loose contact in
different classes determine the source base, its closing and the target
base endpoint. Two base classes on the same demand would require two
different bases in one book. Base contacts on opposite demands would put
the same vertex on the base and closing of a book.
-/

namespace Tuza.ColorPlan
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {x y z d : V} {i j : PageGroup (Sym2 V)}
  {a b k l : Sym2 V}

theorem OrdinaryChoice.swap {C : ColorPlan G F} (R : C.OrdinaryChoice x y d i j) :
    C.OrdinaryChoice y x d j i :=
  ⟨by rw [tri_swap]; exact R.triangle,R.right,R.left,R.diff.symm,R.second,R.first,
    R.second_spoke,R.first_spoke⟩

variable (C : ColorPlan G F)

/-- A tagged contact through one edge of a single cannot use a second
edge of that single as its partner. -/
theorem tagged_partner_out {S : Finset (Sym2 V)} {e w t : Sym2 V}
    (h : IsFeasible (triangles G) F) (hs : {S} ∈ F)
    (he : e ∈ S) (hu : {e,w,t} ∈ triangles G) (htt : C.Tag t a) : w ∉ S := by
  intro hw
  obtain ⟨u,v,r,rfl,rfl,rfl,hform⟩ := named_contact hu rfl
  have hvr := (tri_distinct (show tri u v r ∈ triangles G by rwa [← hform])).2.1
  have hS := (h.valid _ hs).subset (mem_singleton_self S)
  exact C.tag_out h htt (IsFeasible.single_sub (C.single_ordinary hs)
    (triangle_ends hS he hw (by simp) (by simp) hvr))

/-- A loose key in a class different from the opposite base key has
a single partner, including when the loose key is a reserve. -/
theorem base_loose_single {S : Finset (Sym2 V)} {e e' w t : Sym2 V}
    (h : IsOptimal (triangles G) F) (hs : {S} ∈ F)
    (he : e ∈ S) (he' : e' ∈ S) (hne : e ≠ e') (hk : C.BaseKey e k)
    (hw : w ∈ occupied (F \ C.B) \ bases (F \ C.B)) (htt : C.Tag t a)
    (hu : {e',w,t} ∈ triangles G) (hak : a ≠ k) :
    ∃ P, {P} ∈ F ∧ P ≠ S ∧ w ∈ P := by
  obtain ⟨f,c,r,hcall,htr,hr,ht⟩ := hk
  obtain ⟨hwo,hwn⟩ := mem_sdiff.mp hw
  have hwc : w ∈ core (F \ C.B) := by
    by_contra hn
    exact hak.symm (C.base_spoke_class h hs he he' hne ht hu rfl rfl hcall hr htr htt hwo hn)
  obtain ⟨m,hm,hwm⟩ := mem_biUnion.mp hwc
  have hmF := (mem_sdiff.mp hm).1
  rcases h.feasible.valid _ hmF with ⟨P,_,rfl⟩|⟨P,_,Q,_,hpq,_,rfl⟩
  · rw [fixed_single] at hwm
    exact ⟨P,hmF,fun heq => C.tagged_partner_out h.feasible hs he' hu htt (heq ▸ hwm),hwm⟩
  · exact False.elim (hwn (mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hm,card_pair hpq⟩,hwm⟩))

variable (h : IsOptimal (triangles G) F) (hs : {tri x y z} ∈ F)
    (R : C.OrdinaryChoice x y d i j)

include h hs R

/-- A single opposite loose key in a different class suffices for the
rigidity conclusion. The key of the base contact is recorded explicitly. -/
theorem base_loose_rigid (hk : C.BaseKey s(x,z) k) (ha : C.LooseKey s(y,z) a) (hak : a ≠ k) :
    ∃ u e, s(x,u) ∈ fixedEdges i ∧ C.Tag s(z,u) k ∧ e ∈ closings G i ∧
      d ∈ e ∧ e ∈ support j ∧ ∃ v, s(d,v) ∈ fixedEdges j := by
  obtain ⟨w,hw,t,htt,hu⟩ := ha
  have hxy := (tri_distinct ((h.feasible.valid _ hs).subset (mem_singleton_self _))).1
  have hne : s(x,z) ≠ s(y,z) := by simp only [Ne,Sym2.eq_iff]; grind only
  obtain ⟨P,hp,hpn,hwp⟩ := C.base_loose_single h hs (tip_edge _ _ _)
    (by simp [tri]) hne hk hw htt hu hak
  obtain ⟨f,e,r,⟨m,hm,hf,he⟩,htr,hr,ht⟩ := hk
  obtain ⟨β,α,u,hxz,rfl,rfl,hform⟩ := named_contact ht rfl
  have ht' : tri β α u ∈ triangles G := hform ▸ ht
  obtain ⟨hmi,hβ,hde,hej,hbase⟩ := C.base_rigid h hs R hxz.symm ht' hm hf he hr htr
    hp hpn hu rfl hwp htt hak.symm
  subst m β
  have hα : α = z := by rw [Sym2.eq_iff] at hxz; grind only
  subst α
  exact ⟨u,e,hf,htr,he,hde,hej,hbase⟩

/-- Two loose classes on one demand force uniqueness of the base class
on the other. -/
theorem medium_loose (ha : C.LooseKey s(y,z) a) (hb : C.LooseKey s(y,z) b)
    (hk : C.BaseKey s(x,z) k) (hl : C.BaseKey s(x,z) l) (hab : a ≠ b) : k = l := by
  have forced {q} (hq : C.BaseKey s(x,z) q) :
      ∃ u, s(x,u) ∈ fixedEdges i ∧ C.Tag s(z,u) q := by
    by_cases he : a = q
    · obtain ⟨u,_,hu,hk',_⟩ := C.base_loose_rigid h hs R hq hb (he ▸ hab.symm)
      exact ⟨u,hu,hk'⟩
    obtain ⟨u,_,hu,hk',_⟩ := C.base_loose_rigid h hs R hq ha he
    exact ⟨u,hu,hk'⟩
  obtain ⟨u,hu,htu⟩ := forced hk
  obtain ⟨v,hv,htv⟩ := forced hl
  obtain ⟨hi,hic⟩ := mem_filter.mp R.left
  have hc := (h.feasible.valid _ (mem_sdiff.mp hi).1).fixed_card (triangles_triple G)
  rw [ite_eq_left hic] at hc
  have heq := card_le_one.mp (by omega : (fixedEdges i).card ≤ 1) _ hu _ hv
  have huv : u = v := by rw [Sym2.eq_iff] at heq; grind only
  exact C.tag_unique h.feasible htu (huv.symm ▸ htv)

/-- The medium configuration excludes an ordinary choice. -/
theorem medium_nonregular (ha : C.BasicKey s(y,z) a) (hb : C.BasicKey s(y,z) b)
    (hk : C.BaseKey s(x,z) k) (hl : C.BaseKey s(x,z) l)
    (hab : a ≠ b) (hkl : k ≠ l) : False :=
  hkl (C.medium_loose h hs R ha.loose hb.loose hk hl hab)

/-- Each of the two opposite base contacts need only have one loose key
in a different class on the other demand. -/
theorem symmetric_loose (ha : C.LooseKey s(y,z) a) (hb : C.LooseKey s(x,z) b)
    (hk : C.BaseKey s(x,z) k) (hl : C.BaseKey s(y,z) l) (hak : a ≠ k) (hbl : b ≠ l) : False := by
  obtain ⟨_,_,_,_,_,_,_,v,hv⟩ := C.base_loose_rigid h hs R hk ha hak
  have hs' : {tri y x z} ∈ F := by rwa [tri_swap]
  obtain ⟨_,e,_,_,he,hde,_⟩ := C.base_loose_rigid h hs' R.swap hl hb hbl
  obtain ⟨hj,hjc⟩ := mem_filter.mp R.right
  have hjv := h.feasible.valid _ (mem_sdiff.mp hj).1
  exact (hjv.base_to_closing hjc hv he (by simp : d ∈ s(d,v)) hde).1 rfl

/-- The symmetric configuration excludes an ordinary choice, even if
the two basic witnesses have different tips. -/
theorem symmetric_nonregular (ha : C.BasicKey s(y,z) a) (hb : C.BasicKey s(x,z) b)
    (hk : C.BaseKey s(x,z) k) (hl : C.BaseKey s(y,z) l) (hak : a ≠ k) (hbl : b ≠ l) : False :=
  C.symmetric_loose h hs R ha.loose hb.loose hk hl hak hbl

end Tuza.ColorPlan
