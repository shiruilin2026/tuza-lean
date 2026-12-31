import Tuza.SharedRSpoke

/-! # Growth on the third demand (§17)

The first demand has at least two basic contacts, the second a single
basic contact and the third none. Among weak singles this determines
the entire third list once it is nonempty.
-/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)


structure ThirdGrowth (C : ColorPlan G F) (S : Finset (Sym2 V)) (f g m r : Sym2 V) : Prop where
  single : {S} ∈ F
  first : f ∈ S
  second : g ∈ S
  last : m ∈ S
  fg : f ≠ g
  fm : f ≠ m
  gm : g ≠ m
  basic : C.BasicKey g r
  unique : ∀ k, C.BasicKey g k → k = r
  long : Two (C.BasicKey f)
  empty : ∀ k, ¬C.BasicKey m k
  noMark : ¬ ∃ i, C.MarkedReserve g i

namespace ThirdGrowth

include h in
theorem of_lengths (hs : {tri u v x} ∈ F)
    (hf : 2 ≤ (C.basicTriangles s(u,v)).card)
    (hg : (C.basicTriangles s(v,x)).card = 1)
    (hm : C.basicTriangles s(u,x) = ∅) (hw : ¬C.StrongLengths x u v) :
    ∃ r, C.ThirdGrowth (tri u v x) s(u,v) s(v,x) s(u,x) r := by
  have hn := tri_distinct ((h.feasible.valid _ hs).subset (mem_singleton_self _))
  have h₁ : s(u,v) ∈ tri u v x := by simp [tri]
  have h₂ : s(v,x) ∈ tri u v x := by simp [tri]
  have h₃ := tip_edge u v x
  obtain ⟨r,hr⟩ := card_eq_one.mp ((C.card_basicKeys hs h₂).trans hg)
  have hh : C.basicKeys s(u,x) = ∅ := card_eq_zero.mp (by rw [C.card_basicKeys hs h₃,hm,card_empty])
  refine ⟨r,hs,h₁,h₂,h₃,?_,?_,?_,?_,?_,C.two_basic hs h₁ hf,?_,?_⟩
  · rw [ne_eq,Sym2.eq_iff]; grind only
  · rw [ne_eq,Sym2.eq_iff]; grind only
  · rw [ne_eq,Sym2.eq_iff]; grind only
  · exact C.mem_basicKeys.mp (by rw [hr]; simp)
  · intro k hk
    exact mem_singleton.mp (hr ▸ C.mem_basicKeys.mpr hk : k ∈ ({r} : Finset _))
  · intro k hk
    exact notMem_empty _ (hh ▸ C.mem_basicKeys.mpr hk : k ∈ (∅ : Finset _))
  · intro hi
    apply hw
    left
    rw [OrdinaryLengths,eq_swap (a := x) (b := v)]
    exact ⟨hf,.inr ⟨hg,hi⟩⟩

variable (A : C.ThirdGrowth S f g m r)
include A

theorem second_plain (hk : C.PlainKey g k) : k = r := by
  obtain ⟨a,ha,s,hs,hr,ht⟩ := hk
  rcases hs with ⟨ho,rfl⟩|⟨i,hi,rfl,hz⟩
  · exact A.unique _ ⟨ho,a,ha,ht⟩
  exact (A.noMark ⟨i,hi,a,ha,s,by simpa [zone,hi] using hz,hr,ht⟩).elim

include h

theorem different (hk : C.AnyKey m k) (hn : k ≠ r) :
    C.BasicKey f r ∧ C.BasicKey f k ∧ C.basicKeys f = {r,k} := by
  have bound {p} (hp : C.BasicKey f p) : p = r ∨ p = k := by
    by_contra! he
    exact C.no_list_triple h A.single A.first A.second A.last A.fg A.fm A.gm
      hp.plain A.basic.plain hk he.1 he.2 hn.symm
  obtain ⟨p,hp,hpk⟩ := A.long.avoid k
  obtain ⟨q,hq,hqr⟩ := A.long.avoid r
  obtain rfl := (bound hp).resolve_right hpk
  obtain rfl := (bound hq).resolve_left hqr
  refine ⟨hp,hq,?_⟩
  ext t
  rw [mem_basicKeys,mem_insert,mem_singleton]
  exact ⟨bound,by rintro (rfl|rfl) <;> assumption⟩

theorem outside (hk : C.AnyKey m k) : k ∉ extended G F := by
  by_cases he : k = r
  · exact he.symm ▸ A.basic.1
  exact (A.different h hk he).2.1.1

theorem clear (k) : ¬C.PlainKey m k :=
  fun hk => A.empty k (C.exterior_basic h.feasible hk.loose (A.outside h hk.any))

theorem missed (hk : C.AnyKey m r) : ¬C.AnyKey f r :=
  fun hf => C.exterior_pair h A.single A.first A.second A.last A.fg A.fm A.gm
    hf A.basic.any hk A.basic.1

theorem same_key (hk : C.AnyKey m k) (hl : C.AnyKey m l) : k = l := by
  by_cases he : k = r
  · subst k
    by_contra hn
    exact A.missed h hk (A.different h hl (Ne.symm hn)).1.any
  have ha := A.different h hk he
  by_cases ht : l = r
  · exact False.elim (A.missed h (ht ▸ hl) ha.1.any)
  have hl' := C.mem_basicKeys.mpr (A.different h hl ht).2.1
  rw [ha.2.2,mem_insert,mem_singleton] at hl'
  exact ((hl'.resolve_left ht)).symm

theorem from_third (ht : T ∈ C.fullTriangles m) :
    ∃ a d t, C.SideBase S f m a d t ∧ t ∉ extended G F ∧ T = {m,a,t} := by
  obtain ⟨ht,a,ha,t,hr,rfl⟩ := C.mem_fullTriangles.mp ht
  obtain ⟨k,hk⟩ := C.tag_of_red hr
  by_cases hb : a ∈ bases (F \ C.B)
  · obtain ⟨i,hi,hbi⟩ := mem_biUnion.mp hb
    have hrel := C.released_base hi ha hbi
    obtain ⟨d,hd,_⟩ := C.input _ hrel
    have B : C.SideBase S f m a d t := ⟨A.last,A.fm.symm,ht,⟨i,hrel,hbi,hd⟩,hr⟩
    have ho := A.outside h (k := k) (.inr ⟨a,d,t,B.call,hk,hr,ht⟩)
    exact ⟨a,d,t,B,by rwa [C.exterior_tag hk ho],rfl⟩
  exact (A.clear h k ⟨a,mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,hb⟩,t,hk,hr,ht⟩).elim

theorem singleton (B : C.SideBase S f m a d t) : C.fullTriangles m = {{m,a,t}} := by
  obtain ⟨i,hi,hai,_⟩ := B.call
  obtain ⟨k,hk⟩ := C.tag_of_red B.red
  ext T
  rw [mem_singleton]
  constructor
  · intro ht
    obtain ⟨b,l,s,D,ho,rfl⟩ := A.from_third h ht
    have he := A.same_key h (.inr (D.exterior ho).2) (l := k)
      (.inr ⟨a,d,t,B.call,hk,B.red,B.triangle⟩)
    subst k
    rw [C.exterior_tag hk ho] at B ⊢
    exact contact_of_same_red D.triangle B.triangle rfl rfl
  · rintro rfl
    exact C.mem_fullTriangles.mpr
      ⟨B.triangle,a,C.released_blue h.feasible hi (fixed_subset _ hai),t,B.red,rfl⟩

end ThirdGrowth
end Tuza.ColorPlan
