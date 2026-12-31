import Tuza.PairFrame
import Tuza.PackCycle
import Tuza.PackChords
import Tuza.ManyPartners
import Tuza.CycleLists

/-!
# Four witnesses and a spoke (§5)

After exposing the selected loose edges, insert abc and attach or
insert the four witnesses. The score gain before paying for bc is
one. Paying for the spoke still leaves a strict decrease in group
count in the event of a tie.
-/

namespace Tuza.ColorPlan
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {E : Finset (Sym2 V)} {a b c x y u v t : V} {e r k : Sym2 V}
    {p : Sym2 V → Prop}

def AllowedTip (C : ColorPlan G F) (p : Sym2 V → Prop) (u v t : V) : Prop :=
  ∃ r, C.OpenTip u v t r ∧ p r

theorem HasBasicTip.allowed (w : C.HasBasicTip u v t)
    (hp : ∀ r, r ∉ extended G F → p r) : C.AllowedTip p u v t := by
  obtain ⟨r,hr⟩ := w
  exact ⟨r,hr.openTip,hp r hr.2.1⟩

def NoCross (C : ColorPlan G F) (b c x y : V) : Prop :=
  ∀ r ∈ ({s(c, x),s(b, y)} : Finset (Sym2 V)), r ∈ G.edgeSet → ∀ k, ¬ C.Tag r k

/-- The two singles removed in the path exchange. -/
def pairGroups (a b c x y : V) : GroupFamily (Sym2 V) := {{tri a b x},{tri a c y}}

namespace PairFrame
variable (M : C.PairFrame E a b c x y)
include M

theorem removed_sub : pairGroups a b c x y ⊆ F \ C.B :=
  insert_subset (C.single_ordinary M.abx) (singleton_subset_iff.mpr (C.single_ordinary M.acy))

omit M [Fintype V] in
theorem removed_support : occupied (pairGroups a b c x y) = tri a b x ∪ tri a c y := by
  rw [pairGroups,occupied,biUnion_insert]
  simp

omit M [Fintype V] in
theorem removed_within : Within (pairGroups a b c x y) {a,b,c,x,y} :=
  Within.add (Within.one (by simp) (by simp) (by simp)) (by simp) (by simp) (by simp)

theorem removed_cost : (pairGroups a b c x y).card = 2 ∧ score (pairGroups a b c x y) = 6 := by
  have hd := M.nodup
  simp at hd
  have hn : tri a b x ≠ tri a c y := by
    intro hh
    have hm : s(a, b) ∈ tri a c y := by rw [← hh]; simp [tri]
    simp only [tri_edges,mem_insert,mem_singleton,Sym2.eq_iff] at hm
    grind only
  have hn' : {tri a b x} ≠ ({tri a c y} : PageGroup (Sym2 V)) := by simpa using hn
  refine ⟨card_pair hn',?_⟩
  have hh : pairGroups a b c x y = {{tri a b x}} ∪ {{tri a c y}} := by
    rw [singleton_union]; rfl
  rw [hh,score_union (disjoint_singleton_left.mpr (by simpa using hn')),score_single,score_single]

theorem spoke_remains (h : IsFeasible (triangles G) H) (ho : F \ C.B ⊆ H) :
    s(b, c) ∉ core (H \ pairGroups a b c x y) := by
  intro hm
  obtain ⟨i,hi,hfi⟩ := mem_biUnion.mp hm
  exact M.bc.off_core h ho (mem_biUnion.mpr ⟨i,(mem_sdiff.mp hi).1,hfi⟩)

omit M [Fintype V] in
theorem main_edges (he : e ∈ tri a b c) :
    e ∈ occupied (pairGroups a b c x y) ∨ e = s(b, c) := by
  rw [removed_support]
  rw [tri_edges,mem_insert,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl <;> simp [tri]

/-- This step works after any exposure preserving the ordinary family. -/
theorem contradiction_of_prepared (h : IsOptimal (triangles G) H) (ho : F \ C.B ⊆ H)
    {Q : Finset (Finset (Sym2 V))} (hq : Prepared G H (pairGroups a b c x y) {tri a b c} Q 4) :
    False := by
  have hd := Subset.trans M.removed_sub ho
  have hp : IsPacking (triangles G) {tri a b c} := by simp [IsPacking,M.abc]
  refine h.many_partners_spoke (triangles_triple G) hd hp hq.pack hq.clear
    (M.spoke_remains h.feasible ho) ?_ hq.paid ?_ ?_
  · intro e he _
    exact main_edges (by simpa using he)
  · rw [M.removed_cost.2,hq.size,card_singleton]
  · exact .inl (by rw [M.removed_cost.1,card_singleton]; decide)

variable (hf : IsFeasible (triangles G) F) (hc : C.NoCross b c x y)
    (h : IsOptimal (triangles G) H) (ho : F \ C.B ⊆ H)
    (hfree : ∀ r, p r → r ∉ occupied H)
    (hxy : s(x, y) ∈ G.edgeSet → ¬ p s(x, y))

include hf hc in
theorem forced_chord (he : s(u, v) ∈ tri a b x ∪ tri a c y) (w : C.OpenTip u v t r)
    (ht : t ∈ ({a,b,c,x,y} : Finset V)) : r = s(x, y) ∧ r ∈ G.edgeSet := by
  obtain ⟨k,hk⟩ := w.classed
  obtain ⟨_,_,heq⟩ := w.edge
  have her : r ∈ G.edgeSet := triangle_subset_edges G w.triangle (by simp [heq])
  refine ⟨?_,her⟩
  have hh := M.internal_open hf he w ht
  simp only [mem_insert,mem_singleton] at hh
  exact (hh.resolve_left (fun hr => hc r (by simp [hr]) her k hk)).resolve_left
    fun hr => hc r (by simp [hr]) her k hk

include hf hc h ho hfree hxy in
theorem ready (he : s(u, v) ∈ tri a b x ∪ tri a c y) (w : C.AllowedTip p u v t) :
    AtDemand G H (pairGroups a b c x y) u v t ∧ t ∉ ({a,b,c,x,y} : Finset V) := by
  obtain ⟨r,wr,hr⟩ := w
  have ht : t ∉ ({a,b,c,x,y} : Finset V) := by
    intro ht
    obtain ⟨rfl,hm⟩ := M.forced_chord hf hc he wr ht
    exact hxy hm hr
  exact ⟨wr.ready h.feasible ho (Subset.trans M.removed_sub ho) removed_within ht
    (by rw [removed_support]; exact he) (hfree _ hr),ht⟩

include hf hc h ho hfree hxy in
/-- Any four exposed open contacts with different consecutive tips suffice. -/
theorem exposed_path (hp : PathFour (C.AllowedTip p b x) (C.AllowedTip p a x)
    (C.AllowedTip p a y) (C.AllowedTip p c y)) : False := by
  obtain ⟨_,_,_,_,h₀,h₁,h₂,h₃,h₀₁,h₁₂,h₂₃⟩ := hp
  obtain ⟨w₀,t₀⟩ := M.ready hf hc h ho hfree hxy (by simp [tri]) h₀
  obtain ⟨w₁,t₁⟩ := M.ready hf hc h ho hfree hxy (by simp [tri_edges]) h₁
  obtain ⟨w₂,t₂⟩ := M.ready hf hc h ho hfree hxy (by simp [tri_edges]) h₂
  obtain ⟨w₃,t₃⟩ := M.ready hf hc h ho hfree hxy (by simp [tri]) h₃
  obtain ⟨_,hq⟩ := Prepared.path M.nodup w₀ t₀ w₁ t₁ w₂ t₂ w₃ t₃ h₀₁ h₁₂ h₂₃
  exact M.contradiction_of_prepared h ho hq

theorem basic_path (h : IsOptimal (triangles G) F) (hc : C.NoCross b c x y)
    (hxy : s(x, y) ∈ G.edgeSet → s(x, y) ∈ extended G F)
    (hp : PathFour (C.HasBasicTip b x) (C.HasBasicTip a x)
      (C.HasBasicTip a y) (C.HasBasicTip c y)) : False := by
  obtain ⟨u,v,t,w,h₀,h₁,h₂,h₃,h₀₁,h₁₂,h₂₃⟩ := hp
  have hfree (r) (hr : r ∉ extended G F) : r ∉ occupied F := fun hm => hr (mem_union_left _ hm)
  exact M.exposed_path h.feasible hc h sdiff_subset (p := fun r => r ∉ extended G F) hfree
    (fun hm hn => hn (hxy hm)) ⟨u,v,t,w,h₀.allowed (fun _ => id),h₁.allowed (fun _ => id),
      h₂.allowed (fun _ => id),h₃.allowed (fun _ => id),h₀₁,h₁₂,h₂₃⟩

theorem no_chord_two (h : IsOptimal (triangles G) F) (hn : C.PairClear b c x y)
    (h₀ : Two (C.HasBasicTip b x)) (h₁ : Two (C.HasBasicTip a x))
    (h₂ : Two (C.HasBasicTip a y)) (h₃ : Two (C.HasBasicTip c y)) : False := by
  have hc : C.NoCross b c x y := by
    intro r hr
    exact hn r (by simp at hr ⊢; tauto)
  exact M.basic_path h hc (fun hm => by_contra fun hx =>
    hn _ (by simp) hm _ (.inl ⟨hx,rfl⟩)) (path_four h₀ h₁ h₂ h₃)

/-- With the cross pairs excluded, any internal basic witness has xy
as its unique exterior edge. Distinct tips cannot both use it. -/
theorem external_basic (h : IsFeasible (triangles G) F) (hc : C.NoCross b c x y)
    (he : s(u, v) ∈ tri a b x ∪ tri a c y) (ht : Two (C.HasBasicTip u v)) :
    ∃ t, C.HasBasicTip u v t ∧ t ∉ ({a,b,c,x,y} : Finset V) := by
  obtain ⟨t,w,⟨k,hk⟩,⟨l,hl⟩,hne⟩ := ht
  by_cases hn : t ∈ ({a,b,c,x,y} : Finset V)
  · refine ⟨w,⟨l,hl⟩,fun hw => hk.ne hl hne ?_⟩
    exact (M.forced_chord h hc he hk.openTip hn).1.trans
      (M.forced_chord h hc he hl.openTip hw).1.symm
  exact ⟨t,⟨k,hk⟩,hn⟩

theorem chord_triangle (h : IsFeasible (triangles G) F)
    (hxy : s(x, y) ∈ G.edgeSet) : tri a x y ∈ triangles G := by
  have habx := (h.valid _ M.abx).subset (mem_singleton_self _)
  have hacy := (h.valid _ M.acy).subset (mem_singleton_self _)
  exact triangle_mem G (triangle_subset_edges G habx (tip_edge a b x)) hxy
    (show G.Adj a y from triangle_subset_edges G hacy (tip_edge a c y)).symm

/-- Inserting the chord triangle and the omitted triangle scores six
points. With the two end witnesses the exchange is strictly improving
even after paying for the ordinary spoke bc. -/
theorem chord_prepared (h : IsOptimal (triangles G) H) (ho : F \ C.B ⊆ H)
    (ht : tri a x y ∈ triangles G) (hout : s(x, y) ∉ occupied H)
    {Q : Finset (Finset (Sym2 V))}
    (hq : Prepared G H (pairGroups a b c x y) {tri a b c,tri a x y} Q 2) : False := by
  have hn := M.nodup
  simp at hn
  have hd : Disjoint (tri a b c) (tri a x y) := by
    simp only [tri_edges,disjoint_insert_left,disjoint_singleton_left,mem_insert,
      mem_singleton,Sym2.eq_iff]
    grind only
  have hne : tri a b c ≠ tri a x y := fun hh =>
    disjoint_left.mp hd (tip_edge _ _ _) (hh ▸ tip_edge _ _ _)
  have hp : IsPacking (triangles G) {tri a x y} := by simp [IsPacking,ht]
  have hp' := hp.insert M.abc (by simpa using hd)
  refine h.many_partners_spoke (triangles_triple G) (Subset.trans M.removed_sub ho)
    hp' hq.pack hq.clear (M.spoke_remains h.feasible ho) ?_ hq.paid ?_ ?_
  · intro t he hocc
    have hmem : t ∈ tri a b c ∨ t ∈ tri a x y := by simpa [biUnion_insert] using he
    rcases hmem with he|he
    · exact main_edges he
    rw [tri_edges,mem_insert,mem_insert,mem_singleton] at he
    left
    rw [removed_support]
    rcases he with rfl|rfl|rfl
    · exact mem_union_left _ (tip_edge _ _ _)
    · contradiction
    · exact mem_union_right _ (tip_edge _ _ _)
  · rw [M.removed_cost.2,hq.size,card_pair hne]
    decide
  · exact .inr (by rw [M.removed_cost.2,hq.size,card_pair hne]; decide)

/-- Only the two end lists need two basic options in the exterior
chord case. -/
theorem chord_ends (h : IsOptimal (triangles G) F) (hc : C.NoCross b c x y)
    (hxy : s(x, y) ∈ G.edgeSet) (hext : s(x, y) ∉ extended G F)
    (h₀ : Two (C.HasBasicTip b x)) (h₃ : Two (C.HasBasicTip c y)) : False := by
  obtain ⟨u,hu,hux⟩ := M.external_basic h.feasible hc (by simp [tri]) h₀
  obtain ⟨v,hv,hvx⟩ := M.external_basic h.feasible hc (by simp [tri]) h₃
  have hd : pairGroups a b c x y ⊆ F := Subset.trans M.removed_sub sdiff_subset
  have w₀ := hu.ready h.feasible hd removed_within hux (by rw [removed_support]; simp [tri])
  have w₃ := hv.ready h.feasible hd removed_within hvx (by rw [removed_support]; simp [tri])
  obtain ⟨_,hq⟩ := Prepared.chordEnds M.nodup w₀ hux w₃ hvx
  exact M.chord_prepared h sdiff_subset (M.chord_triangle h.feasible hxy)
    (fun hm => hext (mem_union_left _ hm)) hq

/-- The four-list case of the two-omission exclusion, with arbitrary xy. -/
theorem no_pair_two (h : IsOptimal (triangles G) F) (hc : C.NoCross b c x y)
    (h₀ : Two (C.HasBasicTip b x)) (h₁ : Two (C.HasBasicTip a x))
    (h₂ : Two (C.HasBasicTip a y)) (h₃ : Two (C.HasBasicTip c y)) : False := by
  by_cases hxy : s(x, y) ∈ G.edgeSet → s(x, y) ∈ extended G F
  · exact M.basic_path h hc hxy (path_four h₀ h₁ h₂ h₃)
  push Not at hxy
  exact M.chord_ends h hc hxy.1 hxy.2 h₀ h₃

theorem no_pair_keys (h : IsOptimal (triangles G) F) (hc : C.NoCross b c x y)
    (h₀ : Two (C.BasicKey s(b, x))) (h₁ : Two (C.BasicKey s(a, x)))
    (h₂ : Two (C.BasicKey s(a, y))) (h₃ : Two (C.BasicKey s(c, y))) : False :=
  M.no_pair_two h hc (h₀.basic_tips M.abx (by simp [tri])) (h₁.basic_tips M.abx (tip_edge _ _ _))
    (h₂.basic_tips M.acy (tip_edge _ _ _)) (h₃.basic_tips M.acy (by simp [tri]))

end PairFrame
end Tuza.ColorPlan
