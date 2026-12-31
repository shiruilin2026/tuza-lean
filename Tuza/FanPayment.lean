import Tuza.OrdinaryPolicy
import Tuza.RedPayment

/-! # Paying a fan with one demand and one shared red -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Edges V} {e f g r k : Sym2 V} {a x y u : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    {K : C.BlockKit} {b : Bool} {c : V → Bool} {σ : C.B → Fin 3}

def FanWitness (C : ColorPlan G F) (S : Edges V) (f r : Sym2 V) : Prop :=
  {S} ∈ F ∧ ∃ a x y u, S = tri a x y ∧ f = s(x,y) ∧ r = s(a,u) ∧ C.FanLengths a x y u

theorem short_unique (h₁ : C.basicTips a x = {u}) (ht : T ∈ C.basicTriangles s(a,x)) :
    T = tri a x u := by
  have hu : tri a x u ∈ C.basicTriangles s(a,x) :=
    C.basic_tip_triangle.mp (by simp [h₁])
  have hone : (C.basicTriangles s(a,x)).card = 1 := by rw [← C.card_basicTips,h₁,card_singleton]
  exact card_le_one.mp hone.le _ ht _ hu

theorem Incidence.unpaid (I : C.Incidence S T e k) (hn : ¬ K.secured b σ c T) :
    Cut.same c e = false ∧ ∃ r ∈ T, C.Red r ∧ Cut.same c r = true := by
  obtain ⟨ht,_,_,he,f,hf,r,hr,_,rfl⟩ := I
  have notPaid {d} (hd : d ∈ ({e,f,r} : Edges V)) (hblue : d ∈ C.blue) :
      Cut.same c d = false := Bool.eq_false_iff.mpr
        (fun hx => hn ⟨_,hd,.inl ⟨hblue,hx⟩⟩)
  have he' := notPaid (by simp) he
  exact ⟨he',_,by simp,hr,Trial.red_same ht he' (notPaid (by simp) hf)⟩

include h
theorem short_red_payment (hu : C.basicTips a x = {u}) (ht : T ∈ C.basicTriangles s(a,x))
    (hr : s(a,u) ∉ extended G F) (I : C.Incidence S T s(a,x) k)
    (hn : ¬ K.secured b σ c T) {A : Finset V} (hx : x ∈ A) (full : Bool) :
    ¬ Disjoint T (Cut.redPayment s(a,u) A full c) := by
  obtain ⟨he,r,hrT,hred,hc⟩ := I.unpaid hn
  have hs := short_unique hu ht
  obtain ⟨_,p,hp,t,hout,eq⟩ := C.mem_basicTriangles.mp ht
  have heq : s(a,u) ∈ T := by rw [hs]; exact tip_edge _ _ _
  have avoid : r ∉ occupied (F \ C.B) := C.red_out h.feasible hred
  have hblue := (mem_sdiff.mp I.2.2.2.1).1
  have hp' := (mem_sdiff.mp hp).1
  have eqr : r = t := by
    rw [eq,mem_insert,mem_insert,mem_singleton] at hrT
    grind only
  have hext : s(a,u) ∉ occupied (F \ C.B) := C.red_out h.feasible (.inl hr)
  have htu : s(a,u) = t := by
    rw [eq,mem_insert,mem_insert,mem_singleton] at heq
    grind only
  refine not_disjoint_iff.mpr ⟨s(a,u),heq,Cut.red_hit full ?_ hx (by simp : a ∈ s(a,u)) ?_⟩
  · simpa only [htu,eqr] using hc
  exact Ne.symm (by simpa using he : c a ≠ c x)

namespace FanWitness
variable (D : C.FanWitness S f r)
include D
omit h in
theorem long_mem : f ∈ S := by
  obtain ⟨_,a,x,y,u,rfl,rfl,_,_⟩ := D
  simp [tri]

omit h in
theorem red_actual : r ∈ G.edgeSet ∧ Apart r f := by
  obtain ⟨_,a,x,y,u,_,rfl,rfl,L⟩ := D
  have h₁ := (C.mem_basicTriangles.mp (C.basic_tip_triangle.mp
    (show u ∈ C.basicTips a x by simp [L.first]))).1
  have h₂ := (C.mem_basicTriangles.mp (C.basic_tip_triangle.mp
    (show u ∈ C.basicTips a y by simp [L.second]))).1
  refine ⟨triangle_subset_edges G h₁ (tip_edge _ _ _),?_⟩
  obtain ⟨hax,hxu,_⟩ := tri_distinct h₁
  obtain ⟨hay,hyu,_⟩ := tri_distinct h₂
  intro v hv hw
  simp only [Sym2.mem_iff] at hv hw
  grind only

include hi
theorem protection (I : C.Incidence S T e k) (hn : ¬ K.secured b σ c T)
    {A : Finset V} (ha : f.toFinset ⊆ A) (full : Bool) :
    ¬ Disjoint T (Cut.select G c {f} false ∪ Cut.redPayment r A full c) := by
  obtain ⟨hs,a,x,y,u,rfl,rfl,rfl,L⟩ := D
  have hx := (L.first_tip u).mpr rfl
  have hy := (L.second_tip u).mpr rfl
  have hf := C.fan_exclusion h hi hs hx hy (C.basic_tips_three L.long)
  have hr := (C.fan_basic_keys h hs hx hy).1.1
  rw [disjoint_union_right]
  have hm := I.2.2.1
  rw [tri,mem_insert,mem_insert,mem_singleton,eq_swap (a := y) (b := a)] at hm
  rcases hm with rfl|rfl|rfl
  · exact fun hd => short_red_payment h L.first
      ((hf _ (by simp)).2.1 _ _ I) hr I hn (ha (by simp)) full hd.2
  · obtain ⟨ht,_,_,_,g,_,t,_,_,eq⟩ := id I
    have het : s(x,y) ∈ T := by simp [eq]
    exact fun hd => disjoint_left.mp hd.1 het (paid_mem (triangle_subset_edges G ht het)
      (mem_singleton_self _) (I.unpaid hn).1)
  exact fun hd => short_red_payment h L.second
    ((hf _ (by simp)).2.1 _ _ I) hr I hn (ha (by simp)) full hd.2

end FanWitness
end
end Tuza.ColorPlan
