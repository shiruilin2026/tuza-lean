import Tuza.MergedPool

/-! # The four-triangle exchange at a shared base endpoint -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H D : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {P : Finset (Finset (Sym2 V))} {S T W X Y : Finset (Sym2 V)}
    {e f g d k l m n r s t a b : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z q : V} {p : PageGroup (Sym2 V)}

theorem zone_cross (hf : IsFeasible (triangles G) F) (hp : p ∈ books F)
    (hd : s(x,y) ∈ C.zone p) (he : s(z,q) ∈ C.zone p) (ha : Apart s(x,y) s(z,q)) :
    (s(x,z) ∈ C.zone p ∧ s(y,q) ∈ C.zone p) ∨
    (s(x,q) ∈ C.zone p ∧ s(y,z) ∈ C.zone p) := by
  obtain ⟨hp,hc⟩ := mem_filter.mp hp
  have hv := hf.valid _ hp
  have hx := zone_on hd (show x ∈ _ by simp)
  have hy := zone_on hd (show y ∈ _ by simp)
  have hz := zone_on he (show z ∈ _ by simp)
  have hq := zone_on he (show q ∈ _ by simp)
  have hxy := (show G.Adj x y from zone_edge hf hp hd).ne
  have hzq := (show G.Adj z q from zone_edge hf hp he).ne
  have hxz : x ≠ z := fun hh => ha x (by simp) (by simp [hh])
  have hxq : x ≠ q := fun hh => ha x (by simp) (by simp [hh])
  have hyz : y ≠ z := fun hh => ha y (by simp) (by simp [hh])
  have hyq : y ≠ q := fun hh => ha y (by simp) (by simp [hh])
  have h1 := hv.missing_pair hc hx hz hq hxz hxq hzq
  have h2 := hv.missing_pair hc hy hz hq hyz hyq hzq
  have h3 := hv.missing_pair hc hz hx hy hxz.symm hyz.symm hxy
  have h4 := hv.missing_pair hc hq hx hy hxq.symm hyq.symm hxy
  rw [Sym2.eq_swap (a := z) (b := x),Sym2.eq_swap (a := z) (b := y)] at h3
  rw [Sym2.eq_swap (a := q) (b := x),Sym2.eq_swap (a := q) (b := y)] at h4
  have hz' : support p ⊆ C.zone p := fun _ hm => zone_mem_of_support hm
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;>
    rcases h3 with h3|h3 <;> rcases h4 with h4|h4
  all_goals first | exact .inl ⟨hz' (by assumption),hz' (by assumption)⟩ |
      exact .inr ⟨hz' (by assumption),hz' (by assumption)⟩

theorem joint_distinct (hf : IsFeasible (triangles G) F)
    (hi : {tri u v x,tri u v y} ∈ F) (hj : {tri u w z,tri u w q} ∈ F)
    (hij : ({tri u v x,tri u v y} : PageGroup _) ≠ {tri u w z,tri u w q})
    (hxy : x ≠ y) (hzq : z ≠ q) : [u,v,w,x,y,z,q].Nodup := by
  have hvx := tri_distinct ((hf.valid _ hi).subset (by simp : tri u v x ∈ _))
  have hvy := tri_distinct ((hf.valid _ hi).subset (by simp : tri u v y ∈ _))
  have hwz := tri_distinct ((hf.valid _ hj).subset (by simp : tri u w z ∈ _))
  have hwq := tri_distinct ((hf.valid _ hj).subset (by simp : tri u w q ∈ _))
  have sep (a b) (ha : a = v ∨ a = x ∨ a = y) (hb : b = w ∨ b = z ∨ b = q) :
      a ≠ b := by
    rintro rfl
    refine disjoint_left.mp (hf.disjoint hi hj hij) (show s(u,a) ∈ _ from ?_) ?_
    · rcases ha with rfl|rfl|rfl <;> simp [tri_edges]
    · rcases hb with rfl|rfl|rfl <;> simp [tri_edges]
  simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil]
  grind only

include h in
theorem MergedRequests.joint_row (A : C.MergedRequests D P s(u,v) s(u,w) r)
    (hr : r ∉ extended G F) (hi : i ∈ books (F \ C.B)) (hj : j ∈ books (F \ C.B))
    (hp : p ∈ books F) (hf : s(u,v) ∈ fixedEdges i) (hg : s(u,w) ∈ fixedEdges j)
    (hdi : s(x,y) ∈ closings G i) (hej : s(z,q) ∈ closings G j)
    (hd : s(x,y) ∈ C.zone p) (he : s(z,q) ∈ C.zone p)
    (hij : i ≠ j) (hxz : s(x,z) ∈ C.zone p) (hyq : s(y,q) ∈ C.zone p) : False := by
  have hip := request_target_ne hi hdi hd
  have hjp := request_target_ne hj hej he
  obtain ⟨him,hic⟩ := mem_filter.mp hi
  obtain ⟨hjm,hjc⟩ := mem_filter.mp hj
  have hiF := (mem_sdiff.mp him).1
  have hjF := (mem_sdiff.mp hjm).1
  obtain rfl := (h.feasible.valid _ hiF).source_at hic hf hdi
  obtain rfl := (h.feasible.valid _ hjF).source_at hjc hg hej
  have hn := joint_distinct h.feasible hiF hjF hij
    (show G.Adj x y from (mem_closings.mp hdi).1).ne
    (show G.Adj z q from (mem_closings.mp hej).1).ne
  have row := (((Replacement.single v x y).join (Replacement.single w z q)).join
    (Replacement.single u x z)).join (Replacement.single u y q)
  refine A.pool h hr hi hj hp hf hg hij hip hjp row ?_ ?_
  · simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at hn
    simp only [List.cons_append,List.nil_append,List.nodup_cons,List.nodup_nil,
      List.mem_cons,List.not_mem_nil,Sym2.eq_iff]
    grind only
  intro e hm
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil] at hm
  simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at hn
  clear * - hm hd he hxz hyq hn
  simp only [or_false] at hm
  rcases hm with (((rfl|rfl|rfl)|(rfl|rfl|rfl))|(rfl|rfl|rfl))|rfl|rfl|rfl
  all_goals simp only [support_pair,mem_union,book_sides,mem_insert,mem_singleton,ne_eq,Sym2.eq_iff]
  all_goals grind only

end Tuza.ColorPlan

