import Tuza.Short19KTeam

/-! # Actual D' and Z clients with destinations in §20, K, or both -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T U W : Edges V} {e f r k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

open Tuza.Requests (crossing)
namespace RegularIndex

theorem pair_single19 (X : C.RegularIndex) (i : ↥(C.scarceSites ∪ X.shortMembers)) :
    {i.val} ∈ F := by
  obtain ⟨j,_,he⟩ := mem_image.mp (X.main_sub (mem_union_right _ i.property))
  rw [← he]
  exact X.entry_single j

variable {X : C.RegularIndex}

structure ZK19Site (X : C.RegularIndex) (S : Edges V) where
  o : V
  x : V
  y : V
  u : V
  shape : S = tri o x y
  fan : C.ClassZ o x y u
  first : ↥(C.scarceSites ∪ X.shortMembers)
  left : s(x,u) ∈ first.val
  second : ↥(C.scarceSites ∪ X.shortMembers)
  right : s(y,u) ∈ second.val

namespace ZK19Site
variable (A : X.ZK19Site S)

def long : C.MarkBuy := fun _ _ => longCross s(A.x,A.y)

def requests (h : IsOptimal (triangles G) F) : Bool → C.KRequest19 X.shortMembers
  | false => ⟨S,A.first,s(A.o,A.x),s(A.x,A.u),s(A.o,A.u),by
      refine Eq.mpr (congrArg (fun T => C.PriorityJoin T A.first.val s(A.o,A.x) s(A.x,A.u) s(A.o,A.u)) A.shape) ?_
      exact A.fan.request h (X.pair_single19 A.first) A.left⟩
  | true => ⟨S,A.second,s(A.o,A.y),s(A.y,A.u),s(A.o,A.u),by
      refine Eq.mpr (congrArg (fun T => C.PriorityJoin T A.second.val s(A.o,A.y) s(A.y,A.u) s(A.o,A.u)) A.shape) ?_
      rw [tri_swap_last]
      exact A.fan.flip.request h (X.pair_single19 A.second) A.right⟩

theorem local_long : C.MarkBound A.long (fun b σ c => (A.long b σ c).card) 19 1 := by
  refine (MarkBound.exact_size (d := 2) ?_).relax (by decide) le_rfl
  intro σ
  exact (Cut.Reads.same s(A.x,A.y)).by_one _ fun c t hh => by simp [long,longCross,crossing,hh]

include h

theorem long_price :
    C.tallyWeight (fun b σ c => (A.long b σ c).card) = 58 := by
  have he := triangle_subset_edges G ((h.feasible.valid _ A.fan.single).subset
    (mem_singleton_self _)) (show s(A.x,A.y) ∈ tri A.o A.x A.y by simp [tri])
  rw [C.tally_exact]
  exact_mod_cast longCross_bill C he

theorem short_only {K : C.BlockKit} {b σ c}
    (I : C.Incidence S T e k) (hn : ¬K.secured b σ c T)
    (hd : Disjoint T (A.long b σ c)) :
    ∃ j, (A.requests h j).contact = T := by
  have I' := I
  rw [A.shape] at I'
  rcases A.fan.lengths.contact_cases h A.fan.single I' with ⟨_,ht⟩|he|⟨_,ht⟩
  · exact ⟨false,ht.symm⟩
  · have hc : crossing e c := (I.unpaid hn).1
    have hm : e ∈ T := by obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := I; simp
    subst e
    exact False.elim (disjoint_left.mp hd hm (by simp [long,longCross,hc]))
  exact ⟨true,ht.symm⟩

end ZK19Site

structure DK19Site (X : C.RegularIndex) (S : Edges V) where
  long : Sym2 V
  short : Sym2 V
  last : Sym2 V
  red : Sym2 V
  opposite : Sym2 V
  face : C.ThirdGrowth S long short last red
  basic : C.Primary short opposite red
  empty : C.fullTriangles last = ∅
  small : (C.baseTriangles short).card ≤ 1
  marked : ¬ ∃ b d t, C.SideBase S long short b d t ∧ t ∉ extended G F
  dest : ↥(C.scarceSites ∪ X.shortMembers)
  partner : opposite ∈ dest.val

namespace DK19Site
variable (D : X.DK19Site S) (K : C.BlockKit)

def request : C.KRequest19 X.shortMembers :=
  ⟨S,D.dest,D.short,D.opposite,D.red,D.face.single,(X.pair_single19 D.dest),
    D.face.second,D.partner,D.basic.outer,D.basic.triangle⟩

include h
theorem addition :
    ∃ Y : C.MarkBuy, (∀ σ c, Y true σ c = ∅) ∧ markBill (C := C) Y ≤ 11/2 ∧
      ∀ b σ c T, T ∈ C.baseTriangles D.short → ¬K.secured b σ c T → ¬Disjoint T (Y b σ c) := by
  by_cases he : C.baseTriangles D.short = ∅
  · exact ⟨fun _ _ _ => ∅,fun _ _ => rfl,by norm_num [markBill],by simp [he]⟩
  obtain ⟨T,ht⟩ := nonempty_iff_ne_empty.mpr he
  obtain ⟨hh,q,d,t,H,hr,rfl⟩ := C.mem_baseTriangles.mp ht
  have hm : t ∈ C.marks := hr.resolve_left fun ho =>
    D.marked ⟨q,d,t,⟨D.face.second,D.face.fg.symm,hh,H,hr⟩,ho⟩
  refine ⟨fun b σ c => if b then ∅ else K.payMark D.short q t (fun _ => True) σ c,fun _ _ => rfl,?_,?_⟩
  · simpa [markBill] using K.grouped_mark h.feasible hh hm
  intro b σ c T hT hu hd
  obtain rfl := card_le_one.mp D.small T hT _ ht
  have ha := BlockKit.unpaid_act hu (C.single_edge_blue h.feasible D.face.single D.face.second) (H.blue h.feasible)
  have ho : t ∉ K.buy b σ c := fun h' => hu ⟨t,by simp,.inr h'⟩
  cases b
  · exact disjoint_left.mp hd (by simp : D.short ∈ _)
      ((K.mark_hits (s := t) (P := fun _ => True) trivial ha).resolve_left ho)
  exact ho (K.paid_head h.feasible σ hm (Tuza.Requests.red_same hh c ha))

theorem payment :
    ∃ Y : C.MarkBuy, C.MarkBound Y (fun b σ c => (Y b σ c).card) 19 1 ∧
      C.tallyWeight (fun b σ c => (Y b σ c).card) ≤ 127/2 ∧
      ∀ b σ c T e k, C.Incidence S T e k → ¬K.secured b σ c T →
        Disjoint T (Y b σ c) → D.request.contact = T := by
  obtain ⟨Y,hy,hp,hY⟩ := D.addition h K
  refine ⟨fun b σ c => longCross D.long c ∪ Y b σ c,?_,?_,?_⟩
  · refine (MarkBound.exact_size (d := 2) ?_).relax (by decide) le_rfl
    intro σ
    exact (Cut.Reads.same D.long).by_one _ fun c t hh => by cases ht : Cut.same t D.long <;> simp [hy,longCross,crossing,hh,ht]
  · rw [C.tally_exact]
    have he := h.feasible.occupied_edges (IsFeasible.single_sub D.face.single D.face.first)
    have hb := MarkBuy.union_bound (C := C) (fun _ _ => longCross D.long) Y
    rw [longCross_bill C he] at hb
    have hu := hb.trans (add_le_add le_rfl hp)
    exact (Rat.cast_le (K := ℝ) |>.mpr hu).trans (by norm_num)
  intro b σ c T e k I hn hd
  rcases D.face.location h I.2.2.1 with he|he|he
  · subst e
    have hc : crossing D.long c := (I.unpaid hn).1
    exact False.elim (disjoint_left.mp hd I.demand_mem (mem_union_left _ (by simp [longCross,hc])))
  · subst e
    by_cases ht : T ∈ C.basicTriangles D.short
    · exact (D.face.short_basic D.basic ht).symm
    obtain ⟨_,_,_,J,rfl⟩ := D.face.actual_short (mem_sdiff.mpr ⟨I.full,ht⟩)
    exact False.elim (hY b σ c _ J.member hn (hd.mono_right subset_union_right))
  subst e
  exact False.elim (notMem_empty T (D.empty ▸ I.full))

end DK19Site

variable (X) (P : X.Plans) (K : C.BlockKit)
    {Z D : Finset (Edges V)} (A : ∀ i : Z, X.ZK19Site i.val) (B : ∀ i : D, X.DK19Site i.val)

def dzOrders19 (h : IsOptimal (triangles G) F) : (Z × Bool) ⊕ D → C.KRequest19 X.shortMembers :=
  Sum.elim (fun j => (A j.1).requests h j.2) (fun i => (B i).request)

include h hi A B in
theorem settle_DZK19 [Nonempty V] (L : C.KLabels X.shortMembers) :
    X.LocalPageTeam P K (X.mainGroup ∪ (Z ∪ D)) (X.selectedRule L)
      (169/2 * X.fanMembers.card +
        (86 * C.scarceSites.card + 14 * C.release.card + 86 * X.shortMembers.card) +
        (82 * Z.card + 151/2 * D.card - KRequest19.refund (X.dzOrders19 A B h)))
      19 (X.fanMembers.card + (packingNumber G + 2 * X.shortMembers.card) +
        (Z.card + (D.card : ℝ))) := by
  let R := X.dzOrders19 A B h
  let u (i : Z) : C.MarkTally := fun b σ c => ((A i).long b σ c).card
  have hu : C.MarkBound (MarkBuy.pack (fun i => (A i).long)) (fun b σ c => ∑ i, u i b σ c)
      19 Z.card := by
    simpa [u] using MarkBound.pack (fun i => (A i).local_long)
  have hb : C.tallyWeight (fun b σ c => ∑ i, u i b σ c) ≤ 58 * Z.card := by
    rw [C.tally_sum u]
    simp [u,fun i => (A i).long_price h,mul_comm]
  choose Y hl hp ht using (fun i => (B i).payment h K)
  let v (i : D) : C.MarkTally := fun b σ c => (Y i b σ c).card
  have hv : C.MarkBound (MarkBuy.pack Y) (fun b σ c => ∑ i, v i b σ c) 19 D.card := by
    simpa [v] using MarkBound.pack hl
  have hc : C.tallyWeight (fun b σ c => ∑ i, v i b σ c) ≤ 127/2 * D.card := by
    rw [C.tally_sum v]
    simpa [v,mul_comm] using sum_le_sum (s := univ) (fun i _ => hp i)
  have hh := (C.tally_add (fun b σ c => ∑ i, u i b σ c)
    (fun b σ c => ∑ i, v i b σ c)).le.trans (add_le_add hb hc)
  have he : 82 * (Z.card : ℝ) + 151/2 * D.card =
      (58 * Z.card + 127/2 * D.card) + 12 * Fintype.card ((Z × Bool) ⊕ D) := by
    simp; ring
  rw [he]
  refine X.settleK19 h hi P K R L (hu.union hv) hh ?_
  intro b σ c S hs T e k I _ hn hd
  rcases mem_union.mp hs with hs|hs
  · let i : Z := ⟨S,hs⟩
    have hm : (A i).long b σ c ⊆ MarkBuy.pack (fun i => (A i).long) b σ c :=
      subset_biUnion_of_mem (fun i => (A i).long b σ c) (mem_univ i)
    obtain ⟨j,hj⟩ := (A i).short_only h I hn (hd.mono_right (hm.trans subset_union_left))
    exact ⟨.inl (i,j),hj⟩
  let i : D := ⟨S,hs⟩
  have hm : Y i b σ c ⊆ MarkBuy.pack Y b σ c :=
    subset_biUnion_of_mem (fun i => Y i b σ c) (mem_univ i)
  exact ⟨.inr i,ht i b σ c _ _ _ I hn (hd.mono_right (hm.trans subset_union_right))⟩


end RegularIndex

end
end Tuza.ColorPlan

