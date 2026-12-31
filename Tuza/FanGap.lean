import Tuza.CycleLists
import Tuza.Outside
import Tuza.TerminalTips

/-!
# Ordinary demands between two fans (§5, the no-chord case)

The exterior paired reds distinguish neighboring fixed fan tips. A mark
on a short ordinary demand avoids the exterior tip at its terminal and
all basic tips on its companion. When both basic lists already have two
tips, a full base contact on either demand gives a third distinct option.
-/

namespace Tuza.ColorPlan
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E S : Finset (Sym2 V)}
  {a b c x y z u v w : V} {i : PageGroup (Sym2 V)} {r k : Sym2 V}
  {p q : V → Prop}

/-- Tip of an ordinary witness whose loose edge is marked. -/
def HasMarkedTip (C : ColorPlan G F) (a x u : V) : Prop :=
  ∃ r ∈ C.marks, C.OpenTip a x u r

/-- Tip of a full witness on a released base. -/
def HasBaseTip (C : ColorPlan G F) (a x u : V) : Prop :=
  tri a x u ∈ triangles G ∧
    ∃ f d r, C.Calls f d ∧ C.Red r ∧ tri a x u = {s(a,x),f,r}

/-- The ordinary list enlarged by available marked or base contacts. -/
def FullTip (C : ColorPlan G F) (a x u : V) : Prop :=
  C.HasBasicTip a x u ∨ C.HasMarkedTip a x u ∨ C.HasBaseTip a x u

theorem MarkedReserve.tip (hm : C.MarkedReserve s(a,x) i) : ∃ u, C.HasMarkedTip a x u := by
  obtain ⟨hi,f,hf,r,hr,hred,ht⟩ := hm
  rw [zone,ite_eq_left hi] at hr
  have hm := hred.resolve_left fun hn => hn (C.block_subset_extended hi hr)
  obtain ⟨l,m,n,_,_,_,heq⟩ := (mem_triangles G).mp ht
  obtain ⟨u,hu⟩ := page_form (show s(a,x) ∈ tri l m n by rw [← heq]; simp)
  have htu := heq.trans hu
  exact ⟨u,r,hm,htu ▸ ht,⟨C.extra i,.inr ⟨i,hi,rfl,hr⟩⟩,f,hf,htu.symm⟩

theorem BaseKey.tip (hk : C.BaseKey s(a,x) k) : ∃ u, C.HasBaseTip a x u := by
  obtain ⟨f,d,r,hf,_,hr,ht⟩ := hk
  obtain ⟨l,m,n,_,_,_,heq⟩ := (mem_triangles G).mp ht
  obtain ⟨u,hu⟩ := page_form (show s(a,x) ∈ tri l m n by rw [← heq]; simp)
  have htu := heq.trans hu
  exact ⟨u,htu ▸ ht,f,d,r,hf,hr,htu.symm⟩

/-- The terminal-to-tip edge of a marked witness is never exterior. -/
theorem HasMarkedTip.terminal (hm : C.HasMarkedTip a x u) (hs : {S} ∈ F)
    (he : s(a,x) ∈ S) : s(a,u) ∈ extended G F := by
  obtain ⟨r,hr,ht⟩ := hm
  obtain ⟨i,hi,hri⟩ := C.inBlock _ hr
  obtain ⟨f,hf,htri⟩ := ht.edge
  have ha := tip_edge a x u
  rw [htri,mem_insert,mem_insert,mem_singleton] at ha
  rcases ha with h|h|h
  · exact h.symm ▸ mem_union_left _ (IsFeasible.single_sub hs he)
  · exact h.symm ▸ mem_union_left _ (in_old_support (mem_sdiff.mp hf).1)
  · exact h.symm ▸ C.block_subset_extended hi hri

/-- In particular, the same tip cannot require a marked loose edge on
one demand and an exterior loose edge on its companion. -/
theorem HasMarkedTip.not_basic (hm : C.HasMarkedTip a x u) (h : IsOptimal (triangles G) F)
    (hs : {S} ∈ F) (he : s(a,x) ∈ S) (hg : s(b,y) ∈ S) : ¬ C.HasBasicTip b y u := by
  rintro ⟨k,hk⟩
  obtain ⟨r,hr,ht⟩ := hm
  obtain ⟨i,hi,hri⟩ := C.inBlock _ hr
  obtain ⟨f,_,hT⟩ := ht.edge
  obtain ⟨g,_,hU⟩ := hk.openTip.edge
  have hm := ht.ends hT
  have hn := hk.openTip.ends hU
  have heq := (C.same_tip_tag h hs he hg (hT ▸ ht.triangle) (hU ▸ hk.1)
    (a := C.extra i) (b := k) (.inr ⟨i,hi,rfl,hri⟩) (.inl ⟨hk.2.1,rfl⟩)
    hm.1 hm.2 hn.1 hn.2).1
  exact hk.2.1 (heq ▸ C.block_subset_extended hi hri)

/-- An extra base contact adds a genuinely new tip to a basic list. -/
theorem HasBaseTip.not_basic (hm : C.HasBaseTip a x u) (h : IsOptimal (triangles G) F)
    (hs : {S} ∈ F) (he : s(a,x) ∈ S) : ¬ C.HasBasicTip a x u := by
  rintro ⟨k,hk⟩
  obtain ⟨ht,f,d,r,hf,hr,hT⟩ := hm
  obtain ⟨g,_,hU⟩ := hk.openTip.edge
  obtain ⟨i,hi,hfi,hdi⟩ := hf
  have hfo := support_subset_occupied (mem_filter.mp (C.ordinary hi)).1 (fixed_subset _ hfi)
  have heq := (C.basic_triangle_iff hs he hk.1 ht hU hT hfo hk.2.1).mpr rfl
  subst r
  exact C.basic_not_base h hs he hk.basic
    ⟨f,d,k,⟨i,hi,hfi,hdi⟩,.inl ⟨hk.2.1,rfl⟩,hr,hT ▸ ht⟩

/-- The short tips of two consecutive fans at the same terminal are
different by uniqueness of the paired red on omitted edges. -/
theorem OmittedSet.fixed_ne (L : C.OmittedSet E) (hab : s(a,b) ∈ E) (hac : s(a,c) ∈ E)
    (hne : b ≠ c) (hu : C.BasicKey s(a,b) s(a,u)) (hv : C.BasicKey s(a,c) s(a,v)) :
    u ≠ v := by
  rintro rfl
  have heq := L.unique _ hab _ hac _ hu hv
  rw [Sym2.eq_iff] at heq
  grind only

theorem OmittedSet.fan_adjacent (L : C.OmittedSet E) (h : IsOptimal (triangles G) F)
    (hs : {tri a b x} ∈ F) (ht : {tri a c y} ∈ F) (hab : s(a,b) ∈ E)
    (hac : s(a,c) ∈ E) (hne : b ≠ c)
    (hu : C.HasBasicTip a b u) (hu' : C.HasBasicTip a x u)
    (hv : C.HasBasicTip a c v) (hv' : C.HasBasicTip a y v) : u ≠ v :=
  L.fixed_ne hab hac hne (C.fan_basic_keys h hs hu hu').1 (C.fan_basic_keys h ht hv hv').1

/-- The two fixed tips across an ordinary gap also differ, since the
edge between their apices belongs to a single. -/
theorem fan_boundary_ne (h : IsOptimal (triangles G) F) (hs : {S} ∈ F)
    (he : s(a,c) ∈ S) (hu : C.BasicKey s(a,b) s(a,u))
    (hv : C.BasicKey s(c,b) s(c,v)) : u ≠ v := by
  rintro rfl
  have hedge {e k} (h : C.BasicKey e k) : k ∈ G.edgeSet := by
    obtain ⟨_,_,_,ht⟩ := h
    exact triangle_subset_edges G ht (by simp)
  have heq := C.unique_tagged_end h hs he he (by simp) (by simp)
    (k := s(a,u)) (l := s(c,u)) (.inl ⟨hu.1,rfl⟩) (.inl ⟨hv.1,rfl⟩) (hedge hu) (hedge hv)
  have hS := (h.feasible.valid _ hs).subset (mem_singleton_self _)
  exact (show G.Adj a c from triangle_subset_edges G hS he).ne heq

/-- Adding a marked option to the first list cannot produce a pinched
gap. The marked tip is neither the left boundary tip nor a basic tip
on the second demand. -/
theorem HasMarkedTip.no_gap (hm : C.HasMarkedTip a x w)
    (h : IsOptimal (triangles G) F) (hs : {tri a b x} ∈ F) (hu : s(a,u) ∉ extended G F)
    (hw : p w) (hq : ∀ t, q t → C.HasBasicTip b x t) : ¬Pinched p q u v := by
  rintro ⟨t,hp,hr⟩
  have hn : w ≠ u := fun heq => hu (heq ▸ hm.terminal hs (tip_edge _ _ _))
  have hwt := ((hp w).mp hw).resolve_left hn
  exact hm.not_basic h hs (tip_edge _ _ _) (by simp [tri] : s(b,x) ∈ tri a b x)
    (hq _ ((hr _).mpr (.inr hwt)))

/-- All ordinary strong gap cases. Each list already has two basic tips
and a third option is available on one side, or the shorter list can
be enlarged with a mark. -/
def OrdinaryGap (C : ColorPlan G F) (a b x : V) : Prop :=
  (Two (C.HasBasicTip a x) ∧ Two (C.HasBasicTip b x) ∧
    (Three (C.HasBasicTip a x) ∨ Three (C.HasBasicTip b x) ∨
      (∃ k, C.BaseKey s(a,x) k) ∨ ∃ k, C.BaseKey s(b,x) k)) ∨
  ((∃ u, C.HasBasicTip a x u) ∧ (∃ i, C.MarkedReserve s(a,x) i) ∧ Two (C.HasBasicTip b x)) ∨
  ((∃ v, C.HasBasicTip b x v) ∧ (∃ i, C.MarkedReserve s(b,x) i) ∧ Two (C.HasBasicTip a x))

/-- A pair of graph lists with the local properties needed on the cycle.
Each pair can use at most one nonbasic witness. -/
structure DemandLists (C : ColorPlan G F) (a b x : V) (p q : V → Prop) : Prop where
  lists : ListPair p q
  tips : ∀ u v, p u → q v →
    (C.FullTip a x u ∧ C.HasBasicTip b x v) ∨ (C.HasBasicTip a x u ∧ C.FullTip b x v)
  left : ∀ u, FixedTip p u → C.BasicKey s(a,b) s(a,u)
  right : ∀ v, FixedTip q v → C.BasicKey s(b,a) s(b,v)
  gap : ∀ u v, s(a,u) ∉ extended G F → s(b,v) ∉ extended G F → ¬Pinched p q u v

variable {p' q' : V → Prop}

theorem DemandLists.swap (L : C.DemandLists a b x p q) : C.DemandLists b a x q p := by
  refine ⟨L.lists.swap,?_,L.right,L.left,?_⟩
  · intro u v hu hv
    rcases L.tips _ _ hv hu with ⟨hf,hb⟩|⟨hb,hf⟩
    · exact .inr ⟨hb,hf⟩
    · exact .inl ⟨hf,hb⟩
  · rintro u v hu hv ⟨w,hq,hp⟩
    exact L.gap _ _ hv hu ⟨w,hp,hq⟩

omit [DecidableEq V] [Fintype V] in
private theorem no_gap_three (h : Three p ∨ Three q) : ¬Pinched p q u v :=
  clearGap_of_three (p := fun t => t = u) (s := fun t => t = v) h u v
    (fun _ => Iff.rfl) (fun _ => Iff.rfl)

theorem DemandLists.rich (hp : Two (C.HasBasicTip a x)) (hq : Two (C.HasBasicTip b x))
    (h : Three (C.HasBasicTip a x) ∨ Three (C.HasBasicTip b x)) :
    C.DemandLists a b x (C.HasBasicTip a x) (C.HasBasicTip b x) :=
  ⟨.ordinary hp hq,fun _ _ hu hv => .inl ⟨.inl hu,hv⟩,
    fun _ hu => False.elim (hp.not_fixed _ hu),fun _ hv => False.elim (hq.not_fixed _ hv),
    fun _ _ _ _ => no_gap_three h⟩

/-- A fan, with the short list already restricted to its prescribed tip. -/
theorem DemandLists.fan (h : IsOptimal (triangles G) F) (hs : {tri a b x} ∈ F)
    (hu : C.HasBasicTip a b u) (hfix : FixedTip (C.HasBasicTip a x) u)
    (hq : Three (C.HasBasicTip b x)) :
    C.DemandLists a b x (C.HasBasicTip a x) (C.HasBasicTip b x) := by
  refine ⟨.shortFirst hfix hq,fun _ _ hu hv => .inl ⟨.inl hu,hv⟩,?_,?_,
    fun _ _ _ _ => no_gap_three (.inr hq)⟩
  · intro v hv
    obtain rfl := (hfix v).mp ((hv v).mpr rfl)
    exact (C.fan_basic_keys h hs hu ((hfix _).mpr rfl)).1
  · intro v hv
    obtain ⟨w,hw,hne,_⟩ := hq.avoid v v
    exact False.elim (hne ((hv w).mp hw))

theorem DemandLists.marked (h : IsOptimal (triangles G) F) (hs : {tri a b x} ∈ F)
    (hu : C.HasBasicTip a x u) (hm : C.HasMarkedTip a x w) (hq : Two (C.HasBasicTip b x)) :
    C.DemandLists a b x (fun t => C.HasBasicTip a x t ∨ t = w) (C.HasBasicTip b x) := by
  have hne : u ≠ w := fun heq => hm.not_basic h hs (tip_edge _ _ _) (tip_edge _ _ _) (heq ▸ hu)
  have hp : Two (fun t => C.HasBasicTip a x t ∨ t = w) :=
    ⟨u,w,.inl hu,.inr rfl,hne⟩
  refine ⟨.ordinary hp hq,?_,fun _ h => False.elim (hp.not_fixed _ h),
    fun _ h => False.elim (hq.not_fixed _ h),?_⟩
  · rintro t v (ht|rfl) hv
    · exact .inl ⟨.inl ht,hv⟩
    · exact .inl ⟨.inr (.inl hm),hv⟩
  · intro u v hu _
    exact hm.no_gap h hs hu (.inr rfl) (fun _ ht => ht)

theorem DemandLists.base (h : IsOptimal (triangles G) F) (hs : {tri a b x} ∈ F)
    (hp : Two (C.HasBasicTip a x)) (hq : Two (C.HasBasicTip b x)) (hw : C.HasBaseTip a x w) :
    C.DemandLists a b x (fun t => C.HasBasicTip a x t ∨ t = w) (C.HasBasicTip b x) := by
  obtain ⟨u,v,hu,hv,huv⟩ := hp
  have hn := hw.not_basic h hs (tip_edge _ _ _)
  have hp' : Two (fun t => C.HasBasicTip a x t ∨ t = w) := ⟨u,v,.inl hu,.inl hv,huv⟩
  have hp₃ : Three (fun t => C.HasBasicTip a x t ∨ t = w) :=
    ⟨u,v,w,.inl hu,.inl hv,.inr rfl,huv,fun he => hn (he ▸ hu),fun he => hn (he ▸ hv)⟩
  refine ⟨.ordinary hp' hq,?_,fun _ h => False.elim (hp'.not_fixed _ h),
    fun _ h => False.elim (hq.not_fixed _ h),fun _ _ _ _ => no_gap_three (.inl hp₃)⟩
  rintro t v (ht|rfl) hv
  · exact .inl ⟨.inl ht,hv⟩
  · exact .inl ⟨.inr (.inr hw),hv⟩

theorem OrdinaryGap.lists (L : C.OrdinaryGap a b x)
    (h : IsOptimal (triangles G) F) (hs : {tri a b x} ∈ F) :
    ∃ p q, C.DemandLists a b x p q ∧ Two p ∧ Two q := by
  have hs' : {tri b a x} ∈ F := by rwa [tri_swap]
  have ordinary {p q} (H : C.DemandLists a b x p q)
      (hn : Two p) (hm : Two q) : ∃ p q, C.DemandLists a b x p q ∧ Two p ∧ Two q :=
    ⟨_,_,H,hn,hm⟩
  rcases L with ⟨hp,hq,h₃|h₃|⟨k,hk⟩|⟨k,hk⟩⟩|⟨⟨u,hu⟩,⟨i,hi⟩,hq⟩|⟨⟨v,hv⟩,⟨i,hi⟩,hp⟩
  · exact ordinary (.rich hp hq (.inl h₃)) hp hq
  · exact ordinary (.rich hp hq (.inr h₃)) hp hq
  · obtain ⟨w,hw⟩ := hk.tip
    obtain ⟨u,v,hu,hv,huv⟩ := hp
    exact ordinary (.base h hs ⟨u,v,hu,hv,huv⟩ hq hw) ⟨u,v,.inl hu,.inl hv,huv⟩ hq
  · obtain ⟨w,hw⟩ := hk.tip
    obtain ⟨u,v,hu,hv,huv⟩ := hq
    exact ordinary (DemandLists.base h hs' ⟨u,v,hu,hv,huv⟩ hp hw).swap
      hp ⟨u,v,.inl hu,.inl hv,huv⟩
  · obtain ⟨w,hw⟩ := hi.tip
    have hne : u ≠ w := fun heq => hw.not_basic h hs (tip_edge _ _ _) (tip_edge _ _ _) (heq ▸ hu)
    exact ordinary (.marked h hs hu hw hq) ⟨u,w,.inl hu,.inr rfl,hne⟩ hq
  · obtain ⟨w,hw⟩ := hi.tip
    have hne : v ≠ w := fun heq => hw.not_basic h hs' (tip_edge _ _ _) (tip_edge _ _ _) (heq ▸ hv)
    exact ordinary (DemandLists.marked h hs' hv hw hp).swap hp ⟨v,w,.inl hv,.inr rfl,hne⟩

/-- The gap between two fan tips can be filled with at most one
nonbasic witness, and hence at most one released base. -/
theorem OrdinaryGap.fill (L : C.OrdinaryGap a b x)
    (h : IsOptimal (triangles G) F) (hs : {tri a b x} ∈ F)
    (hu : s(a,u) ∉ extended G F) (hv : s(b,v) ∉ extended G F) :
    ∃ y z, ((C.FullTip a x y ∧ C.HasBasicTip b x z) ∨
      (C.HasBasicTip a x y ∧ C.FullTip b x z)) ∧ u ≠ y ∧ y ≠ z ∧ z ≠ v := by
  obtain ⟨p,q,D,hp,hq⟩ := L.lists h hs
  obtain ⟨y,z,hy,hz,hyu,hyz,hzv⟩ := (gap_two hp hq).mpr (D.gap _ _ hu hv)
  exact ⟨y,z,D.tips y z hy hz,hyu,hyz,hzv⟩

variable {p'' q'' : V → Prop}

theorem DemandLists.adjacent (A : C.DemandLists a b x p q) (B : C.DemandLists b c z p' q')
    (L : C.OmittedSet E) (hab : s(a,b) ∈ E) (hbc : s(b,c) ∈ E) (hac : a ≠ c) :
    AdjacentTips q p' := by
  intro u v hu hv
  rw [Sym2.eq_swap] at hab
  exact L.fixed_ne hab hbc hac (A.right u hu) (B.left v hv)

theorem DemandLists.clear (A : C.DemandLists a b x p q) (B : C.DemandLists b c z p' q')
    (D : C.DemandLists c a y p'' q'') : ClearGap q p' q' p'' := by
  intro u v hu hv
  exact B.gap _ _ (A.right u hu).1 (D.left v hv).1

/-- Select on the cycle ax,bx,bz,cz,cy,ay with inequalities between
neighboring tips. Individual eligible lists can be restricted in
advance to handle other conflicts. -/
theorem ThreeFrame.tip_cycle (M : C.ThreeFrame E a b c x y z) (L : C.OmittedSet E)
    (A : C.DemandLists a b x p q) (B : C.DemandLists b c z p' q')
    (D : C.DemandLists c a y p'' q'') : CycleSix p q p' q' p'' q'' := by
  obtain ⟨hab,hbc,hca⟩ := tri_distinct M.abc
  have hm : s(c,a) ∈ E := by rw [Sym2.eq_swap]; exact M.ac
  exact cycle_six_pairs A.lists B.lists D.lists (A.adjacent B L M.ab M.bc hca.symm)
    (B.adjacent D L M.bc hm hab.symm) (D.adjacent A L hm M.ab hbc.symm)
    (A.clear B D) (B.clear D A) (D.clear A B)

/-- Pairs for which all choices can be basic even when bracketed by
two fixed tips. A fan may have either terminal as apex. -/
inductive BasicPair (C : ColorPlan G F) (a b x : V) : Prop
  | ordinary (hp : Two (C.HasBasicTip a x)) (hq : Two (C.HasBasicTip b x))
      (large : Three (C.HasBasicTip a x) ∨ Three (C.HasBasicTip b x))
  | shortFirst {u : V} (hu : C.HasBasicTip a b u) (hx : FixedTip (C.HasBasicTip a x) u)
      (hl : Three (C.HasBasicTip b x))
  | shortLast {v : V} (hv : C.HasBasicTip b a v) (hx : FixedTip (C.HasBasicTip b x) v)
      (hl : Three (C.HasBasicTip a x))

theorem BasicPair.lists (A : C.BasicPair a b x) (h : IsOptimal (triangles G) F)
    (hs : {tri a b x} ∈ F) : C.DemandLists a b x (C.HasBasicTip a x) (C.HasBasicTip b x) := by
  rcases A with ⟨hp,hq,h₃⟩|⟨hu,hx,hl⟩|⟨hv,hx,hl⟩
  · exact .rich hp hq h₃
  · exact .fan h hs hu hx hl
  · exact (DemandLists.fan h (by rwa [tri_swap] : {tri b a x} ∈ F) hv hx hl).swap

theorem ThreeFrame.basic_cycle (M : C.ThreeFrame E a b c x y z)
    (h : IsOptimal (triangles G) F) (L : C.OmittedSet E)
    (A : C.BasicPair a b x) (B : C.BasicPair b c z) (D : C.BasicPair c a y) :
    CycleSix (C.HasBasicTip a x) (C.HasBasicTip b x) (C.HasBasicTip b z)
      (C.HasBasicTip c z) (C.HasBasicTip c y) (C.HasBasicTip a y) :=
  M.tip_cycle L (A.lists h M.abx) (B.lists h M.bcz)
    (D.lists h (by rw [tri_swap]; exact M.acy))

/-- If only the last pair can have a fixed tip, the other two pairs
need only two basic tips per demand, even with identical lists. -/
theorem ThreeFrame.one_fan_cycle (M : C.ThreeFrame E a b c x y z)
    (h : IsOptimal (triangles G) F)
    (ha : Two (C.HasBasicTip a x)) (hb : Two (C.HasBasicTip b x))
    (hb' : Two (C.HasBasicTip b z)) (hc : Two (C.HasBasicTip c z))
    (D : C.BasicPair c a y) :
    CycleSix (C.HasBasicTip a x) (C.HasBasicTip b x) (C.HasBasicTip b z)
      (C.HasBasicTip c z) (C.HasBasicTip c y) (C.HasBasicTip a y) := by
  have hd := D.lists h (by rw [tri_swap]; exact M.acy)
  exact cycle_six_pairs (.ordinary ha hb) (.ordinary hb' hc) hd.lists
    (adjacentTips_of_two (.inl hb)) (adjacentTips_of_two (.inl hc))
    (adjacentTips_of_two (.inr ha)) (clearGap_of_free_end (.inl hb))
    (clearGap_of_free_end (.inl hc)) (clearGap_of_free_end (.inr hb'))

/-- When the only gap that may need enlarging is the ordinary pair
on cy,ay, the selected cycle has at most one nonbasic witness in total. -/
theorem ThreeFrame.one_gap_cycle (M : C.ThreeFrame E a b c x y z)
    (h : IsOptimal (triangles G) F) (L : C.OmittedSet E)
    (A : C.BasicPair a b x) (B : C.BasicPair b c z) (D : C.OrdinaryGap c a y) :
    CycleSix (C.HasBasicTip a x) (C.HasBasicTip b x) (C.HasBasicTip b z)
      (C.HasBasicTip c z) (C.FullTip c y) (C.HasBasicTip a y) ∨
    CycleSix (C.HasBasicTip a x) (C.HasBasicTip b x) (C.HasBasicTip b z)
      (C.HasBasicTip c z) (C.HasBasicTip c y) (C.FullTip a y) := by
  obtain ⟨p,q,H,_,_⟩ := D.lists h (by rw [tri_swap]; exact M.acy)
  obtain ⟨l,m,n,r,s,t,hl,hm,hn,hr,hs,ht,hadj⟩ :=
    M.tip_cycle L (A.lists h M.abx) (B.lists h M.bcz) H
  rcases H.tips _ _ hs ht with ⟨hs,ht⟩|⟨hs,ht⟩
  · exact .inl ⟨l,m,n,r,s,t,hl,hm,hn,hr,hs,ht,hadj⟩
  · exact .inr ⟨l,m,n,r,s,t,hl,hm,hn,hr,hs,ht,hadj⟩

end Tuza.ColorPlan
