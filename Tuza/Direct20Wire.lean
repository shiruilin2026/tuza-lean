import Tuza.Direct20Affected
import Tuza.Draft19Select

/-! ## Sections 19–20. Sending a list of common contacts to the priority sites

A contact is an unordered triple. The ordinary and priority sides of a
call and the exterior red are uniquely determined by the triple. A list
may therefore contain contacts of other sorts as well. Their price here
is zero. -/
namespace Tuza.ColorPlan.RegularIndex.Draft14.Direct20
open Finset Sym2 FullCut Tuza.Requests
open Credits (bit)
open Credits.Priority (key wins_pair)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {K : C.BlockKit} {P : X.Plans}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    {S T W Z : Edges V} {e f g p r k t : Sym2 V} {i j : Fin (singleCount F)}
    {σ : C.B → Fin 3} {c : V → Bool} {b : Bool} {w : JointDraw V} {s : Coin V}


structure Call (X : C.RegularIndex) (T : Edges V) where
  i : Fin (singleCount F)
  j : Fin (singleCount F)
  e : Sym2 V
  f : Sym2 V
  r : Sym2 V
  source : i ∈ late X
  target : j ∈ team X
  joined : C.PriorityJoin (X.entry i) (X.entry j) e f r
  eq : T = {e,f,r}

namespace Call
variable (z y : Call X T)

theorem off : z.i ∉ team X := (mem_sdiff.mp z.source).2
theorem main : X.entry z.j ∈ X.mainGroup := (in_team X).mp z.target

theorem mem (x : Sym2 V) (hx : x ∈ ({z.e,z.f,z.r} : Edges V)) : x ∈ T := by
  rw [z.eq]; exact hx

theorem source_meets : ¬ Disjoint T (X.entry z.i) :=
  not_disjoint_iff.mpr ⟨_,z.mem _ (by simp),z.joined.first⟩

theorem target_meets : ¬ Disjoint T (X.entry z.j) :=
  not_disjoint_iff.mpr ⟨_,z.mem _ (by simp),z.joined.second⟩

def request (ha : X.entry z.j ∈ C.scarceSites) : C.Short19Request :=
  ⟨_,⟨_,ha⟩,_,_,_,z.joined⟩

include h
theorem source_unique (hu : i ∉ team X) (hm : ¬Disjoint T (X.entry i)) : i = z.i := by
  obtain ⟨e,he,hi⟩ := not_disjoint_iff.mp hm
  rw [z.eq,mem_insert,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · exact X.away h hi z.joined.first
  · exact (hu ((X.away h hi z.joined.second).symm ▸ z.target)).elim
  exact (z.joined.outer (mem_union_left _ (IsFeasible.single_sub (X.entry_single i) hi))).elim

theorem target_unique (hu : j ∈ team X) (hm : ¬Disjoint T (X.entry j)) : j = z.j := by
  obtain ⟨e,he,hj⟩ := not_disjoint_iff.mp hm
  rw [z.eq,mem_insert,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · exact (z.off ((X.away h hj z.joined.first) ▸ hu)).elim
  · exact X.away h hj z.joined.second
  exact (z.joined.outer (mem_union_left _ (IsFeasible.single_sub (X.entry_single j) hj))).elim

theorem unique : z = y := by
  have hi := y.source_unique h z.off z.source_meets
  have hj := y.target_unique h z.target z.target_meets
  have hq := y.eq.symm.trans z.eq
  have he := X.join_right h y.joined.flip (hi ▸ z.joined.first)
    (by rw [insert_comm,hq]; simp)
  have hf := X.join_right h y.joined (hj ▸ z.joined.second)
    (by rw [hq]; simp)
  have hr : z.r = y.r := by
    have hm : z.r ∈ ({y.e,y.f,y.r} : Edges V) := by rw [hq];simp
    rw [mem_insert,mem_insert,mem_singleton] at hm
    rcases hm with hm|hm|hm
    · exact (z.joined.outer (hm.symm ▸ mem_union_left _
        (IsFeasible.single_sub y.joined.left y.joined.first))).elim
    · exact (z.joined.outer (hm.symm ▸ mem_union_left _
        (IsFeasible.single_sub y.joined.right y.joined.second))).elim
    exact hm
  cases z
  cases y
  simp only at hi hj he hf hr
  subst_vars
  rfl

end Call

structure Wire (X : C.RegularIndex) where
  L : C.KLabels X.shortMembers
  M : ShortGrouping X.shortMembers L.red L.spoke
  Y : C.ScarceTable
  normalized : Y.normalized
  long : Edges V → Sym2 V
  fan : ∀ S ∈ X.fanMembers, C.AtY S (long S)
  U : Finset (Edges V)
  pre : Finset (Edges V)

namespace Wire
variable (W : Wire X)

include h hi in
theorem choose [Nonempty V] (U pre : Finset (Edges V)) :
    ∃ W : Wire X, W.U = U ∧ W.pre = pre := by
  obtain ⟨L⟩ := labels X
  obtain ⟨M⟩ := L.group_exists
  obtain ⟨Y,hy⟩ := scarce_tail_table h hi
  obtain ⟨long,hf⟩ := X.choose_Y
  exact ⟨⟨L,M,Y,hy,long,fun _ ht => hf _ (mem_sdiff.mp ht).1,U,pre⟩,rfl,rfl⟩

def requests := W.U.filter (fun T => Nonempty (Call X T))

def get (t : W.requests) : Call X t.val := Classical.choice (mem_filter.mp t.property).2

def dest (t : W.requests) := X.entry (W.get t).j

def incoming (S : Edges V) := W.requests.attach.filter (fun t => W.dest t = S)

def active (a : C.scarceSites) (T : Edges V) :=
  W.Y.rate a ≠ .split ∨ C.Dispensable a.val T

def addressed (a : C.scarceSites) := (W.incoming a.val).filter (fun t => W.active a t.val)

def reds (a : C.scarceSites) := (W.addressed a).image (fun t => (W.get t).r)

def fanRequests (S : Edges V) := (W.incoming S).filter (fun t => (W.get t).f = W.long S)

def tests (S : Edges V) := (W.fanRequests S).image (fun t => (W.get t).e)

def KRequests (S : Edges V) := (W.incoming S).filter (fun t => (W.get t).f = W.L.long S)

def prepays := W.pre ∪ X.shortMembers.filter (fun S => (W.KRequests S).Nonempty)

def base : ℝ := ∑ S ∈ X.shortMembers,
    if S ∈ W.pre then (C.priceK S (W.L.long S) (W.L.short S) : ℝ) else 0

theorem in_site (t : W.requests) : t ∈ W.incoming S ↔ W.dest t = S :=
  mem_filter.trans (and_iff_right (mem_attach _ _))

theorem fanJoined (S : Edges V) (_ : S ∈ X.fanMembers) (e : Sym2 V) (he : e ∈ W.tests S) :
    ∃ T r, C.PriorityJoin S T (W.long S) e r := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp he
  obtain ⟨hu,hf⟩ := mem_filter.mp ht
  rw [←hf,← (W.in_site _).mp hu]
  exact ⟨_,_,(W.get t).joined.flip⟩

include h in
theorem valid (a : C.scarceSites) : W.reds a ⊆ C.basicKeys (W.Y.first a) := by
  intro r hr
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hr
  have he : X.entry (W.get t).j = a.val := (W.in_site t).mp (mem_filter.mp ht).1
  have hmem : X.entry (W.get t).j ∈ C.scarceSites := he.symm ▸ a.property
  let q := (W.get t).request hmem
  have hq : q.dest = a := Subtype.ext he
  rw [←hq,←q.edge h.feasible W.Y]
  exact C.mem_basicKeys.mpr (q.basic h.feasible)

def policy (h : IsOptimal (triangles G) F) : Policy X :=
  ⟨W.L,W.M,W.prepays,W.Y,W.normalized,W.reds,W.valid h,W.long,W.tests,W.fan,W.fanJoined⟩

end Wire
end
end Tuza.ColorPlan.RegularIndex.Draft14.Direct20
