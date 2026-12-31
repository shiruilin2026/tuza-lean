import Tuza.Direct22At

/-! ## §22. The two late endpoints at a fixed contact

Only paired different-tip members can both have a pending obligation,
and that obligation is on tails. The transfer, order, and permission
data are all chosen before the wire is supplied. -/
namespace Tuza.ColorPlan.RegularIndex.Direct22
open Finset Sym2 FullCut Tuza.Requests Tickets
open Draft14 (Coin)
open MultipleRow (Head16 chance16 trigger16 billed16 heads16 total16 price16 triggered16)
open Credits (bit)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T R W : Edges V}
    {f g m a p e l r : Sym2 V} {X : C.RegularIndex}
    {i : Fin (singleCount F)} {K : C.BlockKit}
    {σ : C.B → Fin 3} {c : V → Bool} {b : Bool} {U : C.MarkBuy}


open Draft14 Draft14.Direct20 Draft19
namespace Groups
variable {L : Groups X}

open Credits.Priority (key)
open Tuza.Requests (Offer)
variable {o o' : Offer} {t d k u l' n : Sym2 V}
    {i' : Fin (singleCount F)} {w : JointDraw V} {s : Coin V}

namespace Registry

namespace Both16
variable (R : Registry L) (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (P : X.Plans) (v₀ : JointDraw V → Supply F)
    (long : Fin (singleCount F) → Edges V → Prop)
    (z : Ends X T) {x : L.other → Move V} {N : Tuza.Requests.Neighbor} {m : Mode}

abbrev openAt (T : Edges V) (x : L.other → Move V) (N : Tuza.Requests.Neighbor)
    (w : JointDraw V) (s : Coin V) (b : Bool) (i : Fin (singleCount F)) :=
  R.pending (fun a _ => x a) (fun _ => N) w s b i T

def uses (i : Fin (singleCount F)) (T : Edges V) :=
  ∃ a, L.siteNo a = i ∧ ((R.row a).port T).active

structure Match (x : L.other → Move V) (N : Tuza.Requests.Neighbor) : Prop where
  legal : ∀ a, ((R.row a).port T).legal (x a)
  cost : 0 ≤ (∑ a, (x a).fee : ℚ) + L.grant (fun _ => N) T
  split : ∀ w s b, openAt R T x N w s b z.i → openAt R T x N w s b z.j →
    z.i ∈ R.paired ∧ z.j ∈ R.paired
  valid : ∀ i, L.Sends (X.entry i) T .prime →
    N ≠ .priorityC false ∧
    ∀ Z : Batch.Link C, Z.source = X.entry i → Z.contact = T →
      needsE N → ∀ k, C.BasicKey Z.other k → k = Z.red

theorem Match.reverse (M : Match R z x N) : Match R z.flip x N :=
  ⟨M.legal,M.cost,fun w s b h₁ h₂ => (M.split w s b h₂ h₁).symm,M.valid⟩

include h z

theorem no_call (hl : z.i ∈ late X) (hl' : z.j ∈ late X) : ¬ Nonempty (Call X T) := by
  rintro ⟨U⟩
  have h₀ := U.target
  rcases z.owner h U.target_meets with hi|hj
  · exact (mem_sdiff.mp hl).2 (hi ▸ h₀)
  exact (mem_sdiff.mp hl').2 (hj ▸ h₀)

theorem second (hl : z.i ∈ late X) (hl' : z.j ∈ late X) (y : Ends X T) (he : y.i = i) :
    hasLater X i T := by
  subst i
  rcases z.owner h y.meet with hu|hu
  · obtain rfl := y.unique z h hu
    exact ⟨_,hl',(y.ne h).symm,y.flip.meet⟩
  rw [hu]
  exact ⟨_,hl,z.ne h,z.meet⟩

include hi

theorem open_late (hl : z.i ∈ late X) (hl' : z.j ∈ late X) (hn : i ∉ R.paired)
    (hu : openAt R T x N w s b i) : hasLater X i T := by
  rcases hu with ⟨hp,_⟩|⟨a,he,ha,_⟩|⟨m,H,_⟩
  · exact (hn hp).elim
  · obtain ⟨y,hy⟩ := Port.ends h hi ha
    exact second h z hl hl' y (hy.trans he)
  obtain ⟨y,hy⟩ := H.ends h
  exact second h z hl hl' y hy

theorem produce (hl : z.i ∈ late X) (hl' : z.j ∈ late X)
    (M : Match R z x N) (W₀ : Wire X) : R.AtContact h P W₀ v₀ long T x N X.noRequests := by
  have hn := no_call h z hl hl'
  have hc : T ∉ R.calls := fun ht => hn (mem_filter.mp ht).2.2
  refine ⟨M.legal,?_,⟨?_,?_⟩,?_,fun hw => (hn hw).elim,fun _ => M.valid⟩
  · unfold massBound volume
    rw [X.no_orders,ite_eq_right hc,zero_add]
    exact_mod_cast M.cost
  · intro y _ _ hP w s b hy hy'
    rcases z.owner h y.meet with he|he
    · have hyz := y.unique z h he
      subst y
      exact hP (M.split w s b hy hy').1
    have hyz := y.unique z.flip h he
    subst y
    exact hP (M.split w s b hy' hy).2
  · intro i _ hP hL w s b hu _
    exact (hL (open_late R h hi z hl hl' hP hu)).elim
  intro a _ d p r e _ J he _
  obtain ⟨j,hj⟩ := (X.mem _).mp J.left
  have hm : X.entry j ∈ X.mainGroup :=
    mem_union_right _ (mem_union_left _ (hj.symm ▸ d.property))
  exact (hn ⟨⟨L.siteNo a,j,e,p,r,L.siteLate a,(in_team X).mpr hm,
    by rw [hj]; exact J.flip,he.trans (insert_comm ..)⟩⟩).elim

omit hi in
theorem sender (hs : L.sent T) :
    ∃ m, L.Sends (X.entry z.i) T m ∨ L.Sends (X.entry z.j) T m := by
  obtain ⟨S,m,H⟩ := hs
  obtain ⟨Z,he,hT⟩ := H.link h
  obtain ⟨i,hj⟩ := (X.mem _).mp Z.joined.left
  have hu : X.entry i = S := hj.trans he
  rw [← hu] at H
  obtain ⟨y,hy⟩ := H.ends h
  refine ⟨m,?_⟩
  rcases z.owner h y.meet with hx|hx
  · rw [hy] at hx
    exact .inl (hx ▸ H)
  rw [hy] at hx
  exact .inr (hx ▸ H)

omit h hi z in
theorem not_other (H : L.Sends S T m) : S ∉ L.other := by
  rcases H.view with ⟨a,_,rfl,_⟩|⟨a,rfl,_⟩
  · exact fun ho => disjoint_left.mp L.hd a.property
      (mem_union_left _ (mem_union_left _ ho))
  exact fun ho => disjoint_left.mp L.hb (mem_union_left _ ho) a.property

omit h hi z in
theorem active_head (a : L.other) (ha : ((R.row a).port T).active)
    (he : L.siteNo a = i) : i ∉ R.paired := by
  subst i
  exact fun hp => (R.row a).off ((R.sitePaired a).mp hp) _ ha

omit h hi z in
theorem other {a : L.other} (he : L.siteNo a = i) : X.entry i ∈ L.other := by
  rw [←he,L.siteEntry]
  exact a.property

omit hi z in
theorem sender_test (H : L.Sends (X.entry i) T m)
    (hu : openAt R T x N w s b i) :
    ¬ (m.rule N).policy.granted b (s T) := by
  rcases hu with ⟨hp,_⟩|⟨a,he,_⟩|⟨m',H',hn⟩
  · obtain ⟨a,_,he⟩ := mem_image.mp hp
    exact (not_other H (other he)).elim
  · exact (not_other H (other he)).elim
  exact (H'.unique h H).2 ▸ hn

omit hi z in
theorem receiver_test (H : L.Sends (X.entry i) T m) (hne : i ≠ i')
    (hu : openAt R T x N w s b i') : (i' ∈ R.paired ∧ b = false) ∨
      ∃ a, L.siteNo a = i' ∧ ((R.row a).port T).active ∧ b = true ∧ ¬(x a).gate w s := by
  rcases hu with hP|hA|⟨_,H',_⟩
  · exact .inl hP
  · exact .inr hA
  exact (hne (X.entry.injective (H.unique h H').1)).elim

omit hi z in
theorem guard_source (H : L.Sends (X.entry i) T m)
    (hc : N ≠ .priorityC false)
    (he : ∀ Z : Batch.Link C, Z.source = X.entry i → Z.contact = T →
      needsE N → ∀ k, C.BasicKey Z.other k → k = Z.red) :
    ∀ j, L.Sends (X.entry j) T .prime →
    N ≠ .priorityC false ∧
    ∀ Z : Batch.Link C, Z.source = X.entry j → Z.contact = T →
      needsE N → ∀ k, C.BasicKey Z.other k → k = Z.red := by
  intro j H'
  rw [←(H.unique h H').1]
  exact ⟨hc,he⟩

end Both16
end Registry
end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22

