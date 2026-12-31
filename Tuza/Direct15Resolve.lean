import Tuza.Direct15Secure

/-! # §15. Long omissions which reach another late buyer
A comparison against an M long designation uses the common priority
order. A named U₂ request originates in the actual late list. -/
namespace Tuza.ColorPlan.RegularIndex.Direct15
open Finset Sym2 FullCut Tuza.Requests Draft14 Direct22 Draft19
open scoped BigOperators Classical
noncomputable section
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {P : X.Plans} {D : Direct20.Policy X} {T : Edges V}
    {o i : Fin (singleCount F)} {inbox : Finset (Edges V)} {allow : Allow V}
    {f g r e k p q a t l m : Sym2 V} {E : Finset (Fin (singleCount F))}
    {b : Bool} {s : Coin V} {w : JointDraw V} {u x v : V}
    {long : Fin (singleCount F) → Edges V → Prop} {U : JointDraw V → Supply F}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    {L : Groups X} {O : L.other → Omission V} {N : Edges V → Tuza.Requests.Neighbor}

open Tuza.Credits.Priority (key)

def AgainstM (X : C.RegularIndex) (U : JointDraw V → Supply F)
    (o : Fin (singleCount F)) (f : Sym2 V) :=
  ∀ i ∈ early X, ∀ g t, C.PriorityJoin (X.entry o) (X.entry i) f g t →
    C.AtM (X.entry i) g → ∀ w s, U w i {f,g,t} true s → key w.1 g < key w.1 f

def LateInbox (X : C.RegularIndex) (inbox : Finset (Edges V)) (o : Fin (singleCount F)) :=
  ∀ T ∈ inbox, ∃ i ∈ late X, i ≠ o ∧ ¬Disjoint T (X.entry i)

def otherLate (X : C.RegularIndex) (o : Fin (singleCount F)) (f : Sym2 V)
    (T : Edges V) (π : Order V) (permit : Prop) :=
  ∃ i ∈ late X, i ≠ o ∧ ∃ g t,
    T = {f,g,t} ∧ C.PriorityJoin (X.entry o) (X.entry i) f g t ∧
    X.AddedReceiver o f t ∧ ¬ C.Dispensable (X.entry i) T ∧
    (permit ∨ (X.AddedReceiver i g t ∨ SharedArm X o f t → key π f < key π g))

theorem not_short (ho : o ∈ late X ∨ o ∈ early X) : X.entry o ∉ X.shortMembers := by
  intro hh
  have hm : o ∈ team X := (in_team X).mpr (mem_union_right _ (mem_union_right _ hh))
  exact ho.elim (fun h => (mem_sdiff.mp h).2 hm) (fun h => (mem_sdiff.mp h).2 hm)

include h

theorem inbox_owner (J : C.PriorityJoin (X.entry o) (X.entry i) f g t)
    (ho : i ≠ o) (hin : LateInbox X inbox o) (ht : ({f,g,t} : Edges V) ∈ inbox) :
    i ∈ late X := by
  obtain ⟨j,hj,hn,hm⟩ := hin _ ht
  have he := X.other_unique h (J.incidence h.feasible) hm hn
    (X.incident_meets (partner J h.feasible)) ho
  exact he ▸ hj

theorem later (J : C.PriorityJoin (X.entry o) (X.entry i) f g t)
    (ho : o ∈ late X) (hi : i ∈ X.outsideSites) (hn : i ≠ o)
    (hd : D.owed P U long w s o {f,g,t} true) (hl : validLong X long)
    (hs : AgainstM X U o f) (hm : ¬D.refers P w o {f,g,t})
    (hwin : i ∈ early X → C.AtM (X.entry i) g → key w.1 f < key w.1 g) :
    i ∈ late X := by
  rcases hd with ⟨_,hm',_⟩|⟨_,l,hl',hn',hh,ha⟩|⟨_,hx⟩
  · exact (hm hm').elim
  · have A := partner J h.feasible
    obtain rfl := X.other_unique h (J.incidence h.feasible) (X.incident_meets A) hn hh hn'
    have hnear : ¬X.Near X.mainGroup i {f,g,t} := by
      rintro ⟨j,hne,hj,hT⟩
      have he := X.other_unique h A hT hne (X.incident_meets (J.incidence h.feasible)) hn.symm
      exact (mem_sdiff.mp ho).2 ((in_team X).mpr (he ▸ hj))
    simp only [assigned,Direct20.Policy.give,hnear,↓reduceIte] at ha
    split at ha
    case isFalse => contradiction
    rename_i hlong
    obtain ⟨_,e,he,hT⟩ := hl _ _ hlong
    have he' : e ∈ X.entry i := by obtain ⟨_,_,_,_,B⟩ := he; exact B.lists.long
    obtain ⟨_,_,_,_,_,ht⟩ := C.mem_basicTriangles.mp hT
    obtain rfl := X.join_right h J he' (by rw [ht];simp)
    exact (lt_asymm (hwin hl' he) (hs i hl' _ _ J he w s ha.2)).elim
  exact by_contra fun hnot => hx ⟨_,hi,hnot,hn,g,t,partner J h.feasible,fun _ => .inr J.outer⟩

theorem double_receiver (he : X.entry o = tri u v x) (A : C.MultipleLengths u v x)
    (B : C.Primary s(u,x) a r) (ha : C.OrdinarySpoke a)
    (hu : r = t → ¬ C.MarkedAdditions (X.entry o) s(v,x)) :
    X.AddedReceiver o s(v,x) t := by
  obtain ⟨_,hs,hg⟩ := double_spoke h A B ha
  rw [←he] at hs hg
  refine ⟨_,_,_,_,hs,ShortSpoke.of_giant_endpoint hg hu,?_⟩
  intro H
  rw [he] at H
  have hh := A.bases
  rw [H.2 _ (A.arms h).2.1 (A.arms h).2.2,card_empty] at hh
  omega

include hi
theorem ReceiptU.resolved {R : ReceiptU.{v,j} D.L D.M X P o f inbox}
    (H : X.GiantLong o f) (ho : o ∈ late X)
    (hp : preK D.L D.M X o f inbox ⊆ D.pre)
    (hd : D.owed P U long w s o T b) (hl : validLong X long)
    (hs : AgainstM X U o f) (ha : omitU R w s b T) :
    (X.ToRegular o T ∧ X.fulfills o T R.orders b) ∨
      b = true ∧ inbox = ∅ ∧ otherLate X o f T w.1 False := by
  obtain ⟨rfl,rfl,_,_,hq⟩ := ha
  rcases hq with hq|⟨_,i,g,t,rfl,B⟩
  · exact .inl hq
  have hp' : D.L.ask D.M ∅ (X.entry o) f ⊆ D.pre := by simpa [preK] using hp
  have hm := opposeU h hi X P D H (Pair.late_index ho) (not_short (.inl ho)) hp' (w' := w) B
  have hh := later h B.join ho B.outside B.other.symm hd hl hs hm
    (fun he hh => B.prior (fun hh => not_short (.inr he) (D.L.ask_sub D.M ∅ hh)) (.inl hh))
  refine .inr ⟨rfl,rfl,i,hh,B.other.symm,g,t,rfl,B.join,X.giant_receiver h H t,?_,?_⟩
  · obtain ⟨g',m,r,a,d,p',q,l,k,A,F,hk,_⟩ := H
    rw [insert_comm]
    apply indispensable h hi A B.join
    intro _ hmark
    obtain ⟨i,hi,hm⟩ := C.inBlock k (hmark F)
    exact hk (zone_sub_extended (mem_filter.mp (C.sub hi)).1
      (show k ∈ C.zone i from by rw [zone,ite_eq_left hi];exact hm))
  have hk : X.entry i ∉ D.L.ask D.M ∅ (X.entry o) f :=
    fun he => not_short (.inl hh) (D.L.ask_sub D.M ∅ he)
  exact .inr fun ht => ht.elim (fun h => B.prior hk (.inr (.inr h))) (B.shared hk)

theorem Receipt2.resolved {R : Receipt2 D.L D.M X P o s(v,x) r inbox allow}
    (he : X.entry o = tri u v x) (A : C.MultipleLengths u v x)
    (B : C.Primary s(u,x) a r) (ha : C.OrdinarySpoke a)
    (ho : o ∈ late X) (hin : LateInbox X inbox o)
    (hp : D.L.ask D.M ∅ (X.entry o) s(v,x) ⊆ D.pre)
    (hd : D.owed P U long w s o T b) (hl : validLong X long)
    (hs : AgainstM X U o s(v,x)) (hh : omit2 R w s b T) :
    (X.ToRegular o T ∧ X.fulfills o T R.orders b) ∨
      b = true ∧ otherLate X o s(v,x) T w.1 (T ∈ inbox ∧ allow T (s T)) := by
  obtain ⟨rfl,_,hout⟩ := hh
  have ht := hout.2.2
  rcases ht with hq|⟨nr,i,hi',hne,g,t,J,rfl,hw⟩
  · exact .inl hq
  have hm : ¬D.refers P w o {s(v,x),g,t} := by
    intro hm
    have hu := oppose2 h hi X P inbox allow D he A B ha (Pair.late_index ho)
      (not_short (.inl ho)) hp hout nr hm
    have hj := inbox_owner h J hne hin hu.1
    rw [insert_comm] at hm
    exact (mem_filter.mp (late_out X hj)).2 (D.same h J.flip hm).1
  have step := later h J ho hi' hne hd hl hs hm
  have hj := step fun he' _ => by
    rcases hw with hk|⟨hq,_⟩|⟨_,hw⟩
    · exact (not_short (.inr he') (D.L.ask_sub D.M ∅ hk)).elim
    · exact (disjoint_left.mp (Pair.separated (E := late X) (Subset.refl _)) he'
        (inbox_owner h J hne hin hq)).elim
    exact hw
  have hu : r = t → ¬ C.MarkedAdditions (X.entry o) s(v,x) :=
    fun he => hout.2.1 (by simp [he])
  refine .inr ⟨rfl,i,hj,hne,g,t,rfl,J,double_receiver h he A B ha hu,?_,?_⟩
  · obtain ⟨_,_,A'⟩ := double_spoke h A B ha
    rw [←he] at A'
    rw [insert_comm]
    exact indispensable h hi A' J hu
  rcases hw with hk|hq|⟨_,hw⟩
  · exact (not_short (.inl hj) (D.L.ask_sub D.M ∅ hk)).elim
  · exact .inl hq
  exact .inr fun _ => hw

end
end Tuza.ColorPlan.RegularIndex.Direct15

