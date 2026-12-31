import Tuza.Direct22Pending

/-! ## §§17, 19, 22. Resolving the omissions left at the two ends of a contact

A paired P row reports a tails omission against an unpaired late row.
Two paired P rows use complementary permissions. In all other cases the
guard at the contact either separates the omissions or supplies the
order addressed to the regular neighbour. -/
namespace Tuza.ColorPlan.RegularIndex.Direct22.Groups.Registry
open Finset Sym2 FullCut Tuza.Requests Tickets
open Draft14 Draft14.Direct20 Direct15
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
universe v
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {T : Edges V} {e k : Sym2 V} {i j : Fin (singleCount F)}
    {L : Groups X} {K : C.BlockKit}
    {N : Edges V → Tuza.Requests.Neighbor}
    {O : L.other → Omission V} {q : L.other → ℝ}
    {M : L.other → X.Orders} {Q : Edges V → X.Orders}
    {v₀ : JointDraw V → Supply F} {long : Fin (singleCount F) → Edges V → Prop}
    {w : JointDraw V} {s : Coin V} {b : Bool}
    {h : IsOptimal (triangles G) F} {P : X.Plans}
    {R : Registry L} {W₀ : Wire X} {μ : L.other → Moves V}

private theorem reported (hw : L.missed19 O N w s b (X.entry i) T) :
    (∃ a, L.siteNo a = i ∧ O a w s b T) ∨
    (X.entry i ∉ L.other ∧ R.pending μ N w s b i T) := by
  rcases who_missed hw with ⟨a,he,ha⟩|⟨m,H,hh⟩
  · exact .inl ⟨a,X.entry.injective ((L.siteEntry a).trans he),ha⟩
  refine .inr ⟨?_,.inr (.inr ⟨m,H,hh⟩)⟩
  intro ho
  rcases H.view with ⟨a,_,he,_⟩|⟨a,he,_⟩
  · exact disjoint_left.mp L.hd a.property (mem_union_left _ (mem_union_left _ (he.symm ▸ ho)))
  exact disjoint_left.mp L.hb (mem_union_left _ (he.symm ▸ ho)) a.property

private theorem active_ends (h : IsOptimal (triangles G) F) {A : Port X i T}
    (ha : A.active) (hp : SinglePartner F (X.entry i) T) : ∃ z : Ends X T, z.i = i := by
  cases A with
  | closed => exact False.elim ha
  | quote o H hd =>
    obtain ⟨e,he,ht,_⟩ := H.duty.basic
    exact joined h ⟨e,he,ht⟩ hp
  | ask A he ht => exact joined h (A.basic_at h (A.ask_local16 ht)) hp
  | intake A he ht => exact joined h (A.basic_at h (A.receive_local16 ht)) hp
  | special f t q A ht =>
    obtain ⟨_,_,_,_,_,_,_,H,U,_,_,_⟩ := A.exists_data
    obtain ⟨W,g,r,D,ho,he⟩ := H.common_long h U (mem_filter.mp ht).1
    obtain ⟨j,rfl⟩ := (X.mem W).mp D.second
    exact ⟨⟨_,_,_,_,_,⟨D.first,D.second,D.left,D.right,ho,D.triad⟩,he⟩,rfl⟩
  | spare hd hb => exact joined h hb hp
  | giant _ _ ht | double _ ht _ =>
    obtain ⟨j,_,g,r,J,he⟩ := ht
    exact ⟨⟨_,_,_,_,_,J,he⟩,rfl⟩

private theorem pending_ends (h : IsOptimal (triangles G) F) (hn : i ∉ R.paired)
    (hp : R.pending μ N w s b i T) (hx : hasLater X i T) :
    ∃ z : Ends X T, z.i = i ∧ z.j ∈ late X := by
  obtain ⟨j,hj,hne,hjT⟩ := hx
  have he : ∃ z : Ends X T, z.i = i := by
    rcases hp with ⟨hh,_⟩|⟨a,rfl,ha,_⟩|⟨m,H,_⟩
    · exact (hn hh).elim
    · exact active_ends h ha ⟨_,X.entry_single j,fun hy => hne (X.entry.injective hy),hjT⟩
    exact H.ends h
  obtain ⟨z,rfl⟩ := he
  exact ⟨z,rfl,((z.owner h hjT).resolve_left hne) ▸ hj⟩

variable (hc : ∀ a, Local (R.row a) h K P W₀ R.paired (μ a) v₀ long (O a) (q a) (M a))

include hc in
private theorem paired_report (hp : i ∈ R.paired) (hw : L.missed19 O N w s b (X.entry i) T) :
    (X.ToRegular i T → ∃ a, X.fulfills i T (M a) b) ∧
    ∃ f g r, ∃ D : Pair.Receipt X P (early X) R.paired i f g r, Pair.omitP D w s b T := by
  rcases reported (R := R) (μ := μ) hw with ⟨a,rfl,ha⟩|⟨hn,_⟩
  · exact ⟨fun hr => ⟨a,(hc a).regular w s b T ha hr⟩,(hc a).paired hp w s b T ha⟩
  obtain ⟨a,_,rfl⟩ := mem_image.mp hp
  exact (hn ((L.siteEntry a).symm ▸ a.property)).elim

include hc in
private theorem unpaired_report (hn : i ∉ R.paired) (hw : L.missed19 O N w s b (X.entry i) T)
    (hd : (W₀.policy h).owed P v₀ long w s i T b ∨ hasLater X i T) :
    (X.ToRegular i T ∧ ∃ a, X.fulfills i T (M a) b) ∨
    (R.pending μ N w s b i T ∧ (X.ToRegular i T → X.entry i ∉ L.other)) := by
  rcases reported (R := R) (μ := μ) hw with ⟨a,rfl,ha⟩|⟨ho,hp⟩
  · by_cases hr : X.ToRegular (L.siteNo a) T
    · exact .inl ⟨hr,a,(hc a).regular w s b T ha hr⟩
    obtain ⟨hu,hg⟩ := (hc a).unpaid hn w s b T ha hr hd
    exact .inr ⟨.inr (.inl ⟨a,rfl,hu,(hc a).heads hn w s b T ha,hg⟩),fun he => (hr he).elim⟩
  exact .inr ⟨hp,fun _ => ho⟩

private theorem at_end (h : IsOptimal (triangles G) F) (z : Ends X T) (hi : z.i ∈ late X)
    (hm : L.remaining N O w s b T) : L.missed19 O N w s b (X.entry z.i) T :=
  hm _ hi z.f z.r (z.left h) (.inr z.join.outer)

include hc in
private theorem visible (z : Ends X T) (hi : z.i ∈ late X) (hj : z.j ∈ late X)
    (hn : z.i ∉ R.paired) (hm : L.remaining N O w s b T) :
    R.pending μ N w s b z.i T := by
  have ht : hasLater X z.i T := ⟨_,hj,(z.ne h).symm,z.flip.meet⟩
  exact ((unpaired_report hc hn (at_end h z hi hm) (.inr ht)).resolve_left
    fun hh => z.noRegular h (Pair.late_index hj) hh.1).1

include hc in
private theorem one_unpaired (hg : R.Guards μ N h P W₀ v₀ long Q T)
    (z : Ends X T) (hi : z.i ∈ late X) (hj : z.j ∈ late X)
    (hn : z.i ∉ R.paired) (hm : L.remaining N O w s b T) : False := by
  refine hg.both z hi hj hn w s b (visible hc z hi hj hn hm) ?_
  by_cases hp : z.j ∈ R.paired
  · obtain ⟨_,f,g,r,D,hd⟩ := paired_report hc hp (at_end h z.flip hj hm)
    exact .inl ⟨hp,Pair.tails h (z.right h) (Pair.late_index hi) (z.ne h) z.meet
      (disjoint_right.mp (Pair.separated (E := late X) (Subset.refl _)) hi) hn hd⟩
  exact visible hc z.flip hj hi hp hm

include hc in
private theorem exclusive (hg : R.Guards μ N h P W₀ v₀ long Q T)
    (z : Ends X T) (hi : z.i ∈ late X) (hj : z.j ∈ late X) (hm : L.remaining N O w s b T) :
    False := by
  by_cases hi' : z.i ∈ R.paired
  case neg => exact one_unpaired hc hg z hi hj hi' hm
  by_cases hj' : z.j ∈ R.paired
  case neg => exact one_unpaired hc hg z.flip hj hi hj' hm
  obtain ⟨_,_,_,_,_,hd⟩ := paired_report hc hi' (at_end h z hi hm)
  obtain ⟨_,_,_,_,_,he⟩ := paired_report hc hj' (at_end h z.flip hj hm)
  exact Pair.mutually_exclusive h (z.left h) (z.right h)
    (fun _ ht => Pair.late_index (R.paired_late ht)) hi' hj' (z.ne h).symm hd he

theorem secure (h : IsOptimal (triangles G) F) (P : X.Plans) (R : Registry L)
    (W₀ : Wire X) (μ : L.other → Moves V) (hl : validLong X long)
    (hc : ∀ a, Local (R.row a) h K P W₀ R.paired (μ a) v₀ long (O a) (q a) (M a))
    (hg : ∀ T, R.Guards μ N h P W₀ v₀ long Q T)
    (w : JointDraw V) (s : Coin V) (b : Bool) (i : Fin (singleCount F)) (hi : i ∈ late X)
    (T : Edges V) (e k : Sym2 V) (I : C.Incidence (X.entry i) T e k)
    (hd : Pair.owed R.paired (W₀.policy h) P v₀ long w s i T b)
    (hm : L.remaining N O w s b T) :
    X.ToRegular i T ∧ X.fulfills i T (combine (L := L) X M Q) b := by
  have hw := hm i hi e k I (Pair.tag _ _ _ _ _ I hd)
  have liftRow (ht : ∃ a, X.fulfills i T (M a) b) :
      X.fulfills i T (combine (L := L) X M Q) b := by
    obtain ⟨a,ha⟩ := ht
    exact X.fulfill_lift (B := fun d : Bool => if d then X.combineOrders M else X.combineOrders Q)
      true (X.fulfill_lift (B := M) a ha)
  by_cases hp : i ∈ R.paired
  · obtain ⟨hq,f,g,r,D,ha⟩ := paired_report hc hp hw
    rcases Pair.resolved h R.paired_late hp hl I hd ha with ⟨hr,_⟩|⟨j,hj,hne,_,⟨p,J⟩,_⟩
    · exact ⟨hr,liftRow (hq hr)⟩
    have ht := X.duo_open_basic h I ha.2.2.1 (ha.1.elim open_basic open_basic)
    obtain ⟨z,rfl⟩ := joined h ⟨_,I.2.2.1,ht⟩ ha.2.2.1
    exact (exclusive hc (hg T) z hi (((z.owner h (X.incident_meets J)).resolve_left hne) ▸ hj)
      hm).elim
  have hd' := (Pair.owed_iff _ _ _ _ _ hp).mp hd
  rcases unpaired_report hc hp hw (.inl hd') with ⟨hr,hq⟩|⟨hu,ho⟩
  · exact ⟨hr,liftRow hq⟩
  by_cases ha : hasLater X i T
  · obtain ⟨z,rfl,hj⟩ := pending_ends h hp hu ha
    exact (exclusive hc (hg T) z hi hj hm).elim
  rcases (hg T).outside i hi hp ha w s b hu hd' with ⟨hr,hq⟩|⟨hr,ha⟩
  · exact ⟨hr,X.fulfill_lift (B := fun d : Bool => if d then X.combineOrders M else X.combineOrders Q)
      false (X.fulfill_lift (B := Q) T hq)⟩
  exact (ho hr ha).elim

end
end Tuza.ColorPlan.RegularIndex.Direct22.Groups.Registry
