import Tuza.Direct15Pay

/-! # Sections 15 and 17. Complementary omissions
Outside the two sets with P designations a late P pair can omit only
on tails. No long omission at U or U₂ can face a class C₄ contact. -/
namespace Tuza.ColorPlan.RegularIndex.Direct15
open Finset Sym2 FullCut Tuza.Requests Draft14 Direct22
open scoped BigOperators Classical
noncomputable section
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {P : X.Plans} {D : Finset (Edges V)} {L : C.KLabels D}
    {M : ShortGrouping D L.red L.spoke} {T : Edges V}
    {o i : Fin (singleCount F)} {inbox : Finset (Edges V)} {allow : Allow V}
    {f g r e k p q a t l m : Sym2 V} {E B : Finset (Fin (singleCount F))}
    {b : Bool} {s : Coin V} {w : JointDraw V} {u x v : V}
    {long : Fin (singleCount F) → Edges V → Prop} {U : Supply F}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    {Y : C.ScarceTable} {z : C.scarceSites}

include h
namespace Pair
variable {R : Receipt X P E B o f g r}

theorem away (I : C.Incidence (X.entry o) T e k)
    (ho : i ∈ X.outsideSites) (hn : i ≠ o) (hm : ¬ Disjoint T (X.entry i))
    (ha : omitP R w s b T) : ¬ X.ToRegular o T ∧ gate X E B o T b s :=
  ha.2.2.2.resolve_left (fun hh => X.no_partner_regular h I ho hn hm hh.1)

theorem tails (I : C.Incidence (X.entry o) T e k)
    (ho : i ∈ X.outsideSites) (hn : i ≠ o) (hm : ¬ Disjoint T (X.entry i))
    (he : i ∉ E) (hb : i ∉ B) (ha : omitP R w s b T) : b = false := by
  obtain ⟨nr,hg⟩ := away h I ho hn hm ha
  have h₁ := mt (near_iff X h B I hn hm).mp hb
  have h₂ : ¬beside X E o T True := by
    rintro ⟨j,hj,hjo,ht,_⟩
    exact he ((X.other_unique h I ht hjo hm hn) ▸ hj)
  simpa only [gate,kind,nr,h₁,h₂,false_or,↓reduceIte,issued,Tuza.Requests.allow] using hg

theorem mutually_exclusive {R' : Receipt X P E B i p q t}
    (I : C.Incidence (X.entry o) T e k) (J : C.Incidence (X.entry i) T a l)
    (hb : B ⊆ X.outsideSites) (ho : o ∈ B) (hi : i ∈ B) (hn : i ≠ o)
    (h₁ : omitP R w s b T) (h₂ : omitP R' w s b T) : False := by
  obtain ⟨nr,hg⟩ := away h I (hb hi) hn (X.incident_meets J) h₁
  obtain ⟨nr',hg'⟩ := away h J (hb ho) hn.symm (X.incident_meets I) h₂
  exact pair_pair X h E B ho hi hn I (X.incident_meets J) nr nr' hg hg'

theorem ordinary_exclusive
    (I : C.Incidence (X.entry o) T e k) (J : C.Incidence (X.entry i) T a l)
    (hd : Disjoint E B) (he : E ⊆ X.outsideSites) (ho : o ∈ B) (hi : i ∈ E)
    (hl : validLong X long)
    (h₁ : omitP R w s b T) (h₂ : release X B long U i o T b s) : False := by
  have hn : o ≠ i := ne_of_mem_of_not_mem ho (disjoint_left.mp hd hi)
  obtain ⟨nr,hg⟩ := away h I (he hi) hn.symm (X.incident_meets J) h₁
  exact ordinary_pair X h E B hd hi ho hl hn J I nr h₂ hg

theorem team_tails {R : Receipt X P (early X) B o f g r}
    (hb : B ⊆ late X) (ho : o ∈ late X) (I : C.Incidence (X.entry o) T e k)
    (ht : i ∈ team X) (hm : ¬Disjoint T (X.entry i))
    (ha : omitP R w s b T) : b = false :=
  tails h I (X.further_outside (mem_filter.mp ht).1) (ne_of_mem_of_not_mem ht (mem_sdiff.mp ho).2)
    hm (fun he => (mem_sdiff.mp he).2 ht) (fun hB => (mem_sdiff.mp (hb hB)).2 ht) ha

theorem no_scarce {R : Receipt X P (early X) B o f g r}
    (hb : B ⊆ late X) (ho : o ∈ late X)
    (J : C.PriorityJoin z.val (X.entry o) p e t)
    (ha : omitP R w s true {p,e,t}) : False := by
  obtain ⟨i,_,he⟩ := mem_image.mp (X.scarce_sub z.property)
  have ht : i ∈ team X := by rw [in_team,he,X.main_eq]; exact mem_union_right _ z.property
  have hm : ¬Disjoint {p,e,t} (X.entry i) := not_disjoint_iff.mpr ⟨_,by simp,he.symm ▸ J.first⟩
  exact (by decide : true ≠ false) (team_tails h hb ho (partner J h.feasible) ht hm ha)
end Pair

include hi
theorem no_c4 {d : PageGroup (Sym2 V)}
    (A : C.Giant (X.entry o) f g m a r d) (hC : Y.rate z = .C4)
    (J : C.PriorityJoin z.val (X.entry o) p f t)
    (hb : r = t → ¬ C.MarkedAdditions (X.entry o) f) : False := by
  have he : p = Y.first z := by_contra fun hp =>
    (Y.face z).blank _ J.first hp _ (J.basic h.feasible)
  subst p
  have hh := scarce_case h hi A J.flip hb (Y.face z) (Y.row z) (by rw [hC];decide)
    (by rw [hC];decide)
  rw [hC] at hh
  exact (by cases hh.1 : False)

theorem ReceiptU.no_c4 {R : ReceiptU.{v,j} L M X P o f inbox}
    (H : X.GiantLong o f) (hC : Y.rate z = .C4)
    (J : C.PriorityJoin z.val (X.entry o) p e t)
    (ha : omitU R w s true {p,e,t}) : False := by
  obtain ⟨_,_,⟨_,I⟩,_⟩ := ha
  obtain rfl := X.join_right h J I.2.2.1 I.demand_mem
  obtain ⟨g,m,r,a,d,p',q,l,k,A,F,hk,_⟩ := H
  refine Direct15.no_c4 h hi A hC J ?_
  intro _ hmark
  obtain ⟨i,hi,hm⟩ := C.inBlock k (hmark F)
  exact hk (zone_sub_extended (mem_filter.mp (C.sub hi)).1
    (show k ∈ C.zone i from by rw [zone,ite_eq_left hi];exact hm))

theorem Receipt2.no_c4 {R : Receipt2 L M X P o s(v,x) r inbox allow}
    (he : X.entry o = tri u v x) (A : C.MultipleLengths u v x)
    (B : C.Primary s(u,x) a r) (ha : C.OrdinarySpoke a)
    (hC : Y.rate z = .C4) (J : C.PriorityJoin z.val (X.entry o) p e t)
    (hh : omit2 R w s true {p,e,t}) : False := by
  obtain ⟨_,⟨_,I⟩,_,hc,_⟩ := hh
  obtain rfl := X.join_right h J I.2.2.1 I.demand_mem
  obtain ⟨_,_,A'⟩ := double_spoke h A B ha
  rw [←he] at A'
  exact Direct15.no_c4 h hi A' hC J (fun hr => hc (by simp [hr]))

end
end Tuza.ColorPlan.RegularIndex.Direct15

