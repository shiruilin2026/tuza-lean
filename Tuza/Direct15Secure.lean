import Tuza.Direct15Assemble

/-! # §17. Resolving a P omission against the late contacts
The other incidence is present even when dispensable because the
contact is basic. When it belongs to D′, G or Z the ordinary request
rule itself excludes an omission on tails. -/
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

namespace Pair
variable {R : Receipt X P (early X) E o f g r}

theorem ordinary_gz (j : L.gz) (hn : N T = .ordinary)
    (hm : open19 L.front L.batch.requests (L.N₁ N) (L.N₂ N) j false s T) : False := by
  rcases hm with ⟨rfl,ha⟩|⟨rfl,ha⟩
  · apply ha
    unfold Front.L Groups.N₁ firstRule
    rw [hn]
    split_ifs <;> simp [own,Tuza.Requests.remaining,routine,Policy.granted,Policy.tails]
  apply ha
  unfold Front.R Groups.N₂ secondRule
  rw [hn]
  split_ifs <;> simp [own,Tuza.Requests.remaining,routine,Policy.granted,Policy.tails]

def requested (L : Groups X) (T : Edges V) :=
  (∃ j : L.primes, j ∈ L.batch.unmatched L.front ∧ T = L.batch.request j) ∨
  ∃ j : L.gz, (L.front j).requested T

theorem ordinary_recipient (hn : requested L T → N T = .ordinary)
    (hm : L.missed19 O N w s false (X.entry i) T) :
    ∃ j : L.other, j.val = X.entry i ∧ O j w s false T := by
  rcases hm with ht|⟨j,_,hj,he,ha⟩|⟨j,_,ha⟩
  · exact ht
  · exact (ha (by rw [hn (.inl ⟨j,hj,he⟩)]; rfl)).elim
  have ht : (L.front j).requested T := ha.imp And.left And.left
  exact (ordinary_gz j (hn (.inr ⟨j,ht⟩)) ha).elim

theorem late_index (hi : i ∈ late X) : i ∈ X.outsideSites :=
  X.further_outside (mem_filter.mp (late_out X hi)).1

theorem separated (hE : E ⊆ late X) : Disjoint (early X) E :=
  disjoint_left.mpr fun _ h₁ h₂ =>
    (mem_sdiff.mp (mem_sdiff.mp (hE h₂)).1).2 (mem_sdiff.mp h₁).1

include h
theorem resolved (hE : E ⊆ late X) (ho : o ∈ E)
    (hl : validLong X long)
    (I : C.Incidence (X.entry o) T e k)
    (hd : owed E D P U long w s o T b)
    (ha : omitP R w s b T) :
    (X.ToRegular o T ∧ X.fulfills o T R.orders b) ∨
      ∃ i ∈ late X, i ≠ o ∧ k ∉ extended G F ∧ (∃ p, C.Incidence (X.entry i) T p k) ∧
        (i ∉ E → b = false) := by
  by_cases hr : X.ToRegular o T
  · exact .inl (ha.2.2.2.resolve_right fun he => he.1 hr)
  obtain ⟨i,hi,hne,p,_,_,_,J⟩ := X.opposite_outside h I ha.2.2.1 hr
  rcases hd with ⟨rfl,⟨S,hs,p,q,t,H,rfl,_⟩,_⟩|⟨_,j,hj,hj',hm,hg⟩|⟨_,hx⟩
  · obtain ⟨l,rfl⟩ := (X.mem _).mp H.left
    have hm : ¬Disjoint {p,q,t} (X.entry l) := not_disjoint_iff.mpr ⟨_,by simp,H.first⟩
    have hb := team_tails h hE (hE ho) I ((in_team X).mpr hs) hm ha
    contradiction
  · obtain rfl := X.other_unique h I (X.incident_meets J) hne hm hj'
    exact (ordinary_exclusive h I J (separated hE) (fun _ ht => early_sub X ht)
      ho hj hl ha hg).elim
  have hk := DraftFamily.outer_key I (ha.1.elim open_basic open_basic)
  have hl : i ∈ late X := by_contra fun hn =>
    hx ⟨_,hi,hn,hne,p,k,J,fun _ => .inr hk⟩
  exact .inr ⟨_,hl,hne,hk,⟨p,J⟩,fun hb => tails h I hi hne (X.incident_meets J)
    (disjoint_right.mp (separated (E := late X) (Subset.refl _)) hl) hb ha⟩

/-- Only the actual omitted pair at the opposite site and the ordinary
label of a D′, G or Z request are needed. Other buyers have heads-only
omissions. -/
theorem secure (hE : E ⊆ late X) (ho : o ∈ E)
    (hl : validLong X long)
    (I : C.Incidence (X.entry o) T e k)
    (hd : owed E D P U long w s o T b)
    (ha : omitP R w s b T) (hm : L.remaining N O w s b T)
    (hp : ∀ i ∈ E, i ≠ o → L.missed19 O N w s b (X.entry i) T →
      ∃ f g r, ∃ R' : Receipt X P (early X) E i f g r, omitP R' w s b T)
    (hn : ∀ i ∈ late X, i ∉ E → i ≠ o → ¬Disjoint T (X.entry i) →
      b = false → requested L T → N T = .ordinary)
    (hh : ∀ i ∈ late X, i ∉ E → i ≠ o → ∀ j : L.other, j.val = X.entry i →
      ¬O j w s false T) :
    X.ToRegular o T ∧ X.fulfills o T R.orders b := by
  rcases resolved h hE ho hl I hd ha with ht|⟨i,hi,hne,hk,⟨p,J⟩,hb⟩
  · exact ht
  have hw := hm i hi p k J (.inr hk)
  by_cases he : i ∈ E
  · obtain ⟨f',g',r',R',ht⟩ := hp i he hne hw
    exact (mutually_exclusive h I J (fun _ ht => late_index (hE ht)) ho he hne ha ht).elim
  obtain rfl := hb he
  obtain ⟨j,hj,ht⟩ := ordinary_recipient (hn i hi he hne (X.incident_meets J) rfl) hw
  exact (hh i hi he hne j hj ht).elim

end Pair
end
end Tuza.ColorPlan.RegularIndex.Direct15
