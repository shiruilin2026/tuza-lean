import Tuza.StrongLengths
import Tuza.EligiblePairs

/-! # From the numerical selection rule to the local hypotheses of Lemma 5.1

The fan choice is oriented so that ab is the selected short edge, ax
is its mate, and au is the exterior paired edge. We give both the
manuscript rule and the weaker condition of distinct selected paired edges.
-/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {a b x u c d y v : V}
    {E : Finset (Sym2 V)} {e f k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

structure FanLengths (C : ColorPlan G F) (a b x u : V) : Prop where
  first : C.basicTips a b = {u}
  second : C.basicTips a x = {u}
  long : 3 ≤ (C.basicTriangles s(b, x)).card

theorem FanLengths.first_tip (L : C.FanLengths a b x u) : FixedTip (C.HasBasicTip a b) u :=
  fun _ => by rw [← C.mem_basicTips,L.first,mem_singleton]

theorem FanLengths.second_tip (L : C.FanLengths a b x u) : FixedTip (C.HasBasicTip a x) u :=
  fun _ => by rw [← C.mem_basicTips,L.second,mem_singleton]

theorem FanLengths.pair (L : C.FanLengths a b x u) : C.AllPair a b x :=
  .inl (.inl (.inl (.shortFirst ((L.first_tip u).mpr rfl) L.second_tip
    (C.basic_tips_three L.long))))

/-- The short edge eligible for designation, before testing the global
uniqueness of the paired red. -/
structure FanChoice (C : ColorPlan G F) (a b x u : V) : Prop where
  single : {tri a b x} ∈ F
  lengths : C.FanLengths a b x u
  partner : ∃ P : Finset (Sym2 V), {P} ∈ F ∧ s(b, u) ∈ P
  openEdge : ¬ ∃ i ∈ books (F \ C.B), s(a, b) ∈ closings G i

include h in
theorem FanChoice.latent (L : C.FanChoice a b x u) : C.LatentWitness s(a, b) s(a, u) :=
  C.fan_latent_edge h L.single ((L.lengths.first_tip u).mpr rfl)
    ((L.lengths.second_tip u).mpr rfl) (C.basic_tips_three L.lengths.long)
    (fun t => (L.lengths.first_tip t).mp) L.partner

def UnusedChoice (C : ColorPlan G F) (e : Sym2 V) : Prop :=
  ∃ a b x, e = s(a, b) ∧ {tri a b x} ∈ F ∧ C.StrongLengths a b x

def LatentChoice (C : ColorPlan G F) (e k : Sym2 V) : Prop :=
  ∃ a b x u, e = s(a, b) ∧ k = s(a, u) ∧ C.FanChoice a b x u

/-- Distinct paired reds on selected edges suffice. -/
structure LengthSelection (C : ColorPlan G F) (E : Finset (Sym2 V)) : Prop where
  chosen : ∀ e ∈ E, C.UnusedChoice e ∨ ∃ k, C.LatentChoice e k
  distinct : ∀ e ∈ E, ∀ f ∈ E, ∀ k, C.LatentChoice e k → C.LatentChoice f k → e = f

/-- The stronger manuscript rule checks uniqueness against all fans,
even fans in which no short edge has been selected. -/
structure OmissionRule (C : ColorPlan G F) (E : Finset (Sym2 V)) : Prop where
  chosen : ∀ e ∈ E, C.UnusedChoice e ∨ ∃ k, C.LatentChoice e k
  uniqueFan : ∀ ⦃a b x u c d y v⦄, s(a, b) ∈ E → C.FanChoice a b x u →
    {tri c d y} ∈ F → C.FanLengths c d y v → s(a, u) = s(c, v) → tri a b x = tri c d y
  oneFan : ∀ ⦃a b x u⦄, {tri a b x} ∈ F → C.FanLengths a b x u →
    (tri a b x ∩ E).card ≤ 1

theorem OmissionRule.lengths (L : C.OmissionRule E) : C.LengthSelection E := by
  refine ⟨L.chosen,?_⟩
  rintro _ he _ hf _ ⟨a,b,x,u,rfl,rfl,A⟩ ⟨c,d,y,v,rfl,hk,B⟩
  have heq := L.uniqueFan he A B.single B.lengths hk
  have he' : s(a, b) ∈ tri a b x ∩ E := mem_inter.mpr ⟨by simp [tri],he⟩
  have hf' : s(c, d) ∈ tri a b x ∩ E := mem_inter.mpr ⟨by rw [heq]; simp [tri],hf⟩
  exact card_le_one.mp (L.oneFan A.single A.lengths) _ he' _ hf'

include h in
theorem LatentChoice.witness (L : C.LatentChoice e k) : C.LatentWitness e k := by
  obtain ⟨a,b,x,u,rfl,rfl,A⟩ := L
  exact A.latent h

include h hinj in
theorem UnusedChoice.exclusion (L : C.UnusedChoice e) :
    C.Eligible e ∧ ¬ ∃ k, C.AnyKey e k := by
  obtain ⟨a,b,x,rfl,hs,A⟩ := L
  exact A.unused_edge h hinj hs

include h hinj in
theorem UnusedChoice.empty (L : C.UnusedChoice e) : C.basicTriangles e = ∅ := by
  apply eq_empty_of_forall_notMem
  intro T ht
  obtain ⟨ht,g,hg,r,hr,rfl⟩ := C.mem_basicTriangles.mp ht
  exact (L.exclusion h hinj).2 ⟨r,(show C.BasicKey e r from ⟨hr,g,hg,ht⟩).any⟩

namespace LengthSelection
variable (L : C.LengthSelection E)
include L h hinj

theorem latent_of_basic (he : e ∈ E) (hk : C.BasicKey e k) : C.LatentChoice e k := by
  rcases L.chosen e he with A|⟨l,A⟩
  · exact False.elim ((A.exclusion h hinj).2 ⟨k,hk.any⟩)
  exact ((A.witness h).2.1 k hk).symm ▸ A

theorem omitted : C.OmittedSet E := by
  constructor
  · intro e he
    rcases L.chosen e he with A|⟨_,A⟩
    · exact (A.exclusion h hinj).1
    · exact (A.witness h).1
  · intro e he _ hk
    exact ((L.latent_of_basic h hinj he hk).witness h).2.2
  · intro e he f hf k hk hk'
    exact L.distinct e he f hf k (L.latent_of_basic h hinj he hk)
      (L.latent_of_basic h hinj hf hk')

theorem oriented (he : e ∈ E) :
    ∃ a b x, e = s(a, b) ∧ {tri a b x} ∈ F ∧ C.AllPair a b x := by
  rcases L.chosen e he with ⟨a,b,x,rfl,hs,A⟩|⟨_,a,b,x,u,rfl,_,A⟩
  · exact ⟨a,b,x,rfl,hs,A.pair h hinj hs⟩
  · exact ⟨a,b,x,rfl,A.single,A.lengths.pair⟩

theorem lists (hs : {tri a b x} ∈ F) (he : s(a, b) ∈ E) : C.AllPair a b x := by
  obtain ⟨c,d,y,heq,ht,A⟩ := L.oriented h hinj he
  have hs' : tri a b x = tri c d y := singleton_injective (h.feasible.owner hs ht
    (show s(a, b) ∈ _ by simp [tri]) (by rw [heq]; simp [tri]))
  have htri := (h.feasible.valid _ hs).subset (mem_singleton_self _)
  rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain rfl := tri_tip_inj htri hs'
    exact A
  · rw [tri_swap b a] at hs'
    obtain rfl := tri_tip_inj htri hs'
    exact A.flip

theorem selection : C.OmissionSelection E :=
  ⟨L.omitted h hinj,(L.omitted h hinj).one h hinj,fun _ _ _ => L.lists h hinj⟩

end LengthSelection

include h hinj in
theorem OmissionRule.selection (L : C.OmissionRule E) : C.OmissionSelection E :=
  L.lengths.selection h hinj

end Tuza.ColorPlan
