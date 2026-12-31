import Tuza.ExposedCases
import Tuza.Latent
import Tuza.FairOmissions

/-! # From the geometric exclusions to a repaired cover

The repair set need only handle the ordinary choices and the closed
singles. For a set of edges that meets each triangle at most once this
conclusion has no simultaneous-exchange hypothesis.
-/
namespace Tuza
open Finset Sym2 Components
namespace ColorPlan
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {E T : Finset (Sym2 V)} {e f g : Sym2 V}
  (L : C.OmittedSet E) (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

theorem omitted_of_kinds (C : ColorPlan G F)
    (hk : ∀ g ∈ E, (C.Eligible g ∧ ¬∃ c, C.AnyKey g c) ∨ ∃ k, C.LatentWitness g k)
    (hu : ∀ e ∈ E, ∀ f ∈ E, ∀ k, C.LatentWitness e k → C.LatentWitness f k → e = f) :
    C.OmittedSet E := by
  have hl {g} (hg : g ∈ E) {k} (hb : C.BasicKey g k) : C.LatentWitness g k := by
    rcases hk _ hg with ⟨_,hn⟩|⟨l,hh⟩
    · exact False.elim (hn ⟨k,hb.any⟩)
    · rw [hh.2.1 _ hb]
      exact hh
  refine ⟨?_,fun _ hg _ hb => (hl hg hb).2.2,
    fun e he f hf k ha hb => hu e he f hf k (hl he ha) (hl hf hb)⟩
  intro g hg
  rcases hk _ hg with hh|⟨_,hh⟩ <;> exact hh.1

/-- Condition on the actual edge purchases. A closing requires a hit
on its triangle, while a choice can be repaired on either spoke. -/
structure PaysChoices (C : ColorPlan G F) (E Q : Finset (Sym2 V)) : Prop where
  closing : ∀ e ∈ E, ∀ b ∈ books (F \ C.B), e ∈ closings G b →
    ∀ T ∈ triangles G, e ∈ T → ¬Disjoint T Q
  choice : ∀ x y d, s(x,y) ∈ E → ∀ i j, C.OrdinaryChoice x y d i j →
    s(x,d) ∈ Q ∨ s(y,d) ∈ Q

include L h hinj in
def OmittedSet.repair {Q : Finset (Sym2 V)} (hm : C.MultipleExclusions E)
    (hp : C.PaysChoices E Q) : Repairs G F where
  omitEdges := E
  buy := Q
  sub := L.sub
  exposed := by
    intro T ht hhit hd _
    obtain ⟨x,y,d,rfl,he,hcase⟩ := L.exposed h hinj hm ht hhit hd
    rcases hcase with ⟨b,hb,hc⟩|⟨i,j,hr⟩
    · exact hp.closing _ he b hb hc _ ht (by simp [tri])
    · rcases hp.choice x y d he i j hr with hz|hz
      · exact not_disjoint_iff.mpr ⟨_,tip_edge _ _ _,hz⟩
      · exact not_disjoint_iff.mpr ⟨_,by simp [tri],hz⟩

end ColorPlan

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {B O : GroupFamily (Sym2 V)} {C : ColorPlan G (B ∪ O)}
  {E Q : Finset (Sym2 V)}

/-- A concrete saving when omitted edges meet each triangle at most once.
No restriction is imposed on the number of simultaneous omissions. -/
theorem NormalBlocks.sparse_saving (N : NormalBlocks G O B) (h : C.DistinctInputs)
    (L : C.OmittedSet E) (hs : ∀ T ∈ triangles G, (T ∩ E).card ≤ 1)
    (hp : C.PaysChoices E Q) :
    5 * coveringNumber G + 7 * deficit (triangles G) + (supplement G (B ∪ O)).card +
      E.card ≤ 13 * packingNumber G + Q.card :=
  N.repairs_thirteen (L.repair N.optimal h (C.multiple_of_sparse hs) hp)

end Tuza
