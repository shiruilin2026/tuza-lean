import Tuza.Direct16Buy
import Tuza.Draft22Rows
import Tuza.Draft18Geometry

/-! ## §17. Specified incoming contacts at the long demand

Use the partner edges of the actual requests. Only a crossing is tested
once there are three partners, as in the bounded count of §23. -/
namespace Tuza.ColorPlan.RegularIndex.Direct17
open Finset Sym2 FullCut Tuza.Requests Tickets
open Draft14 (Coin)
open MultipleRow (Head16 chance16 trigger16 billed16 heads16 total16 price16 triggered16)
open Credits (bit)
open scoped Classical BigOperators
noncomputable section
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T R W : Edges V}
    {f g m a p b d t r k e l : Sym2 V}
    {u v' x z : V} (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    {X : C.RegularIndex} {i : Fin (singleCount F)} (K : C.BlockKit)


theorem testers (I : Finset (Edges V)) (hh : I ⊆ C.basicTriangles f) :
    ∃ U : Edges V, C.Tests f U ∧ U.card ≤ I.card ∧
      ∀ T ∈ I, ∃ p ∈ U, ∃ r, T = {f,p,r} := by
  have H (i : I) : ∃ p, C.Trial f p ∧ ∃ r, i.val = {f,p,r} := by
    obtain ⟨ht,p,hp,r,hr,he⟩ := C.mem_basicTriangles.mp (hh i.property)
    exact ⟨p,⟨C.nonbase_blue hp,r,.inl hr,he ▸ ht⟩,r,he⟩
  choose z hz hu using H
  refine ⟨univ.image z,?_,by simpa using (card_image_le (s := univ) (f := z)),?_⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact hz i
  intro T ht
  exact ⟨_,mem_image_of_mem z (mem_univ ⟨T,ht⟩),hu ⟨T,ht⟩⟩

variable {I : Finset (Edges V)} {q : ℚ}

/-- A long heads purchase never removes any edge except f itself. -/
def Bill (C : ColorPlan G F) (f : Sym2 V) (go : Head16 V) (q : ℚ) :=
  ∃ Y : JointDraw V → Coin V → C.MarkBuy,
    (∀ w s, C.MarkBound (Y w s) (total16 C (Y w s)) 5 1) ∧
    (𝔼 w, 𝔼 s, C.tallyWeight (total16 C (Y w s))) ≤ (q : ℝ) ∧
    (∀ w s σ c, Y w s true σ c ⊆ {f}) ∧
    ∀ w s (K : C.BlockKit) σ c T, go T w s → ¬ K.secured true σ c T →
      ¬ Disjoint T (Y w s true σ c)

theorem controlled {go : Head16 V} (Z : JointDraw V → Coin V → Event V)
    (hl : ∀ w s, Cut.Reads 5 (Z w s))
    (hp : 72 * (𝔼 w, 𝔼 s, mass (Z w s)) ≤ q)
    (hh : ∀ w s (K : C.BlockKit) σ c T, go T w s → ¬K.secured true σ c T →
      f ∈ T ∧ Z w s c) : Bill C f go q := by
  let A w s := trigger16 f (Z w s)
  refine ⟨fun w s => heads16 C (A w s),?_,?_,?_,?_⟩
  · intro w s
    apply MarkBound.exact_size
    intro σ
    exact ((hl w s).map (fun p => if p then ({f} : Edges V) else ∅)).map Finset.card
  · apply le_trans (price16 C A (fun w s => 72 * mass (Z w s)) (fun _ _ => (triggered16 _ _).le))
    apply Rat.cast_le.mpr
    simpa only [←mul_expect] using hp
  · intro w s σ c
    simp only [heads16,A,trigger16,ite_true]
    split <;> simp
  intro w s K σ c T hg hn
  obtain ⟨ht,hz⟩ := hh w s K σ c T hg hn
  exact not_disjoint_iff.mpr ⟨f,ht,by simp [heads16,A,trigger16,hz]⟩

end
end Tuza.ColorPlan.RegularIndex.Direct17
