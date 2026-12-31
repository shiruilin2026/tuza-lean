import Tuza.ScarceLight

/-! # Combining the §20 policies on a finite set of weak singles

The same priority and vertex cut are used at all the singles. The
ticket requests form a set of contact triangles. The aggregate can use
a register shared with other singles, or a stand-alone light register.
-/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t u v : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


variable {K : C.BlockKit} {D : Duty V} {q₀ : ℚ}

structure BlockKit.WeakRule (K : C.BlockKit) (S : Finset (Sym2 V)) (f : Sym2 V)
    (D : Duty V) (q₀ : ℚ) where
  heads : Purchase V
  tails : C.TailRule
  lights : Finset (Finset (Sym2 V))
  light : ∀ T ∈ lights, C.LightEligible S T
  sub : ∀ π c, heads π c ⊆ S
  bits : ∀ π, ∃ W : Finset V, W.card ≤ 9 ∧ ∀ c d : V → Bool,
    (∀ v ∈ W, c v = d v) → heads π c = heads π d
  payHead : ∀ π c σ T e k, C.Incidence S T e k → (e = f → C.BasicKey e k → D π T k) →
    ¬ K.secured true σ c T → e ∈ heads π c ∨ T ∈ lights
  payTail : ∀ c σ T e k, C.Incidence S T e k → ¬ C.Dispensable S T →
    ¬ K.secured false σ c T → ¬Disjoint T (tails c σ)
  budget : 72 * (𝔼 π, 𝔼 c, ((heads π c).card : ℚ)) + 27/4 * lights.card +
    44 * (𝔼 c, 𝔼 σ, ((tails c σ).card : ℚ)) ≤ q₀

theorem BlockKit.WeakPlan.rule (A : K.WeakPlan S f D q₀) :
    Nonempty (K.WeakRule S f D q₀) := by
  obtain ⟨P,L,q,⟨B,hh,hm⟩,hl,hs,hw,hp,hq⟩ := A
  exact ⟨P,B,L,hl,hs,hw,hp,hh,(add_le_add le_rfl hm).trans hq⟩

structure WeakBatch (K : C.BlockKit) where
  sites : Finset (Finset (Sym2 V))
  single : ∀ S ∈ sites, {S} ∈ F
  edge : sites → Sym2 V
  duty : sites → Duty V
  price : sites → ℚ
  rule : ∀ i, K.WeakRule i.val (edge i) (duty i) (price i)

namespace WeakBatch
variable (A : WeakBatch K) (π : Order V) (c : V → Bool) (σ : C.B → Fin 3)

def heads := univ.biUnion fun i => (A.rule i).heads π c
def tails := univ.biUnion fun i => (A.rule i).tails c σ
def lights := univ.biUnion fun i => (A.rule i).lights

def outlay : ℚ := 72 * (𝔼 π, 𝔼 c, ((A.heads π c).card : ℚ)) +
    44 * (𝔼 c, 𝔼 σ, ((A.tails c σ).card : ℚ))

theorem budget : A.outlay + 27/4 * A.lights.card ≤ ∑ i, A.price i := by
  have hh : (𝔼 π, 𝔼 c, ((A.heads π c).card : ℚ)) ≤
      ∑ i, (𝔼 π, 𝔼 c, (((A.rule i).heads π c).card : ℚ)) := by
    simp only [← expect_sum_comm]
    refine expect_le_expect fun π _ => expect_le_expect fun c _ => ?_
    exact_mod_cast card_biUnion_le
  have ht : (𝔼 c, 𝔼 σ, ((A.tails c σ).card : ℚ)) ≤
      ∑ i, (𝔼 c, 𝔼 σ, (((A.rule i).tails c σ).card : ℚ)) := by
    simp only [← expect_sum_comm]
    refine expect_le_expect fun c _ => expect_le_expect fun σ _ => ?_
    exact_mod_cast card_biUnion_le
  have hl : (A.lights.card : ℚ) ≤ ∑ i, ((A.rule i).lights.card : ℚ) := by
    exact_mod_cast card_biUnion_le
  have hb := sum_le_sum (s := univ) fun i _ => (A.rule i).budget
  simp only [sum_add_distrib,← mul_sum] at hb
  unfold outlay
  linarith only [hh,ht,hl,hb]

theorem tail_hit (i : A.sites) (I : C.Incidence i.val T e k)
    (hd : ¬ C.Dispensable i.val T) (hn : ¬ K.secured false σ c T) :
    ¬ Disjoint T (A.tails c σ) := by
  obtain ⟨a,ha,hb⟩ := not_disjoint_iff.mp ((A.rule i).payTail c σ _ _ _ I hd hn)
  exact not_disjoint_iff.mpr ⟨a,ha,mem_biUnion.mpr ⟨_,mem_univ i,hb⟩⟩

theorem light (hl : T ∈ A.lights) : C.LightContact T := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hl
  exact ⟨_,A.single _ i.property,(A.rule i).light _ hi⟩

theorem head_hit (R : C.Register) (hL : ∀ T ∈ A.lights, R.HasLight T)
    (hv : IsFeasible (triangles G) F) (i : A.sites) (I : C.Incidence i.val T e k)
    (hd : e = A.edge i → C.BasicKey e k → A.duty i π T k)
    (hn : ¬ K.secured true σ c T) :
    ¬ Disjoint T (A.heads π c ∪ R.edges true c) := by
  rcases (A.rule i).payHead π c σ T e k I hd hn with hp|hl
  · have he : e ∈ T := by obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := I; simp
    exact not_disjoint_iff.mpr ⟨e,he,mem_union_left _ (mem_biUnion.mpr ⟨_,mem_univ i,hp⟩)⟩
  obtain ⟨a,ha,hb⟩ := not_disjoint_iff.mp
    ((hL _ (mem_biUnion.mpr ⟨_,mem_univ i,hl⟩)).hit hv hn)
  exact not_disjoint_iff.mpr ⟨a,ha,mem_union_right _ hb⟩

include h

theorem stand_alone : ∃ R : C.Register, (∀ T ∈ A.lights, R.HasLight T) ∧
    A.outlay + R.outlay ≤ (∑ i, A.price i) + 14 * C.release.card := by
  obtain ⟨R,H,ha⟩ := register_lights h (fun _ ht => A.light ht)
  exact ⟨R,H,by linarith only [A.budget,ha]⟩

theorem heads_card : (A.heads π c).card = ∑ i, ((A.rule i).heads π c).card := by
  refine card_biUnion ?_
  intro i _ j _ hn
  refine disjoint_left.mpr fun e he he' => hn (Subtype.ext (singleton_injective
    (h.feasible.owner (A.single _ i.property) (A.single _ j.property)
      (show e ∈ support {i.val} from ?_) ?_)))
  · simpa using (A.rule i).sub π c he
  simpa using (A.rule j).sub π c he'

theorem count : A.sites.card ≤ packingNumber G := by
  have hsub : allSingles A.sites ⊆ F := by
    intro j hj
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hj
    exact A.single _ hs
  have hc := card_le_card hsub
  rw [allSingles,card_image_of_injective _ singleton_injective] at hc
  exact hc.trans (h.feasible.card_le_nu (triangles_triple G))

theorem heads_integer :
    Cut.IntegerBill 9 (packingNumber G) (fun x => ((A.heads π (Cut.color x)).card : ℝ)) := by
  choose W hW hlocal using fun i => (A.rule i).bits π
  let ι := A.sites.equivFin.symm
  let g (i : A.sites) (x : Signs.Cube (Fintype.card V)) : ℤ :=
    ((A.rule i).heads π (Cut.color x)).card
  refine ⟨_,fun j => (W (ι j)).image (Fintype.equivFin V),fun j => g (ι j),
    by exact_mod_cast A.count h,fun j => card_image_le.trans (hW (ι j)),?_,?_⟩
  · intro j x y he
    dsimp only [g]
    rw [hlocal (ι j) (Cut.color x) (Cut.color y) (fun v hv => he _ (mem_image_of_mem _ hv))]
  intro x
  dsimp only
  rw [Equiv.sum_comp ι (fun i => (g i x : ℝ)),A.heads_card h π _]
  simp only [g,Int.cast_natCast,Nat.cast_sum]

end WeakBatch


end
end Tuza.ColorPlan

