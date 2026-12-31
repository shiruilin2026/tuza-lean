import Tuza.ScarceHead

/-! # A single-site contract for §20

A duty is a subset of the basic incidences at the distinguished
edge. All exterior bases require protection on heads. The light
purchases are listed as actual contact triangles for registration.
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

variable {K : C.BlockKit} {D J : Duty V} {L M : Finset (Finset (Sym2 V))}

def LightEligible (C : ColorPlan G F) (S T : Finset (Sym2 V)) :=
  ∃ e ∈ S, T ∈ C.exteriorBases e ∧ ¬C.HasBasicSpoke e

def Lights (C : ColorPlan G F) (S : Finset (Sym2 V))
    (L : Finset (Finset (Sym2 V))) (n : ℚ) :=
  (∀ T ∈ L, C.LightEligible S T) ∧ (L.card : ℚ) ≤ n

theorem Lights.union {a b : ℚ} (H : C.Lights S L a) (J : C.Lights S M b) :
    C.Lights S (L ∪ M) (a + b) := by
  refine ⟨fun T ht => (mem_union.mp ht).elim (H.1 T) (J.1 T),?_⟩
  exact (show ((L ∪ M).card : ℚ) ≤ L.card + M.card by exact_mod_cast card_union_le _ _).trans
    (add_le_add H.2 J.2)

theorem no_lights (C : ColorPlan G F) (S : Finset (Sym2 V)) : C.Lights S ∅ 0 := by
  simp [Lights]

theorem all_lights (hs : {S} ∈ F) (he : e ∈ S) (hn : ¬ C.HasBasicSpoke e) :
    C.Lights S (C.exteriorBases e) (C.exteriorOptions e).card :=
  ⟨fun _ ht => ⟨e,he,ht,hn⟩,by rw [card_exteriorOptions hs he]⟩

theorem Scarce.no_spoke (D : C.Scarce S f g m) : ¬ C.HasBasicSpoke g := by
  rintro ⟨T,H⟩
  exact notMem_empty T (D.empty ▸ H.basic)

def sideCount (C : ColorPlan G F) (g m : Sym2 V) : ℚ :=
  (C.exteriorOptions g).card + (C.exteriorOptions m).card

def sideList (C : ColorPlan G F) (g m : Sym2 V) :=
  C.exteriorBases g ∪ C.exteriorBases m

theorem Scarce.lights (D : C.Scarce S f g m) :
    C.Lights S (C.sideList g m) (C.sideCount g m) :=
  (all_lights D.single D.second D.no_spoke).union (all_lights D.single D.last D.swap.no_spoke)

theorem Incidence.option (I : C.Incidence S T e k) (H : C.ExteriorOption e k) :
    T ∈ C.exteriorBases e := by
  obtain ⟨ht,_,_,_,b,hb,r,hr,hk,rfl⟩ := I
  obtain rfl := C.exterior_tag hk H.1
  obtain ⟨a,d,ha,hT⟩ := H.triangle
  obtain rfl := partner_of_same_red ht hT
  exact mem_exteriorBases.mpr ⟨C.mem_baseTriangles.mpr ⟨ht,b,d,_,ha,hr,rfl⟩,_,by simp,H.1⟩

theorem Incidence.basic (I : C.Incidence S T e k) (H : C.BasicKey e k) :
    T ∈ C.basicTriangles e := by
  obtain ⟨ht,_,_,_,b,hb,r,hr,hk,rfl⟩ := I
  obtain rfl := C.exterior_tag hk H.1
  obtain ⟨a,ha,hT⟩ := H.2
  obtain rfl := partner_of_same_red ht hT
  exact C.mem_basicTriangles.mpr ⟨ht,b,ha,_,H.1,rfl⟩

/-- The local direct purchases, their associated light requests, and
an actual tails rule. The charge counts every request individually. -/
def BlockKit.WeakPlan (K : C.BlockKit) (S : Finset (Sym2 V)) (f : Sym2 V)
    (D : Duty V) (p : ℚ) : Prop :=
  ∃ (P : Purchase V) (L : Finset (Finset (Sym2 V))) (q : ℚ),
    K.HomeCost S q ∧
    (∀ T ∈ L, C.LightEligible S T) ∧
    (∀ π c, P π c ⊆ S) ∧
    (∀ π, ∃ W : Finset V, W.card ≤ 9 ∧ ∀ c d : V → Bool,
      (∀ v ∈ W, c v = d v) → P π c = P π d) ∧
    (∀ π c σ T e k, C.Incidence S T e k → (e = f → C.BasicKey e k → D π T k) →
      ¬ K.secured true σ c T → e ∈ P π c ∨ T ∈ L) ∧
    72 * (𝔼 π, 𝔼 c, ((P π c).card : ℚ)) + 27/4 * L.card + q ≤ p

theorem BlockKit.WeakPlan.restrict {p q : ℚ} (P : K.WeakPlan S f D p)
    (hp : p ≤ q) (hd : ∀ π T k, C.Incidence S T f k → C.BasicKey f k → J π T k → D π T k) :
    K.WeakPlan S f J q := by
  obtain ⟨P,L,q,ht,hl,hs,hw,hh,hp'⟩ := P
  refine ⟨P,L,q,ht,hl,hs,hw,?_,hp'.trans hp⟩
  intro π c σ T e k I H
  apply hh π c σ T e k I
  rintro rfl hB
  exact hd π T k I hB (H rfl hB)

namespace Scarce
variable (A : C.Scarce S f g m)
include A h

theorem assemble {a n q p : ℚ} (B : K.Bid S f J a) (R : K.HomeCost S q)
    (H : C.Lights S L n) (b : Bool)
    (hg : b = true ∨ C.exteriorBases g ⊆ L)
    (hm : C.exteriorBases m ⊆ L)
    (hd : ∀ π T k, C.Incidence S T f k → C.BasicKey f k → D π T k → J π T k)
    (hu : ∀ π T k, C.Incidence S T f k → C.ExteriorOption f k → J π T k ∨ T ∈ L)
    (hp : a + (if b then 36 else 0) + 27/4 * n + q ≤ p) : K.WeakPlan S f D p := by
  obtain ⟨P,⟨hs,hl⟩,hh,hc⟩ := B
  let Q (c : V → Bool) := if b then crossingPay g c else ∅
  refine ⟨fun π c => P π c ∪ Q c,L,q,R,H.1,?_,?_,?_,?_⟩
  · intro π c
    exact union_subset ((hs π c).trans (singleton_subset_iff.mpr A.first))
      (by simp only [Q,crossingPay]; split_ifs <;> simp [A.second])
  · intro π
    obtain ⟨W,hw,hh⟩ := hl π
    obtain ⟨Z,hz,hz'⟩ := tests_local_bits (C := C) (e := g) (A := ∅) (by simp [Tests])
    refine ⟨W ∪ Z,(card_union_le _ _).trans (by simp at hz; omega),?_⟩
    intro c d hcd
    have hu := hh c d (fun _ hv => hcd _ (mem_union_left _ hv))
    have hv := (hz' c d (fun _ hv => hcd _ (mem_union_right _ hv))).1
    simp only [hu,Q,crossingPay,hv]
  · intro π c σ T e k I H' hn
    have he := I.2.2.1
    rw [A.face h,mem_insert,mem_insert,mem_singleton] at he
    have ho := (I.at_outer h.feasible hn).1
    rcases he with rfl|rfl|rfl
    · have hJ : J π T k ∨ T ∈ L := ho.elim
        (fun hb => .inl (hd π _ _ I hb (H' rfl hb))) (hu π _ _ I)
      exact hJ.imp_left fun hx => mem_union_left _ (hh π c σ T k I hx hn)
    · rcases hg with rfl|hs
      · exact .inl (mem_union_right _ (by simp [Q,crossingPay,(I.unpaid hn).1]))
      exact .inr (hs (I.option (ho.resolve_left (A.blank _ A.second A.fg.symm _))))
    exact .inr (hm (I.option (ho.resolve_left (A.blank _ A.last A.fm.symm _))))
  have hQ : 72 * (𝔼 c, ((Q c).card : ℚ)) ≤ if b then 36 else 0 := by
    cases b <;> norm_num [Q,crossing_mean (A.active h).2.1]
  have h₁ : (𝔼 π, 𝔼 c, ((P π c ∪ Q c).card : ℚ)) ≤
      (𝔼 π, 𝔼 c, ((P π c).card : ℚ)) + (𝔼 c, ((Q c).card : ℚ)) := by
    rw [← Fintype.expect_const (ι := Order V) (𝔼 c, ((Q c).card : ℚ)),← expect_add_distrib]
    refine expect_le_expect fun π _ => ?_
    rw [← expect_add_distrib]
    exact expect_le_expect fun c _ => by exact_mod_cast card_union_le _ _
  linarith only [h₁,hc,H.2,hQ,hp]

end Scarce

end
end Tuza.ColorPlan

