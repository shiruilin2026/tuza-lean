import Tuza.Partners
import Tuza.Plans

/-! # Correction lists before any base releases (§§3 and 4) -/
namespace Tuza
open Finset Sym2

variable {E : Type*} [DecidableEq E] {H : Finset (Finset E)}
  {F : GroupFamily E} {S T : Finset E} {e : E}

theorem IsFeasible.single_sub (hS : {S} ∈ F) : S ⊆ occupied F := by
  simpa using support_subset_occupied hS

theorem IsOptimal.single_two (h : IsOptimal H F) (h3 : TripleSystem H)
    (hs : {S} ∈ F) (he : e ∈ S) (ht : T ∈ H) (het : e ∈ T) :
    2 ≤ (T ∩ occupied F).card := by
  by_contra! hle
  have hm := mem_inter.mpr ⟨het, IsFeasible.single_sub hs he⟩
  have heq : T ∩ occupied F = {e} := eq_singleton_iff_unique_mem.mpr
    ⟨hm,fun i hi => card_le_one.mp (by omega : (T ∩ occupied F).card ≤ 1) i hi e hm⟩
  obtain ⟨u,v,hg,hn,he'⟩ := h.only_base h3 ht heq
  have hne : ({S} : PageGroup E) ≠ {u,v} := by
    intro heq'
    have hcard := congrArg card heq'
    simp [card_pair hn] at hcard
  have hd : Disjoint (support {S}) (support {u,v}) := h.feasible.disjoint hs hg hne
  rw [support_singleton] at hd
  apply disjoint_left.mp hd he
  apply fixed_subset
  rw [fixed_pair, he']
  simp

variable {V : Type*} [DecidableEq V] [Fintype V]
  {G : SimpleGraph V} {B : GroupFamily (Sym2 V)} {A : Finset (Sym2 V)}

/-- Retaining all possible occupied partners on a spoke or a single
only strengthens the absence of a transversal. -/
def BasicInc (G : SimpleGraph V) (B : GroupFamily (Sym2 V))
    (A : Finset (Sym2 V)) (e r : Sym2 V) : Prop :=
  r ∉ occupied B ∧ ∃ f ∈ occupied B, f ∉ A ∧ {e,f,r} ∈ triangles G ∧
    HasPartner (B \ {{A}}) {e,f,r}

theorem IsOptimal.no_common_partner_edge (h : IsOptimal (triangles G) B)
    (hs : {A} ∈ B) {a b f r q : Sym2 V} (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b)
    (hf : f ∉ A) (hr : r ∉ occupied B) (hq : q ∉ occupied B) (hd : r ≠ q)
    (ht : {a,f,r} ∈ triangles G) (hu : {b,f,q} ∈ triangles G) : False := by
  have hA := (h.feasible.valid _ hs).subset (mem_singleton_self A)
  have htr := shared_partner_triangle hA ha hb hne hf
    (fun hr' => hr (IsFeasible.single_sub hs hr')) (fun hq' => hq (IsFeasible.single_sub hs hq'))
    hd ht hu
  have hs' : ({a,b} : Finset _) ⊆ A := insert_subset ha (singleton_subset_iff.mpr hb)
  have hc : (A \ {a,b}).card = 1 := by
    rw [card_sdiff_of_subset hs',triangles_triple G A hA,card_pair hne]
  obtain ⟨x,hx⟩ := card_eq_one.mp hc
  have hxm : x ∈ A \ {a,b} := by rw [hx]; simp
  have h2 := h.single_two (triangles_triple G) hs (mem_sdiff.mp hxm).1 htr
    (mem_union_left _ hxm)
  have hh : ((A \ {a,b}) ∪ {r,q}) ∩ occupied B ⊆ {x} := by
    intro y hy
    rw [hx] at hy
    simp only [mem_inter,mem_union,mem_insert,mem_singleton] at hy ⊢
    grind only
  have := card_le_card hh
  simp only [card_singleton] at this
  omega

theorem IsOptimal.no_basic_transversal (h : IsOptimal (triangles G) B)
    (hs : {A} ∈ B) : ¬ ∃ r : A → Sym2 V, Function.Injective r ∧
      ∀ i, BasicInc G B A i.val (r i) := by
  rintro ⟨r,hr,hc⟩
  have hn (i : A) := (hc i).1
  choose f hf hspec using fun i => (hc i).2
  have hfinj : Function.Injective f := by
    intro i j hEq
    by_contra hne
    have hne' := fun h : i.val = j.val => hne (Subtype.ext h)
    apply h.no_common_partner_edge hs i.property j.property hne' (hspec i).1
      (hn i) (hn j) (fun h => hne (hr h)) (hspec i).2.1
    rw [hEq]
    exact (hspec j).2.1
  let p (i : A) : Finset (Sym2 V) := {i.val,f i,r i}
  have hdis (i j : A) (hne : i ≠ j) : Disjoint (p i) (p j) := by
    have h₁ := i.property
    have h₂ := j.property
    have h₃ := (hspec i).1
    have h₄ := (hspec j).1
    have h₅ := IsFeasible.single_sub hs h₁
    have h₆ := IsFeasible.single_sub hs h₂
    have h₇ := hf i
    have h₈ := hf j
    have h₉ := hn i
    have h₁₀ := hn j
    have h₁₁ := hr.ne hne
    have h₁₂ := hfinj.ne hne
    have h₁₃ : i.val ≠ j.val := fun e => hne (Subtype.ext e)
    refine disjoint_left.mpr ?_
    intro e hi hj
    simp only [p,mem_insert,mem_singleton] at hi hj
    grind only
  have hpinj : Function.Injective p := by
    intro i j heq
    by_contra hne
    have hi : i.val ∈ p i := by simp [p]
    exact disjoint_left.mp (hdis i j hne) hi (heq ▸ hi)
  have hp : IsPacking (triangles G) (univ.image p) := by
    constructor
    · intro t ht
      obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      exact (hspec i).2.1
    · intro t ht u hu hne
      obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      obtain ⟨j,_,rfl⟩ := mem_image.mp hu
      exact hdis i j (fun he => hne (congrArg p he))
  have hcard : (univ.image p).card = 3 := by
    rw [card_image_of_injective _ hpinj,card_univ,Fintype.card_coe]
    exact triangles_triple G _ ((h.feasible.valid _ hs).subset (mem_singleton_self A))
  apply h.no_three (triangles_triple G) hs hp hcard
  intro u hu
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  exact (hspec i).2.2

theorem IsOptimal.corrections (h : IsOptimal (triangles G) B) :
    ∃ L R : Finset (Sym2 V), L.card + R.card + 2 * (books B).card ≤ 2 * B.card ∧
      ∀ A : Finset (Sym2 V), {A} ∈ B → ∀ e ∈ A, ∀ r,
        BasicInc G B A e r → e ∈ L ∨ r ∈ R :=
  all_choices h.feasible (triangles_triple G) (BasicInc G B) fun _ => h.no_basic_transversal

end Tuza
