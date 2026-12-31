import Tuza.MergedTrade
import Tuza.BaseOptions

/-! # The input conflicts used in the graph of priority contacts -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H D : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {P : Finset (Finset (Sym2 V))} {S T W X Y : Finset (Sym2 V)}
    {e f g d k l m n r s t a b : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

def Opposed (C : ColorPlan G F) (d e : Sym2 V) : Prop :=
  ∃ i ∈ books (F \ C.B), d ∈ support i ∧ e ∈ support i ∧
    ∀ t ∈ i, d ∈ t ∨ e ∈ t

def Clashes (C : ColorPlan G F) (d e : Sym2 V) : Prop :=
  C.Opposed d e ∨ (∃ i ∈ C.B, d ∈ C.zone i ∧ e ∈ C.zone i ∧ Apart d e)

theorem Opposed.flip (A : C.Opposed d e) : C.Opposed e d := by
  obtain ⟨i,hi,hd,he,hp⟩ := A
  exact ⟨i,hi,he,hd,fun t ht => (hp t ht).symm⟩

theorem Clashes.flip (A : C.Clashes d e) : C.Clashes e d := by
  rcases A with A|⟨i,hi,hd,he,hp⟩
  · exact .inl A.flip
  exact .inr ⟨i,hi,he,hd,hp.symm⟩

theorem OrdinarySpoke.no_zone (A : C.OrdinarySpoke e) (hf : IsFeasible (triangles G) F)
    (hi : i ∈ C.B) : e ∉ C.zone i := by
  obtain ⟨j,hj,he,_⟩ := A
  rw [zone,ite_eq_left hi]
  exact disjoint_left.mp (C.rest_disjoint hf (mem_filter.mp hj).1 hi) he

theorem Clashes.spoke (A : C.Clashes d e) (hf : IsFeasible (triangles G) F)
    (he : C.OrdinarySpoke e) : C.Opposed d e := by
  rcases A with A|⟨_,hi,_,hm,_⟩
  · exact A
  exact (he.no_zone hf hi hm).elim

theorem Clashes.target (A : C.Clashes d e) :
    ∃ i ∈ books F, d ∈ C.zone i ∧ e ∈ C.zone i := by
  rcases A with ⟨i,hi,hd,he,_⟩|⟨i,hi,hd,he,_⟩
  · obtain ⟨hi,hc⟩ := mem_filter.mp hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact ⟨i,mem_filter.mpr ⟨hi,hc⟩,by simpa [zone,hn] using hd,by simpa [zone,hn] using he⟩
  exact ⟨i,C.sub hi,hd,he⟩

theorem Clashes.meet (hf : IsFeasible (triangles G) F) (hd : d ∉ core (F \ C.B))
    (A : C.Clashes d e) (B : C.Clashes d f) : ¬ Apart e f := by
  obtain ⟨i,hi,hdi,hei⟩ := A.target
  obtain ⟨j,hj,hdj,hfj⟩ := B.target
  obtain rfl := zone_owner hf (mem_filter.mp hi).1 (mem_filter.mp hj).1 hdi hdj
  by_cases hb : i ∈ C.B
  · have geom {g} (L : C.Clashes d g) : Apart d g := by
      rcases L with ⟨j,hj,hdj,_⟩|⟨_,_,_,_,ha⟩
      · obtain ⟨hj,hn⟩ := mem_sdiff.mp (mem_filter.mp hj).1
        have hdz : d ∈ C.zone j := by simpa [zone,hn] using hdj
        exact (hn (zone_owner hf (mem_filter.mp hi).1 hj hdi hdz ▸ hb)).elim
      exact ha
    have heq := unique_opposite hf hi hdi hei hfj (geom A) (geom B)
    subst f
    induction e using Sym2.inductionOn with
    | _ x y => exact fun ha => ha x (by simp) (by simp)
  have hall {g} (L : C.Clashes d g) : ∀ t ∈ i, d ∈ t ∨ g ∈ t := by
    rcases L with ⟨j,hj,hdj,_,hp⟩|⟨j,hj,hdj,_,_⟩
    · obtain ⟨hj,hn⟩ := mem_sdiff.mp (mem_filter.mp hj).1
      have hdz : d ∈ C.zone j := by simpa [zone,hn] using hdj
      obtain rfl := zone_owner hf (mem_filter.mp hi).1 hj hdi hdz
      exact hp
    obtain rfl := zone_owner hf (mem_filter.mp hi).1 (mem_filter.mp (C.sub hj)).1 hdi hdj
    exact (hb hj).elim
  have hiF := (mem_filter.mp hi).1
  obtain ⟨t,ht,htd⟩ := (hf.mono (show F \ C.B ⊆ F from sdiff_subset)).avoid_noncore hd i
    (mem_sdiff.mpr ⟨hiF,hb⟩)
  rw [disjoint_singleton_left] at htd
  obtain ⟨v,hv,hv'⟩ := common_vertex_in_triangle ((hf.valid _ hiF).subset ht)
    ((hall A t ht).resolve_left htd) ((hall B t ht).resolve_left htd)
  exact fun ha => ha v hv hv'

end Tuza.ColorPlan

