import Tuza.NoReserveCycle

/-! # A choice of reserved mark compatible with one base contact -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z : V} (M : C.ThreeFrame E a b c x y z)
    (h : IsOptimal (triangles G) F) (hn : C.NoChords x y z)
variable {p q p' q' p'' q'' : V → Prop} {R T J : Finset (Sym2 V)} {r s : Sym2 V}
    {u v : V} {i : PageGroup (Sym2 V)}
variable {d d' f k l : Sym2 V} {hinj : C.DistinctInputs}
variable {t l' m' : V}

structure SafeReserve (C : ColorPlan G F) (a x u : V) (r : Sym2 V) : Prop where
  tip : C.OpenTip a x u r
  marked : r ∈ C.marks
  safe : ∀ ⦃f d⦄, C.Calls f d → C.InputOK d r

theorem InputlessBlock.safe (he : C.InputlessBlock i) (hi : i ∈ C.B)
    (hf : IsFeasible (triangles G) F) (hr : r ∈ C.zone i)
    (hc : C.Calls f d) : C.InputOK d r := by
  intro j hj hd hri
  obtain rfl := zone_owner hf (mem_filter.mp (C.sub hi)).1 (mem_filter.mp (C.sub hj)).1 hr hri
  exact False.elim (he d hd f hc)

theorem ReserveData.options (A : C.ReserveData a b x) (hf : IsFeasible (triangles G) F) :
    ∃ u v r s, C.SafeReserve a x u r ∧ C.SafeReserve a x v s ∧ u ≠ v ∧ C.Separate r s := by
  obtain ⟨i,j,⟨hi,he⟩,⟨hj,he'⟩,hne⟩ := A.marks
  obtain ⟨u,r,hr,hm,w⟩ := hi.in_block
  obtain ⟨v,s,hs,hn,w'⟩ := hj.in_block
  have hd := Separate.of_distinct hf hi.1 hj.1 hne hr hs
  refine ⟨u,v,r,s,⟨w,hm,fun _ _ => he.safe hi.1 hf hr⟩,
    ⟨w',hn,fun _ _ => he'.safe hj.1 hf hs⟩,?_,hd⟩
  rintro rfl
  exact hd i hi.1 hr ((w.unique_red w' hf) ▸ hr)

theorem ReserveData.choice (A : C.ReserveData a b x) (hf : IsFeasible (triangles G) F)
    (t : V) : ∃ u r, C.SafeReserve a x u r ∧ u ≠ t := by
  obtain ⟨u,v,r,s,hu,hv,hne,_⟩ := A.options hf
  by_cases hh : u = t
  · exact ⟨v,s,hv,hh ▸ hne.symm⟩
  exact ⟨u,r,hu,hh⟩

theorem SafeReserve.fund (hu : C.SafeReserve a x u r) (hw : C.BaseOption b z t d s)
    (hsep : C.Separate r s) : C.FundedBase {r} b z t := by
  obtain ⟨f,hc,_⟩ := hw.data
  refine ⟨d,s,hw,?_⟩
  intro k hk
  rw [mem_singleton.mp hk]
  exact ⟨hu.safe hc,hsep.flip⟩

namespace ThreeFrame
include M h hn

theorem safe_neighbor (A : C.ReserveData b a x) (w : C.BaseOption b z t d s) :
    ∃ u r, C.SafeReserve b x u r ∧ u ≠ t ∧ C.FundedBase {r} b z t := by
  obtain ⟨m,n,r,k,hm,hn',hmn,hsep⟩ := A.options h.feasible
  have fallback {m n r k} (hm : C.SafeReserve b x m r) (hn' : C.SafeReserve b x n k)
      (hsep : C.Separate r k) (hno : ¬C.Separate r s) :
      ∃ u r, C.SafeReserve b x u r ∧ u ≠ t ∧ C.FundedBase {r} b z t := by
    obtain ⟨i,hi,hr,hs⟩ := Separate.failed hno
    refine ⟨n,k,hn',?_,hn'.fund w (Separate.other h.feasible hsep hi hr hs)⟩
    rintro rfl
    have hz : ¬ OnGroup i z := by
      intro hz
      have hd := M.nodup
      simp at hd
      rcases hm.tip.meets_zone hi hr with hb|hx
      · have := M.one_per_block h.feasible hn hi (by simp) (by simp) hb hz
        grind only
      · have := M.one_per_block h.feasible hn hi (by simp) (by simp) hx hz
        grind only
    obtain ⟨_,htag⟩ := w.tag
    have he : s = s(b,n) := by
      obtain ⟨_,_,he⟩ := w.data
      have hmem : s ∈ tri b z n := by simp [he]
      rw [tri,mem_insert,mem_insert,mem_singleton] at hmem
      rcases hmem with h1|h1|h1
      · exact False.elim (hz (OpenTip.zone_end hi hs (by simp [h1])))
      · exact False.elim (hz (OpenTip.zone_end hi hs (by simp [h1])))
      · exact h1.trans Sym2.eq_swap
    have hd := tri_distinct hn'.tip.triangle
    have heq := hn'.tip.forced h.feasible htag (by rw [he]; exact tip_edge _ _ _)
      (by rw [he,ne_eq,Sym2.eq_iff]; grind only)
    exact hsep i hi hr (heq ▸ hs)
  by_cases hr : C.Separate r s
  · by_cases hk : C.Separate k s
    · by_cases hmt : m = t
      · exact ⟨n,k,hn',hmt ▸ hmn.symm,hn'.fund w hk⟩
      exact ⟨m,r,hm,hmt,hm.fund w hr⟩
    exact fallback hn' hm hsep.flip hk
  exact fallback hm hn' hsep hr

theorem safe_far (hu : C.SafeReserve b x u r)
    (hw : C.BaseOption l' m' v d s)
    (hl : l' ∈ [a,c,y,z]) (hm : m' ∈ [a,c,y,z]) : C.FundedBase {r} l' m' v := by
  apply hu.fund hw
  intro i hi hr hs
  have hd := M.nodup
  simp at hd hl hm
  have h₁ : l' ∈ [a,b,c,x,y,z] := by simp; tauto
  have h₂ : m' ∈ [a,b,c,x,y,z] := by simp; tauto
  rcases hu.tip.meets_zone hi hr with hb|hx <;> rcases hw.meets_zone hi hs with hp|hq
  · have := M.one_per_block h.feasible hn hi (by simp) h₁ hb hp
    grind only
  · have := M.one_per_block h.feasible hn hi (by simp) h₂ hb hq
    grind only
  · have := M.one_per_block h.feasible hn hi (by simp) h₁ hx hp
    grind only
  · have := M.one_per_block h.feasible hn hi (by simp) h₂ hx hq
    grind only

end ThreeFrame
end Tuza.ColorPlan

