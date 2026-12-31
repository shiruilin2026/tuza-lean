import Tuza.LateDouble

/-! # Excluding a separate red opposite doubled options (§21)

Use disjoint inputs against a second base. Against a spoke, use
the two distinct targets and the fact that each misses both tips. -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k r s t a b p q d l j m : Sym2 V}
    {u v w x y z α : V} (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)


/-- The endpoints of paired inputs exhaust their target. -/
theorem Paired.exhausts (P : C.Paired d e) (hf : IsFeasible (triangles G) F)
    {i : PageGroup (Sym2 V)} (hi : i ∈ books F) (hd : d ∈ C.zone i)
    (hu : OnGroup i u) : u ∈ d ∨ u ∈ e := by
  obtain ⟨j, hj, hd', he⟩ := P.target
  obtain rfl := zone_owner hf (mem_filter.mp hi).1 (mem_filter.mp hj).1 hd hd'
  obtain ⟨hi, hc⟩ := mem_filter.mp hi
  obtain ⟨a, b, x, y, rfl, _, _⟩ := (hf.valid _ hi).shape hc
  let K := ({a, b, x, y} : Finset V)
  have hh {t : Sym2 V} (ht : t ∈ C.zone {tri a b x, tri a b y}) :
      t.toFinset ⊆ K ∧ t.toFinset.card = 2 := by
    constructor
    · intro z hz
      simpa only [K, mem_insert, mem_singleton] using on_pair.mp (zone_on ht (mem_toFinset.mp hz))
    · induction t using Sym2.ind with | h l m =>
      have hne := (show G.Adj l m from zone_edge hf hi ht).ne
      rw [Sym2.toFinset_mk_eq, card_pair hne]
  have heq : e.toFinset = K \ d.toFinset := by
    apply eq_of_subset_of_card_le
    · intro z hz
      exact mem_sdiff.mpr ⟨(hh he).1 hz, fun hz' =>
        P.ends z (mem_toFinset.mp hz') (mem_toFinset.mp hz)⟩
    rw [card_sdiff_of_subset (hh hd).1, (hh hd).2, (hh he).2]
    have hs : K.card ≤ 4 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_three _)
    omega
  rw [←mem_toFinset, ←mem_toFinset, heq, mem_sdiff]
  have hm : u ∈ K := by simpa only [K, mem_insert, mem_singleton] using on_pair.mp hu
  tauto

namespace DoubleOption
variable (D : C.DoubleOption α x y u v) (J : C.PriorityJoin (tri α x y) T f g t)
    (B : C.SideContact T g k b s) (hf : s(α, x) ≠ f)
    (hs : s ∉ extended G F) (hst : s ≠ t)
include h hinj J D B hf hs hst


theorem base_blocked (hc : C.Calls b m) (H : ¬ Retained t b s s(x, u) s(α, u)) : False := by
  obtain ⟨l, hv⟩ := D.xv.base
  obtain ⟨j, hu⟩ := D.yu.base
  have A := D.flip.left h.feasible hf hv
  have E : C.SideBase T g k b m s := ⟨B.edge, B.other, B.triangle, hc, B.red⟩
  have P := D.paired h hinj hv hu
  have R := D.alternative J B h.feasible H
  have M := J.retained_clash h hinj A E hs hst R (.outside D.xv.red.rev.out)
  have he := hc.same_if_clash h hinj hu (C.calls_free h.feasible hv)
    M.flip (P.clashes h.feasible) (D.collision J B h.feasible H).1 (by simp : u ∈ _)
  subst b
  have hne : s(x, u) ≠ s(y, u) := by
    have hh := D.different h.feasible
    simp only [ne_eq, Sym2.eq_iff] at *
    grind only
  have hr : s(α, u) = s := by_contra fun hn => H ⟨D.red_out J h.feasible, hn, hne⟩
  subst s
  have U := D.swap.left h.feasible (D.different h.feasible).symm hu
  have heq : k = s(α, y) := partner_of_same_red (e := s(y, u)) (a := s(α, u))
    (by rw [insert_comm]; exact B.triangle) (by rw [insert_comm]; exact U.triangle)
  exact disjoint_left.mp (J.separate h.feasible) (tip_edge _ _ _) (heq ▸ B.edge)

theorem against_base (hc : C.Calls b m) : False := by
  by_cases hu : Retained t b s s(x, u) s(α, u)
  · by_cases hv : Retained t b s s(x, v) s(α, v)
    · obtain ⟨_, cu⟩ := D.xu.base
      obtain ⟨_, cv⟩ := D.xv.base
      have A := D.left h.feasible hf cu
      have H := D.flip.left h.feasible hf cv
      have E : C.SideBase T g k b m s := ⟨B.edge, B.other, B.triangle, hc, B.red⟩
      exact J.no_two_retained h hinj A H E hs hst hu hv
        (A.apart h hinj H D.xu.red.rev.out D.xv.red.rev.out D.red_ne) (.inl D.red_ne)
    exact D.flip.base_blocked h hinj J B hf hs hst hc hv
  exact D.base_blocked h hinj J B hf hs hst hc hu

theorem shared_target (hb : C.OrdinarySpoke b) (hc : C.Calls s(x, v) l)
    (hv : Retained t b s s(x, v) s(α, v)) :
    ∃ i ∈ books F, l ∈ C.zone i ∧ b ∈ C.zone i := by
  by_cases he : l = b
  · subst b
    obtain ⟨_, hu⟩ := D.yu.base
    obtain ⟨i, hi, hl, _⟩ := (D.paired h hinj hc hu).target
    exact ⟨i, hi, hl, hl⟩
  have A := D.flip.left h.feasible hf hc
  have M := (J.requests h A.contact B hs hv.join hst hv.fixed hv.base).base_spoke h
    A.call hb (A.separate h J.left) he
  exact (show C.Clashes l b from .inl M).target

theorem spoke_blocked (hb : C.OrdinarySpoke b) (H : ¬ Retained t b s s(x, u) s(α, u)) :
    False := by
  obtain ⟨l, hv⟩ := D.xv.base
  obtain ⟨j, hu⟩ := D.yu.base
  obtain ⟨i, hi, hl, hb'⟩ := D.shared_target h hinj J B hf hs hst hb hv
    (D.alternative J B h.feasible H)
  have hU := zone_on hb' (D.collision J B h.feasible H).1
  obtain ⟨_, hx⟩ := D.xu.base
  rcases (D.paired h hinj hv hu).exhausts h.feasible hi hl hU with h₁|h₂
  · exact (D.left h.feasible hf hx).no_spoke
      (hv.leg h.feasible (by simp : x ∈ _) h₁).1 rfl
  exact (D.swap.left h.feasible (D.different h.feasible).symm hu).no_spoke
    (hu.leg h.feasible (by simp : y ∈ _) h₂).1 rfl

theorem against_spoke (hb : C.OrdinarySpoke b) : False := by
  by_cases hu : Retained t b s s(x, u) s(α, u)
  · by_cases hv : Retained t b s s(x, v) s(α, v)
    · obtain ⟨d, cu⟩ := D.xu.base
      obtain ⟨l, cv⟩ := D.xv.base
      obtain ⟨j, cs⟩ := D.yu.base
      obtain ⟨i, hi, hd, hb₁⟩ := D.flip.shared_target h hinj J B hf hs hst hb cu hu
      obtain ⟨k, hk, hl, hb₂⟩ := D.shared_target h hinj J B hf hs hst hb cv hv
      obtain rfl := zone_owner h.feasible (mem_filter.mp hi).1 (mem_filter.mp hk).1 hb₁ hb₂
      have A := D.left h.feasible hf cu
      have H := D.flip.left h.feasible hf cv
      have Q : C.Paired l d := ⟨(A.apart h hinj H D.xu.red.rev.out D.xv.red.rev.out
        D.red_ne).symm, _, hi, hl, hd⟩
      obtain rfl := Q.unique h.feasible (D.paired h hinj cv cs)
      have he := cu.same_input cs h.feasible hinj
      have hh := D.different h.feasible
      simp only [Sym2.eq_iff, ne_eq] at he hh
      grind only
    exact D.flip.spoke_blocked h hinj J B hf hs hst hb hv
  exact D.spoke_blocked h hinj J B hf hs hst hb hu

omit hf hst in
theorem forces_red (partner : C.OrdinarySpoke b ∨ ∃ m, C.Calls b m) : s = t := by
  by_contra hn
  by_cases he : s(α, x) = f
  · rw [tri_swap_last] at J
    have hy : s(α, y) ≠ f := he ▸ (D.different h.feasible).symm
    rcases partner with hb|⟨_, hc⟩
    · exact D.swap.against_spoke h hinj J B hy hs hn hb
    exact D.swap.against_base h hinj J B hy hs hn hc
  rcases partner with hb|⟨_, hc⟩
  · exact D.against_spoke h hinj J B he hs hn hb
  exact D.against_base h hinj J B he hs hn hc

end DoubleOption
end Tuza.ColorPlan
