import Tuza.BaseSpokeTable
import Tuza.AlphaAway
import Tuza.SpokeTip

/-! # Labeling the target in the base–spoke exchange -/
namespace Tuza.Adjacent
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {S : Finset (Sym2 V)} {b : PageGroup (Sym2 V)}
    {α β u a y v c d m n : V}

omit [Fintype V] in
private theorem rename_target (hy : y ≠ c) (hv : v ≠ c)
    (hg : s(y,v) = s(c,n) ∨ s(y,v) = s(m,n)) :
    pairBook c m d n = pairBook y c v d ∨ pairBook c m d n = pairBook v c y d := by
  simp only [Sym2.eq_iff] at hg
  have hn : (y = m ∧ v = n) ∨ (y = n ∧ v = m) := by grind only
  have ht : pairBook c m d n = pairBook m c n d := by
    rw [pairBook,pairBook,tri_swap c m d,tri_swap c m n,pair_comm]
  rcases hn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ht
  · exact .inr ht

theorem spoke_table (h : IsOptimal (triangles G) F)
    (hs : {tri β α y} ∈ F) (hb : pairBook β u c d ∈ books F)
    (hk : pairBook c m d n ∈ books F)
    (hn : [β,α,y,u,v,c,d].Nodup)
    (hg : s(y,v) = s(c,n) ∨ s(y,v) = s(m,n)) (ha : a = α ∨ a = β)
    (hav : s(a,v) ∈ G.edgeSet) (hr : s(α,u) ∈ G.edgeSet)
    (hav' : s(a,v) ∉ occupied F) (hr' : s(α,u) ∉ occupied F) : False := by
  have hne := hn
  simp at hne
  have ht := rename_target (d := d) (by grind only) (by grind only) hg
  rcases ha with ha|ha
  · subst a
    rw [tri_swap] at hs
    have h' : [α,β,y,u,v,c,d].Nodup := by simp; grind only
    rcases ht with ht|ht
    · rw [ht] at hk
      exact BaseSpokeTable.x_yc h hs h' hb hk hav hr hav' hr'
    · rw [ht] at hk
      exact BaseSpokeTable.x_vc h hs h' hb hk hav hr hav' hr'
  · subst a
    rcases ht with ht|ht
    · rw [ht] at hk
      exact BaseSpokeTable.a_yc h hs hn hb hk hav hr hav' hr'
    · rw [ht] at hk
      exact BaseSpokeTable.a_vc h hs hn hb hk hav hr hav' hr'

theorem Side.spoke_frame (h : IsOptimal (triangles G) F) (hs : {S} ∈ F)
    (A : Side G F S b (pairBook c m d n) β α u s(c,d))
    (hk : pairBook c m d n ∈ books F)
    (hy : s(y,a) ∈ S) (hu : tri y a v ∈ triangles G)
    (hg : s(y,v) ∈ support (pairBook c m d n))
    (hh : s(y,v) = s(c,n) ∨ s(y,v) = s(m,n)) (hz : s(a,v) ∉ occupied F) : False := by
  have hα := A.alpha_away h hs hk
  have yk : OnGroup (pairBook c m d n) y := ⟨_,hg,by simp⟩
  have vk : OnGroup (pairBook c m d n) v := ⟨_,hg,by simp⟩
  obtain ⟨hβ,huk⟩ := A.target_away h.feasible hk
  have hyβ : y ≠ β := fun he => hβ (he ▸ yk)
  have hyα : y ≠ α := fun he => hα (he ▸ yk)
  have hvβ : v ≠ β := fun he => hβ (he ▸ vk)
  have hvα : v ≠ α := fun he => hα (he ▸ vk)
  have hvu : v ≠ u := fun he => huk (he ▸ vk)
  obtain ⟨l,o,p,_,_,_,rfl⟩ := (mem_triangles G).mp
    ((h.feasible.valid _ hs).subset (mem_singleton_self S))
  obtain ⟨w,hw⟩ := page_form A.demand
  rw [hw] at hy
  have hye := endpoint_of_tri hy (by simp : y ∈ s(y,a))
  have hae := endpoint_of_tri hy (by simp : a ∈ s(y,a))
  have hv := tri_distinct hu
  have he : y = w := by grind only
  subst w
  have ha : a = α ∨ a = β := by grind only
  have h₁ := A.input_away h.feasible hs (by simp : c ∈ s(c,d))
  have h₂ := A.input_away h.feasible hs (by simp : d ∈ s(c,d))
  have h₃ := A.off_single h.feasible hs
  have h₄ := (h.feasible.valid _ hs).subset (mem_singleton_self _)
  rw [hw] at h₁ h₂ h₃ h₄ hs
  have htri := tri_distinct h₄
  have h₁' := off h₁
  have h₂' := off h₂
  have h₃' := off h₃
  have hsrc := (h.feasible.valid _ (mem_filter.mp A.source).1).source_at
    (mem_filter.mp A.source).2 A.base A.closing
  have hmem : pairBook β u c d ∈ books F := by
    rw [pairBook,← hsrc]
    exact A.source
  have hc := corners h.feasible hmem
  have hr := triangle_subset_edges G A.contact (by simp [tri] : s(α,u) ∈ _)
  have hav := triangle_subset_edges G hu (by simp [tri] : s(a,v) ∈ _)
  obtain ⟨hvc,hvd⟩ := h.spoke_tip hmem A.red hr hz hav ha
  refine spoke_table h hs hmem hk ?_ hh ha hav hr hz A.red
  unfold Off at h₁' h₂' h₃'
  simp
  grind only

end Tuza.Adjacent
