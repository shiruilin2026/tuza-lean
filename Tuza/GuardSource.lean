import Tuza.GuardExchanges
import Tuza.Paired
import Tuza.Adjacent

/-! # A source through y cannot have tip x (Lemma 6.4) -/
namespace Tuza.IsOptimal
open Finset Sym2 Adjacent
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {K I J : PageGroup (Sym2 V)}
    {u v x w y r b a c t k p q p' q' : V} {d e : Sym2 V}

private theorem guard_inputs (h : IsOptimal (triangles G) F) (hk : K ∈ books F)
    (hd : d ∉ core F) (he : e ∉ core F)
    (hpages : ∀ p ∈ K, d ∈ p ∨ e ∈ p) (hap : Apart d e) :
    ∃ a t c k, K = pairBook a t c k ∧ d = s(a,c) ∧ e = s(t,k) := by
  obtain ⟨hi,hc⟩ := mem_filter.mp hk
  obtain ⟨a,t,c,k,rfl,rfl,hk'⟩ := (h.feasible.valid _ hi).two_requests hc
    (fun hm => hd (mem_biUnion.mpr ⟨_,hi,hm⟩)) (fun hm => he (mem_biUnion.mpr ⟨_,hi,hm⟩)) hpages
  exact ⟨a,t,c,k,rfl,rfl,hk'.resolve_left (fun eq => hap a (by simp) (by simp [eq]))⟩

private theorem guard_distinct (h : IsOptimal (triangles G) F)
    (hs : {tri u v x} ∈ F) (ht : {tri u w y} ∈ F)
    (hW : tri u v w ∈ triangles G) (hk : pairBook a t c k ∈ books F)
    (A : Side G F (tri u w y) I (pairBook a t c k) p q r s(a,c))
    (B : Side G F (tri u w y) J (pairBook a t c k) p' q' b s(t,k))
    (hvd : v ∉ s(a,c)) (hve : v ∉ s(t,k)) (hv₁ : v ≠ r) (hv₂ : v ≠ b) (hrb : r ≠ b)
    (hne : tri u v x ≠ tri u w y) :
    [u,v,w,y,r,b,a,c,t,k].Nodup := by
  have hT := tri_distinct ((h.feasible.valid _ ht).subset (mem_singleton_self _))
  have hw := tri_distinct hW
  have hvy : v ≠ y := by
    rintro rfl
    exact disjoint_left.mp (h.feasible.disjoint hs ht (by simpa using hne))
      (by simp [tri] : s(u,v) ∈ support {tri u v x}) (by simpa using tip_edge u w v)
  have h₁ := off (A.input_away h.feasible ht (by simp : a ∈ _))
  have h₂ := off (A.input_away h.feasible ht (by simp : c ∈ _))
  have h₃ := off (B.input_away h.feasible ht (by simp : t ∈ _))
  have h₄ := off (B.input_away h.feasible ht (by simp : k ∈ _))
  have h₅ := off (A.off_single h.feasible ht)
  have h₆ := off (B.off_single h.feasible ht)
  have h₇ := away (A.target_away h.feasible hk).2
  have h₈ := away (B.target_away h.feasible hk).2
  have h₉ := corners h.feasible hk
  simp only [Sym2.mem_iff] at hvd hve
  simp only [Off,Away] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil]
  grind only

theorem guard_x_y_first (h : IsOptimal (triangles G) F)
    (hs : {tri u v x} ∈ F) (ht : {tri u w y} ∈ F)
    (hW : tri u v w ∈ triangles G) (hwr : s(v,w) ∉ occupied F) (hk : K ∈ books F)
    (A : Side G F (tri u w y) I K y u r d)
    (B : Side G F (tri u w y) J K w y b e)
    (hd : d ∉ core F) (he : e ∉ core F) (hpages : ∀ p ∈ K, d ∈ p ∨ e ∈ p)
    (hap : Apart d e) (hx : x ∈ d) (hvd : v ∉ d) (hve : v ∉ e)
    (hv₁ : v ≠ r) (hv₂ : v ≠ b) (hrb : r ≠ b) (hne : tri u v x ≠ tri u w y) : False := by
  obtain ⟨a,t,c,k,rfl,rfl,rfl⟩ := h.guard_inputs hk hd he hpages hap
  have hn := h.guard_distinct hs ht hW hk A B hvd hve hv₁ hv₂ hrb hne
  have hi := A.source_shape h.feasible
  have hj := B.source_shape h.feasible
  have hw := And.intro (triangle_subset_edges G hW (by simp [tri] : s(v,w) ∈ _)) hwr
  have hr := And.intro (triangle_subset_edges G A.contact (by simp [tri] : s(u,r) ∈ _)) A.red
  have hb := And.intro (triangle_subset_edges G B.contact (by simp [tri] : s(y,b) ∈ _)) B.red
  have hp : tri a c t ∈ pairBook a t c k := by
    rw [tri_swap,tri_rotate]
    simp [pairBook]
  simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at hn
  rcases Sym2.mem_iff.mp hx with rfl|rfl
  · apply h.guard_yr hs ht hi hj (mem_filter.mp hk).1 hp B.target hw hr hb
    simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil]
    grind only
  · rw [pairBook,pair_comm] at hi
    rw [tri_swap] at hp
    apply h.guard_yr hs ht hi hj (mem_filter.mp hk).1 hp B.target hw hr hb
    simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil]
    grind only

theorem guard_x_y_second (h : IsOptimal (triangles G) F)
    (hs : {tri u v x} ∈ F) (ht : {tri u w y} ∈ F)
    (hW : tri u v w ∈ triangles G) (hwr : s(v,w) ∉ occupied F) (hk : K ∈ books F)
    (A : Side G F (tri u w y) I K u y r d)
    (B : Side G F (tri u w y) J K y w b e)
    (hd : d ∉ core F) (he : e ∉ core F) (hpages : ∀ p ∈ K, d ∈ p ∨ e ∈ p)
    (hap : Apart d e) (hx : x ∈ e) (hvd : v ∉ d) (hve : v ∉ e)
    (hv₁ : v ≠ r) (hv₂ : v ≠ b) (hrb : r ≠ b) (hne : tri u v x ≠ tri u w y) : False := by
  obtain ⟨a,t,c,k,rfl,rfl,rfl⟩ := h.guard_inputs hk hd he hpages hap
  have hn := h.guard_distinct hs ht hW hk A B hvd hve hv₁ hv₂ hrb hne
  have hi := A.source_shape h.feasible
  have hj := B.source_shape h.feasible
  have hw := And.intro (triangle_subset_edges G hW (by simp [tri] : s(v,w) ∈ _)) hwr
  have hr := And.intro (triangle_subset_edges G A.contact (by simp [tri] : s(y,r) ∈ _)) A.red
  have hb := And.intro (triangle_subset_edges G B.contact (by simp [tri] : s(w,b) ∈ _)) B.red
  simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at hn
  rcases Sym2.mem_iff.mp hx with rfl|rfl
  · apply h.guard_ax hs ht hi hj (mem_filter.mp hk).1 hw hr hb
    simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil]
    grind only
  · rw [pairBook,pair_comm] at hj
    apply h.guard_at hs ht hi hj (mem_filter.mp hk).1 hw hr hb
    simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil]
    grind only

end Tuza.IsOptimal
