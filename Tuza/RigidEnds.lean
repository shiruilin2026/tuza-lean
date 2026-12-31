import Tuza.AlphaAway
import Tuza.RigidTable

/-! # The source of an ordinary choice when its tip is on the input -/
namespace Tuza.Adjacent.Side
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {x y z r d α β p q m n : V}
    {b i j : PageGroup (Sym2 V)} {e : Sym2 V}

theorem rigid_source (h : IsOptimal (triangles G) F) (hs : {tri x y z} ∈ F)
    (A : Side G F (tri x y z) b j β α r e)
    (hx : s(β,α) = s(x,z)) (hi : i ∈ books F)
    (hxd : s(x,d) ∈ support i) (hn : s(x,d) ∉ core F) (hd : d ∈ e) :
    β = x ∧ b = i := by
  have hb := (mem_filter.mp A.source).1
  have hb2 := (mem_filter.mp A.source).2
  have hi' := (mem_filter.mp hi).1
  have hv := h.feasible.valid _ hb
  have hβ := hv.base_to_tip hb2 A.base A.closing (by simp : β ∈ s(β,r)) hd
  rw [Sym2.eq_iff] at hx
  rcases hx with ⟨rfl,_⟩|⟨_,rfl⟩
  · exact ⟨rfl,h.feasible.owner hb hi' hβ.2 hxd⟩
  have hiB : i ≠ b := by
    intro heq
    subst i
    have hx : OnGroup b α := ⟨_,hxd,by simp⟩
    induction e using Sym2.ind with | h l m =>
    rw [hv.source_at hb2 A.base A.closing,on_pair] at hx
    have hh := tri_distinct A.contact
    have h₁ := A.input_away h.feasible hs (by simp : l ∈ s(l,m))
    have h₂ := A.input_away h.feasible hs (by simp : m ∈ s(l,m))
    have hα : OnGroup {tri α y z} α := ⟨s(α,y),by simp [tri],by simp⟩
    grind only
  have hrd := hv.base_to_tip hb2 A.base A.closing (by simp : r ∈ s(β,r)) hd
  have hrd' : s(r,d) ∉ fixedEdges b := by
    intro hm
    have hc := hv.fixed_card (triangles_triple G)
    rw [ite_eq_left hb2] at hc
    have heq := card_le_one.mp (show (fixedEdges b).card ≤ 1 by omega) _ A.base _ hm
    rw [Sym2.eq_iff] at heq
    have := tri_distinct A.contact
    grind only
  have ht : tri α d r ∈ triangles G := triangle_mem G
    (h.feasible.support_edge hi' hxd) (show G.Adj r d from h.feasible.support_edge hb hrd.2).symm
    (show G.Adj α r from triangle_subset_edges G A.contact (by simp [tri] : s(α,r) ∈ _)).symm
  rw [tri_edges,Sym2.eq_swap (a := d) (b := r)] at ht
  exact False.elim (A.red (h.spokes_close (triangles_triple G) ht hi' hb hiB hxd hrd.2
    (fun hh => hn (mem_biUnion.mpr ⟨i,hi',hh⟩)) hrd'))

theorem rigid_frame (h : IsOptimal (triangles G) F) (hs : {tri x y z} ∈ F)
    (A : Side G F (tri x y z) b (pairBook p m q n) β α r s(p,q))
    (hx : s(β,α) = s(x,z)) (hk : pairBook p m q n ∈ books F)
    (hyd : s(y,d) ∈ support (pairBook p m q n)) (hR : tri x y d ∈ triangles G)
    (hreq : s(y,d) = s(p,n) ∨ s(y,d) = s(m,n)) :
    d = p ∨ ([x,y,z,d,r,p,q].Nodup ∧ (y = m ∧ d = n ∨ y = n ∧ d = m)) := by
  have hα := A.alpha_away h hs hk
  obtain ⟨hβ,hr⟩ := A.target_away h.feasible hk
  have hdk : OnGroup (pairBook p m q n) d := ⟨_,hyd,by simp⟩
  have hdβ : d ≠ β := fun he => hβ (he ▸ hdk)
  have hdα : d ≠ α := fun he => hα (he ▸ hdk)
  have hdr : d ≠ r := fun he => hr (he ▸ hdk)
  have hp := off (A.input_away h.feasible hs (by simp : p ∈ s(p,q)))
  have hq := off (A.input_away h.feasible hs (by simp : q ∈ s(p,q)))
  have hro := off (A.off_single h.feasible hs)
  have hr' := away hr
  have hc := corners h.feasible hk
  have ht := tri_distinct ((h.feasible.valid _ hs).subset (mem_singleton_self _))
  have hu := tri_distinct hR
  unfold Off at hp hq hro
  unfold Away at hr'
  simp only [Sym2.eq_iff] at hx hreq
  by_cases hd : d = p
  · exact .inl hd
  right
  constructor
  · simp
    grind only
  · grind only

theorem rigid_tip (h : IsOptimal (triangles G) F) (hs : {tri x y z} ∈ F)
    (A : Side G F (tri x y z) b (pairBook p m q n) β α r s(p,q))
    (hx : s(β,α) = s(x,z)) (hk : pairBook p m q n ∈ books F)
    (hyd : s(y,d) ∈ support (pairBook p m q n)) (hR : tri x y d ∈ triangles G)
    (hreq : s(y,d) = s(p,n) ∨ s(y,d) = s(m,n))
    (hn : s(x,d) ∉ core F) : d = p := by
  rcases A.rigid_frame h hs hx hk hyd hR hreq with he|⟨hdis,hcase⟩
  · exact he
  have hb := (mem_filter.mp A.source).1
  have hb2 := (mem_filter.mp A.source).2
  have hsrc : pairBook β r p q ∈ books F := by
    rw [pairBook,← (h.feasible.valid _ hb).source_at hb2 A.base A.closing]
    exact A.source
  have he := triangle_subset_edges G hR (by simp [tri_edges] : s(x,d) ∈ _)
  have hr := triangle_subset_edges G A.contact (by simp [tri] : s(α,r) ∈ _)
  have hred := A.red
  rw [show pairBook p m q n = pairBook p m n q from pair_comm _ _] at hk
  exfalso
  rw [Sym2.eq_iff] at hx
  rcases hx with ⟨hβ,hα⟩|⟨hβ,hα⟩ <;> subst β <;> subst α
  · rcases hcase with ⟨hm,hn'⟩|⟨hn',hm⟩ <;> subst m <;> subst n
    · exact RigidTable.x_py h hs hdis hsrc hk he hr hn hred
    · exact RigidTable.x_pd h hs hdis hsrc hk he hr hn hred
  · rcases hcase with ⟨hm,hn'⟩|⟨hn',hm⟩ <;> subst m <;> subst n
    · exact RigidTable.z_py h hs hdis hsrc hk he hr hn hred
    · exact RigidTable.z_pd h hs hdis hsrc hk he hr hn hred

end Tuza.Adjacent.Side
