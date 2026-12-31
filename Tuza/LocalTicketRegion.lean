import Tuza.LocalClaimBills

/-! # All vertex tests of a flat ticket lie on triangles sharing the single's edges

A conditional request tests the tip of a probe. The exception in class G
tests the third vertex of the single and one more tip on its long edge.
This locates every test without counting how often a vertex is used. -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Edges V} {e f k : Sym2 V} {a b x y w : V} {t : Bool} {c d : V → Bool}

def contactVertices (G : SimpleGraph V) (S : Edges V) := univ.filter fun v =>
  ∃ T ∈ triangles G, (∃ e ∈ S, e ∈ T) ∧ ∃ f ∈ T, v ∈ f.toFinset

theorem tip_vertices (ht : tri a b x ∈ triangles G) (he : e ∈ S) (hf : e ∈ tri a b x) :
    a ∈ contactVertices G S ∧ b ∈ contactVertices G S ∧ x ∈ contactVertices G S := by
  have h (v : V) (f : Sym2 V) (hu : f ∈ tri a b x) (hv : v ∈ f.toFinset) :
      v ∈ contactVertices G S :=
    mem_filter.mpr ⟨mem_univ _,_,ht,⟨_,he,hf⟩,_,hu,hv⟩
  exact ⟨h a s(a,b) (by simp [tri]) (by simp),h b s(a,b) (by simp [tri]) (by simp),
    h x s(b,x) (by simp [tri]) (by simp)⟩

theorem Incidence.same_marks (I : C.Incidence S T e k)
    (hc : ∀ v ∈ contactVertices G S, c v = d v) (K : C.BlockKit) (σ : C.B → Fin 3) :
    K.secured true σ c T ↔ K.secured true σ d T := by
  apply K.same_secured
  intro r hr
  have h (v : V) (hv : v ∈ r.toFinset) : c v = d v :=
    hc _ (mem_filter.mpr ⟨mem_univ _,_,I.1,⟨_,I.2.2.1,I.demand_mem⟩,_,hr,hv⟩)
  clear hr
  induction r using Sym2.ind with
  | h u v => simp [h u (by simp),h v (by simp)]

variable (hv : IsFeasible (triangles G) F)
include hv

theorem TicketProbe.tip_contact (P : C.TicketProbe b x a y t) (he : s(b,a) ∈ S) :
    y ∈ contactVertices G S := by
  have h : tri b a y ∈ triangles G := by
    have hba := P.single.adj hv
    cases P.kind with
    | first H A _ => exact triangle_mem G hba A.adj (H.adj hv).symm
    | second H A _ => exact triangle_mem G hba (H.adj hv) A.adj.symm
    | shared _ hs _ => exact (hv.valid _ hs).subset (mem_singleton_self _)
  exact (tip_vertices h he (by simp [tri])).2.2

theorem Nomination.late_contact (N : C.Nomination) (hs : {S} ∈ F) (he : N.demand ∈ S)
    (hl : N.role = .late) :
    N.y ∈ contactVertices G S ∧ N.w ∈ contactVertices G S := by
  have H := N.late hl
  have hS := N.owner hv hs he H.singleGroup (e := N.demand)
    (by simp [demand,tri]) N.mem_demand
  have ht : tri N.a N.y N.w ∈ triangles G := by
    have hadj := H.xy.adj hv
    have hex := H.extra
    generalize N.flag = t at hex
    cases hex with
    | first B A _ => exact triangle_mem G hadj A (B.adj hv).symm
    | second B A _ => exact triangle_mem G hadj (B.adj hv) A.symm
  exact (tip_vertices ht (S := S) (e := s(N.a,N.y))
    (by rw [hS]; simp [tri]) (by simp [tri])).2

theorem Nomination.required_contact (N : C.Nomination) (hs : {S} ∈ F) (he : N.demand ∈ S)
    (hc : ∀ v ∈ contactVertices G S, c v = d v) :
    N.required true c ↔ N.required true d := by
  have ht : tri N.b N.x N.a ∈ triangles G := N.triangle hv
  obtain ⟨hb,hx,ha⟩ := tip_vertices ht he N.mem_demand
  have hy (h : N.role.conditional) : c N.y = d N.y :=
    hc _ ((N.probe h).tip_contact hv he)
  have hact : N.active c ↔ N.active d := by
    simp only [active,Simultaneous,demand,base,Cut.same_mk,hc _ hb,hc _ hx,hc _ ha]
  unfold required
  rw [hact]
  cases h : N.role with
  | both | heads =>
    have hu := hy (by simp [TicketRole.conditional,h])
    simp only [spin,hu,hc _ hb]
  | late =>
    obtain ⟨hy,hw⟩ := N.late_contact hv hs he h
    simp only [lateException,spin,hc _ hy,hc _ hw,hc _ hx,hc _ hb]
  | light | prime => rfl

theorem TicketSite.due_contact (R : C.TicketSite S)
    (hc : ∀ v ∈ contactVertices G S, c v = d v) : R.Due T true c ↔ R.Due T true d :=
  exists_congr fun j => and_congr_right fun _ =>
    (R.request j).required_contact hv R.single (R.demand j) hc

end
end Tuza.ColorPlan

