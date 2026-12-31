import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The finite covering and packing programs in §12

The entries of M may be arbitrary nonnegative reals. Each row has a
positive entry. The objective coefficients a and the demands b are positive.
We use the paper's closed cone and separate a point strictly below the
minimum by the finite-dimensional separation theorem.
-/

namespace Tuza.Credits.MatrixLP
open Finset
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J]

def value (a x : J → ℝ) : ℝ := ∑ j, a j * x j

omit [Fintype I] in
def Primal (M : I → J → ℝ) (b : I → ℝ) (x : J → ℝ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ ∀ i, b i ≤ value (M i) x

omit [Fintype J] in
def Dual (M : I → J → ℝ) (a : J → ℝ) (z : I → ℝ) : Prop :=
  (∀ i, 0 ≤ z i) ∧ ∀ j, value (fun i => M i j) z ≤ a j

private theorem continuous_value (a : J → ℝ) : Continuous (value a) :=
  continuous_finsetSum univ fun _ _ => continuous_const.mul (continuous_apply _)

private theorem value_scale (a x : J → ℝ) (t : ℝ) :
    value a (t • x) = t * value a x := by
  simp only [value, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

private theorem value_add (a x y : J → ℝ) :
    value a (x + y) = value a x + value a y := by
  simp only [value, Pi.add_apply, mul_add, sum_add_distrib]

private theorem term_le {a x : J → ℝ} (ha : ∀ j, 0 ≤ a j) (hx : ∀ j, 0 ≤ x j)
    (j : J) : a j * x j ≤ value a x :=
  single_le_sum (f := fun k => a k * x k) (fun k _ => mul_nonneg (ha k) (hx k)) (mem_univ j)

/-- The inequality for every feasible pair in §12. -/
theorem weak_duality {M : I → J → ℝ} {a x : J → ℝ} {b z : I → ℝ}
    (hx : Primal M b x) (hz : Dual M a z) : value b z ≤ value a x := by
  calc
    _ ≤ ∑ i, value (M i) x * z i :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hx.2 i) (hz.1 i)
    _ = ∑ j, value (fun i => M i j) z * x j := by
      simp only [value, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
    _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hz.2 j) (hx.1 j)

variable (M : I → J → ℝ) (a : J → ℝ) (b : I → ℝ)
    (hm : ∀ i j, 0 ≤ M i j) (hr : ∀ i, ∃ j, 0 < M i j)
    (ha : ∀ j, 0 < a j) (hb : ∀ i, 0 < b i)

include ha in
private theorem bounded {x : J → ℝ} {B : ℝ} (hx : ∀ j, 0 ≤ x j) (h : value a x ≤ B) :
    x ∈ Set.Icc 0 (fun j => B / a j) := by
  refine ⟨hx, fun j => (le_div_iff₀ (ha j)).2 ?_⟩
  rw [mul_comm]
  exact (term_le (fun k => (ha k).le) hx j).trans h

include hm hr hb in
private theorem feasible : ∃ x, Primal M b x := by
  choose k hk using hr
  let c := ∑ i, b i / M i (k i)
  have h : ∀ i ∈ univ, 0 ≤ b i / M i (k i) := fun i _ => (div_pos (hb i) (hk i)).le
  have hc : 0 ≤ c := sum_nonneg h
  refine ⟨fun _ => c, fun _ => hc, fun i => ?_⟩
  have hi : b i / M i (k i) ≤ c := single_le_sum h (mem_univ i)
  exact ((div_le_iff₀' (hk i)).mp hi).trans
    (term_le (hm i) (x := fun _ => c) (fun _ => hc) (k i))

include hm hr ha hb in
private theorem min_primal : ∃ x, Primal M b x ∧ ∀ y, Primal M b y → value a x ≤ value a y := by
  obtain ⟨x₀,h₀⟩ := feasible M b hm hr hb
  let K : Set (J → ℝ) := Set.Icc 0 (fun j => value a x₀ / a j) ∩
    {x | ∀ i, b i ≤ value (M i) x}
  have hk : IsCompact K := by
    apply isCompact_Icc.inter_right
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_value (M i))
  have hmem : x₀ ∈ K := ⟨bounded a ha h₀.1 le_rfl, h₀.2⟩
  obtain ⟨x,hx,hmin⟩ := hk.exists_isMinOn ⟨x₀,hmem⟩ (continuous_value a).continuousOn
  refine ⟨x,⟨hx.1.1,hx.2⟩,fun y hy => ?_⟩
  rcases le_total (value a y) (value a x₀) with hle|hle
  · exact hmin (show y ∈ K from ⟨bounded a ha hy.1 hle,hy.2⟩)
  exact (hmin hmem).trans hle

omit [Fintype J] in
include hm hr ha in
private theorem max_dual : ∃ z, Dual M a z ∧ ∀ u, Dual M a u → value b u ≤ value b z := by
  choose k hk using hr
  let K : Set (I → ℝ) := Set.Icc 0 (fun i => a (k i) / M i (k i)) ∩
    {z | ∀ j, value (fun i => M i j) z ≤ a j}
  have hk' : IsCompact K := by
    apply isCompact_Icc.inter_right
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j =>
      isClosed_le (continuous_value (fun i => M i j)) continuous_const
  have hmem (z) (hz : Dual M a z) : z ∈ K := by
    refine ⟨⟨hz.1,fun i => (le_div_iff₀' (hk i)).mpr ?_⟩, hz.2⟩
    exact (term_le (fun u => hm u (k i)) hz.1 i).trans (hz.2 (k i))
  have h₀ : Dual M a 0 := ⟨fun _ => le_rfl, fun j => by simpa [value] using (ha j).le⟩
  obtain ⟨z,hz,hmax⟩ := hk'.exists_isMaxOn ⟨0,hmem 0 h₀⟩ (continuous_value b).continuousOn
  exact ⟨z, ⟨hz.1.1,hz.2⟩, fun u hu => hmax (hmem u hu)⟩

private abbrev Space (I : Type*) := (I → ℝ) × ℝ

/-- The inequalities encode the two nonnegative slack variables v and r
in the cone of pairs (Mx − v, aᵀx + r). -/
private def cone : Set (Space I) :=
  {p | ∃ x, Primal M p.1 x ∧ value a x ≤ p.2}

omit [Fintype I] in
private theorem scale_cone {p : Space I} (hp : p ∈ cone M a) {t : ℝ} (ht : 0 ≤ t) :
    t • p ∈ cone M a := by
  obtain ⟨x,hx,hc⟩ := hp
  refine ⟨t • x, ⟨fun j => mul_nonneg ht (hx.1 j), fun i => ?_⟩, ?_⟩
  · rw [value_scale]
    exact mul_le_mul_of_nonneg_left (hx.2 i) ht
  rw [value_scale]
  exact mul_le_mul_of_nonneg_left hc ht

omit [Fintype I] in
private theorem convex_cone : Convex ℝ (cone M a) := by
  intro p hp q hq t u ht hu _
  obtain ⟨x,hx,hc⟩ := scale_cone M a hp ht
  obtain ⟨y,hy,hd⟩ := scale_cone M a hq hu
  refine ⟨x+y,⟨fun j => add_nonneg (hx.1 j) (hy.1 j),fun i => ?_⟩,?_⟩
  · rw [value_add]
    exact add_le_add (hx.2 i) (hy.2 i)
  rw [value_add]
  exact add_le_add hc hd

/- Near p it suffices to bound the last coordinate by p.2 + 1.
The possible x then lie in a compact box, so the projection is closed. -/
omit [Fintype I] in
include ha in
private theorem closed_cone : IsClosed (cone M a) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro p hp
  let B := p.2 + 1
  let K : Set (J → ℝ) := Set.Icc 0 (fun j => B / a j)
  let : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let S : Set (Space I × K) :=
    {q | (∀ i, q.1.1 i ≤ value (M i) q.2.val) ∧ value a q.2.val ≤ q.1.2}
  have hs : IsClosed S := by
    unfold S
    rw [Set.ofPred_and, Set.ofPred_forall]
    have hx : Continuous (fun q : Space I × K => q.2.val) :=
      continuous_subtype_val.comp continuous_snd
    exact (isClosed_iInter fun i => isClosed_le
      ((continuous_apply i).comp (continuous_fst.comp continuous_fst))
      ((continuous_value (M i)).comp hx)).inter
        (isClosed_le ((continuous_value a).comp hx) (continuous_snd.comp continuous_fst))
  have hc : IsClosed (Prod.fst '' S) := isClosedMap_fst_of_compactSpace _ hs
  refine ⟨(Prod.fst '' S)ᶜ ∩ {q | q.2 < B}, ?_,
    hc.isOpen_compl.inter (isOpen_lt continuous_snd continuous_const), ?_⟩
  · rintro q ⟨hn,hq⟩ ⟨x,hx,hc⟩
    exact hn ⟨(q,⟨x,bounded a ha hx.1 (hc.trans hq.le)⟩),⟨hx.2,hc⟩,rfl⟩
  refine ⟨?_,lt_add_one p.2⟩
  rintro ⟨⟨q,x⟩,⟨hx,hc⟩,he⟩
  apply hp
  rw [← he]
  exact ⟨x.val,⟨x.property.1,hx⟩,hc⟩

private def axis [DecidableEq I] (i : I) : Space I :=
  (fun k => if k = i then 1 else 0, 0)

private theorem coordinates [DecidableEq I] (f : StrongDual ℝ (Space I))
    (u : I → ℝ) (t : ℝ) :
    f (u,t) = (∑ i, u i * f (axis i)) + t * f (0,1) := by
  have he : (u,t) = (∑ i, u i • axis i) + t • ((0,1) : Space I) := by
    apply Prod.ext
    · funext i
      simp [Prod.fst_sum, axis, Finset.sum_apply]
    · simp [Prod.snd_sum, axis]
  rw [he, map_add, map_sum]
  simp only [map_smul, smul_eq_mul]

omit [Fintype I] in
include ha in
private theorem separation {p : Space I} (hout : p ∉ cone M a) :
    ∃ f : StrongDual ℝ (Space I), 0 < f p ∧ ∀ d ∈ cone M a, f d ≤ 0 := by
  obtain ⟨f,u,hu,hp⟩ := geometric_hahn_banach_closed_point (convex_cone M a)
    (closed_cone M a ha) hout
  have hz : (0 : Space I) ∈ cone M a := by
    refine ⟨0,⟨fun _ => le_rfl,fun _ => ?_⟩,?_⟩ <;> simp [value]
  have hpos : 0 < u := by simpa using hu 0 hz
  refine ⟨f,hpos.trans hp,fun d hd => ?_⟩
  by_contra! hfd
  have hh := hu _ (scale_cone M a hd (div_pos hpos hfd).le)
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfd.ne'] at hh
  exact hh.false

include ha in
/-- At any proposed cost below the primal optimum, the separation
functional yields a feasible dual vector beating that cost. -/
private theorem improve {x : J → ℝ} (hx : Primal M b x) {c : ℝ}
    (lower : ∀ y, Primal M b y → c < value a y) :
    ∃ z, Dual M a z ∧ c < value b z := by
  classical
  have hout : (b,c) ∉ cone M a := by
    rintro ⟨y,hy,hc⟩
    exact (lower y hy).not_ge hc
  obtain ⟨f,hc,hf⟩ := separation M a ha hout
  let q := -f (0,1)
  have hq : 0 < q := by
    have hv := hf (b,value a x) ⟨x,hx,le_rfl⟩
    rw [coordinates] at hc hv
    apply neg_pos.mpr
    by_contra! hn
    linarith only [hc,hv,mul_le_mul_of_nonneg_right (lower x hx).le hn]
  let z (i : I) := f (axis i) / q
  have hz (i : I) : z i * q = f (axis i) := div_mul_cancel₀ _ hq.ne'
  have he (u : I → ℝ) (t : ℝ) : f (u,t) = (value u z - t) * q := by
    rw [coordinates, sub_mul, value, sum_mul]
    simp_rw [mul_assoc, hz]
    unfold q
    ring
  refine ⟨z, ⟨fun i => ?_, fun j => ?_⟩, ?_⟩
  · have h : f (-axis i) ≤ 0 := by
      apply hf
      refine ⟨0,⟨fun _ => le_rfl,fun k => ?_⟩,?_⟩
      · by_cases hki : k = i <;> simp [axis, hki, value]
      · simp [value, axis]
    rw [map_neg, neg_nonpos] at h
    exact div_nonneg h hq.le
  · have h : f (fun i => M i j, a j) ≤ 0 := by
      apply hf
      refine ⟨fun k => if j = k then 1 else 0,⟨fun k => ?_,fun i => ?_⟩,?_⟩
      · by_cases h : j = k <;> simp [h]
      · simp [value]
      · simp [value]
    rw [he] at h
    exact sub_nonpos.mp (le_of_mul_le_mul_right (by rwa [zero_mul]) hq)
  rw [he] at hc
  exact sub_pos.mp (lt_of_mul_lt_mul_right (by rwa [zero_mul]) hq.le)

include hm hr ha hb in
/-- §12, lines 1849–1887. Both optima are attained, and their values agree.
Here `Primal` means x ≥ 0 and Mx ≥ b, and `Dual` means z ≥ 0 and Mᵀz ≤ a.
Choosing the dual maximum as the proposed cost in the separation step
avoids a limiting argument. -/
theorem duality :
    ∃ (x : J → ℝ) (z : I → ℝ), Primal M b x ∧ Dual M a z ∧
      value a x = value b z ∧
      (∀ y, Primal M b y → value a x ≤ value a y) ∧
      (∀ u, Dual M a u → value b u ≤ value b z) := by
  obtain ⟨x,hx,hmin⟩ := min_primal M a b hm hr ha hb
  obtain ⟨z,hz,hmax⟩ := max_dual M a b hm hr ha
  refine ⟨x,z,hx,hz,le_antisymm ?_ (weak_duality hx hz),hmin,hmax⟩
  by_contra! hlt
  obtain ⟨u,hu,hle⟩ := improve M a b ha hx (fun y hy => hlt.trans_le (hmin y hy))
  exact hle.not_ge (hmax u hu)

end
end Tuza.Credits.MatrixLP
