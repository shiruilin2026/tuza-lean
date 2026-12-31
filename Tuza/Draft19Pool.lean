import Tuza.Draft19Row

/-! ## Each D′ request pays one G/Z site at most

The transfer matrix is indexed by actual triangles, so two independent
representations of one contact cannot create an additional allowance.
The red of a triangle identifies the only possible receiving site. -/
namespace Tuza.ColorPlan.Draft19
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Edges V} {e f g k r : Sym2 V}

namespace Front
variable (A : Front C S r) (D : Finset (Edges V))

def invoice (T : Edges V) : ℚ :=
  (if T = A.firstT then firstCharge A.solo (A.x D) (A.y D) else 0) +
  (if T = A.secondT then secondCharge A.solo (A.x D) (A.y D) else 0)

theorem invoice_bound (h : IsOptimal (triangles G) F) (T : Edges V) :
    0 ≤ A.invoice D T ∧ A.invoice D T ≤ 43/4 := by
  obtain ⟨ha,hb,hc,hd,_⟩ := charges A.solo (A.x D) (A.y D)
  by_cases ht : T = A.firstT
  · simp [invoice,ht,A.different h,ha,hb]
  by_cases hu : T = A.secondT
  · simp only [invoice,ite_eq_right ht,ite_eq_left hu,zero_add,hc,hd,and_self]
  norm_num [invoice,ht,hu]

theorem invoice_ne_zero (hn : A.invoice D T ≠ 0) : A.requested T := by
  by_contra! hu
  have H := not_or.mp (show ¬(T = A.firstT ∨ T = A.secondT) from hu)
  exact hn (by simp [invoice,H.1,H.2])

theorem invoice_sum : (∑ T ∈ D, A.invoice D T) = A.credit D := by
  obtain ⟨_,_,_,_,hx,hy⟩ := charges A.solo (A.x D) (A.y D)
  unfold invoice
  rw [sum_add_distrib,sum_ite_eq',sum_ite_eq']
  unfold credit
  congr 1
  · split
    · rfl
    rename_i hh
    exact (hx (by simp [x,hh])).symm
  split
  · rfl
  rename_i hh
  exact (hy (by simp [y,hh])).symm

end Front

variable {E : Finset (Edges V)} {red : Edges V → Sym2 V}
    (A : ∀ i : E, Front C i.val (red i.val)) (D : Finset (Edges V))
    (N M : E → Tuza.Requests.Neighbor)

def dueFrom (T : Edges V) : ℚ := ∑ i, (A i).invoice D T

theorem cancel_received : (∑ i, (A i).credit D) = ∑ T ∈ D, dueFrom A D T := by
  simp_rw [←Front.invoice_sum]
  exact sum_comm

theorem unique_site (hr : Set.InjOn red ↑E) (i j : E)
    (hi : (A i).requested T) (hj : (A j).requested T) : i = j :=
  Subtype.ext (hr i.property j.property
    (singleton_injective (((A i).outside hi).symm.trans ((A j).outside hj))))

theorem no_double_charge (h : IsOptimal (triangles G) F) (hr : Set.InjOn red ↑E) (T : Edges V) :
    0 ≤ dueFrom A D T ∧ dueFrom A D T ≤ 43/4 := by
  by_cases ha : ∃ i, (A i).requested T
  · obtain ⟨i,hi⟩ := ha
    unfold dueFrom
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · exact (A i).invoice_bound D h T
    intro j _ hn
    exact by_contra fun hh => hn (unique_site A hr j i ((A j).invoice_ne_zero D hh) hi)
  push Not at ha
  have hs : dueFrom A D T = 0 :=
    sum_eq_zero fun i _ => by_contra fun hh => ha i ((A i).invoice_ne_zero D hh)
  norm_num [hs]

def outgoing : ℚ := ∑ i, (A i).debit D (N i) (M i)

abbrev Draw19 (E : Finset (Edges V)) := Draw (E × Bool)

def uncovered (i : E) (b : Bool) (s : Draw19 E) (T : Edges V) :=
  (A i).residual D (N i) (M i) (i,false) (i,true) b s T

theorem origin {b : Bool} {s : Draw19 E} {i : E} (hr : uncovered A D N M i b s T) :
    T ∉ D ∧ ∃ U d p, C.PriorityJoin i.val U d p (red i.val) ∧ T = {d,p,red i.val} :=
  (A i).residual_info D (N i) (M i) hr

/-- The long tickets and the complement of each prescribed permission
are the only duties left outside the pooled purchases. -/
theorem pool (h : IsOptimal (triangles G) F) :
    ∃ (Y : Draw19 E → C.MarkBuy) (u : Draw19 E → C.MarkTally),
      (∀ s, C.MarkBound (Y s) (u s) 8 (2 * E.card)) ∧
      (𝔼 s, C.tallyWeight (u s)) + (∑ i, (A i).ticket.fee : ℚ) + outgoing A D N M ≤
        86 * E.card + ((∑ T ∈ D, dueFrom A D T : ℚ) : ℝ) ∧
      ∀ s (K : C.BlockKit) b σ c T, ¬K.secured b σ c T → Disjoint T (Y s b σ c) →
        ∀ i : E, ((A i).requested T → T ∉ D) ∧
        ∀ p q, C.Incidence i.val T p q →
          (A i).ticket.Due T b c ∨ uncovered A D N M i b s T := by
  choose W v hl hp hc using fun i : E => (A i).row D (N i) (M i) h (i,false) (i,true)
  refine ⟨fun s => MarkBuy.pack fun i => W i s,fun s b σ c => ∑ i, v i s b σ c,?_,?_,?_⟩
  · intro s
    simpa only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_comm] using
      (MarkBound.pack (Y := fun i => W i s) (u := fun i => v i s) (fun i => hl i s))
  · have hh := sum_le_sum (s := univ) fun i _ => hp i
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe] at hh
    rw [←cancel_received A D]
    simp only [C.tally_sum,expect_sum_comm,outgoing,Rat.cast_sum]
    rw [mul_comm (86 : ℝ)]
    exact hh
  intro s K b σ c T hn hd i
  exact hc i s K b σ c T hn (hd.mono_right
    (subset_biUnion_of_mem (fun i => W i s b σ c) (mem_univ i)))

end
end Tuza.ColorPlan.Draft19
