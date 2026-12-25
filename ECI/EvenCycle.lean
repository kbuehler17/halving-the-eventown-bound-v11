import ECI.CosetAvg

/-! # A permutation with an even cycle has `det (1 + u) = 0` -/

open Matrix BigOperators Finset Equiv Function

set_option linter.unusedSectionVars false

namespace ECI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma det_one_add_pm_eq_zero_of_even_period (u : Perm ι) (x : ι) (hx : Even (minimalPeriod u x)) :
    det (1 + pm u) = 0 := by
  set L := minimalPeriod u x with hL
  have hLpos : 0 < L := minimalPeriod_pos_of_mem_periodicPts
    (mem_periodicPts.2 ⟨orderOf u, orderOf_pos u, by
      simp [IsPeriodicPt, IsFixedPt, Perm.iterate_eq_pow, pow_orderOf_eq_one]⟩)
  have hper : (u ^ L) x = x := by
    have := iterate_minimalPeriod (f := u) (x := x)
    rwa [Perm.iterate_eq_pow] at this
  let w : ℕ → ι → ℚ := fun j i => if (u ^ j) x = i then (-1) ^ j else 0
  have hw : ∀ i, w L i = w 0 i := by
    intro i; simp only [w, hper, pow_zero, Perm.one_apply]
    rw [hx.neg_one_pow]
  let v : ι → ℚ := fun i => ∑ j ∈ range L, w j i
  have hv : v ≠ 0 := by
    intro h
    have h1 : v x = 1 := by
      simp only [v]
      rw [Finset.sum_eq_single 0]
      · simp [w]
      · intro j hj hj0
        simp only [w]
        rw [if_neg]
        intro hj'
        exact not_isPeriodicPt_of_pos_of_lt_minimalPeriod hj0
          (mem_range.1 hj) (by simpa [IsPeriodicPt, IsFixedPt, Perm.iterate_eq_pow] using hj')
      · intro h0; exact absurd (mem_range.2 hLpos) h0
    have := congrFun h x
    rw [h1] at this; simp at this
  have hshift : ∀ i, v (u⁻¹ i) = - v i := by
    intro i
    simp only [v]
    have e1 : ∀ j, w j (u⁻¹ i) = - w (j + 1) i := by
      intro j; simp only [w]
      have : (u ^ j) x = u⁻¹ i ↔ (u ^ (j + 1)) x = i := by
        rw [pow_succ', Perm.mul_apply]; constructor
        · intro h; rw [h]; simp
        · intro h; rw [← h]; simp
      by_cases h : (u ^ (j + 1)) x = i
      · rw [if_pos (this.2 h), if_pos h, pow_succ]; ring
      · rw [if_neg (fun h' => h (this.1 h')), if_neg h]; ring
    simp_rw [e1, Finset.sum_neg_distrib]
    congr 1
    have a1 := Finset.sum_range_succ (fun j => w j i) L
    have a2 := Finset.sum_range_succ' (fun j => w j i) L
    have a3 := hw i
    linarith
  rw [← exists_mulVec_eq_zero_iff]
  refine ⟨v, hv, ?_⟩
  ext i
  rw [Matrix.add_mulVec, Matrix.one_mulVec, pm_mulVec]
  have := hshift i
  simp only [Pi.add_apply, Pi.zero_apply]
  rw [this]; ring

end ECI
