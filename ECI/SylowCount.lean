import ECI.EvenCycle
import ECI.Sylow

/-! # The counting input for Theorem 21: `∑_{p ∈ P} det(1+p) ≤ |P| det(1+π)` for Sylow `P` -/

open Matrix BigOperators Finset Equiv Function

set_option linter.unusedSectionVars false

namespace ECI

noncomputable section
open Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma sum_bsz (H : Subgroup (Perm ι)) : ∑ i, bsz H i = Fintype.card ι := by
  simp only [bsz, orbitFS]
  rw [← Finset.card_univ (α := ι), Finset.card_eq_sum_card_fiberwise (f := fun x => (Quotient.mk _ x : Orb H))
    (t := univ) (fun _ _ => mem_univ _)]

lemma bsz_eq_card_orbit (H : Subgroup (Perm ι)) (x : ι) :
    bsz H (Quotient.mk _ x) = Nat.card (MulAction.orbit H x) := by
  rw [bsz, orbitFS, ← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight fun y => ?_
  simp only [Finset.mem_coe, Finset.mem_filter, mem_univ, true_and]
  rw [Quotient.eq]
  exact Iff.rfl

lemma bsz_pow2 (P : Sylow 2 (Perm ι)) (i : Orb (P : Subgroup (Perm ι))) :
    ∃ m, bsz (P : Subgroup (Perm ι)) i = 2 ^ m := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep i
  rw [bsz_eq_card_orbit]
  exact P.isPGroup.card_orbit x

lemma v2_bound (P : Sylow 2 (Perm ι)) :
    Fintype.card ι ≤ (Fintype.card ι).factorial.factorization 2 +
      Fintype.card (Orb (P : Subgroup (Perm ι))) := by
  set H := (P : Subgroup (Perm ι))
  have hdvd : (∏ i, (bsz H i).factorial) ∣ (Fintype.card ι).factorial := by
    rw [← sum_bsz H]; exact Nat.prod_factorial_dvd_factorial_sum _ _
  have hle := (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.2 fun i _ =>
    Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).2 hdvd 2
  rw [Nat.factorization_prod (fun i _ => Nat.factorial_ne_zero _), Finset.sum_apply'] at hle
  have hi : ∀ i, (bsz H i).factorial.factorization 2 = bsz H i - 1 := by
    intro i; obtain ⟨m, hm⟩ := bsz_pow2 P i; rw [hm, v2_factorial_two_pow]
  simp_rw [hi] at hle
  have hsum : ∑ i, (bsz H i - 1) + Fintype.card (Orb H) = Fintype.card ι := by
    rw [← sum_bsz H, Finset.card_univ.symm, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (bsz_pos H i)
  omega

lemma det_one_add_piM (H : Subgroup (Perm ι)) :
    det (1 + piM H) = 2 ^ Fintype.card (Orb H) := by
  have := det_one_add_piM_mul H 1
  rw [Matrix.mul_one, Matrix.mul_one, RtR] at this
  rw [this, show Dm H + Dm H = (2 : ℚ) • Dm H by rw [two_smul], det_smul, mul_left_comm,
    ← det_mul, Dinv_Dm, det_one, mul_one]

lemma sum_det_sylow (P : Sylow 2 (Perm ι)) :
    ∑ p : (P : Subgroup (Perm ι)), det (1 + pm (p : Perm ι)) = 2 ^ Fintype.card ι := by
  rw [Finset.sum_eq_single (1 : (P : Subgroup (Perm ι)))]
  · rw [Subgroup.coe_one, pm_one, show (1 : Matrix ι ι ℚ) + 1 = (2 : ℚ) • 1 by rw [two_smul],
      det_smul, det_one, mul_one]
  · intro p _ hp
    obtain ⟨k, hk⟩ := P.isPGroup p
    have hp' : (p : Perm ι) ≠ 1 := fun h => hp (Subtype.ext h)
    obtain ⟨x, hx⟩ := exists_even_of_pow_two (p : Perm ι) k
      (by rw [← Subgroup.coe_pow, hk, Subgroup.coe_one]) hp'
    exact det_one_add_pm_eq_zero_of_even_period _ x hx
  · simp

/-- The matrix `S + N`: `S = diag(|B_i|)`, `N_ij = |B_i ∩ g(B_j)|`. -/
def cosetMat (H : Subgroup (Perm ι)) (g : Perm ι) : Matrix (Orb H) (Orb H) ℚ :=
  fun i j => (if i = j then ((orbitFS H i).card : ℚ) else 0) +
    ((orbitFS H i ∩ (orbitFS H j).map g.toEmbedding).card : ℚ)

lemma card_inter_map (H : Subgroup (Perm ι)) (g : Perm ι) (i j : Orb H) :
    (orbitFS H i ∩ (orbitFS H j).map g.toEmbedding).card =
      (univ.filter fun y => (Quotient.mk _ (g y) : Orb H) = i ∧ (Quotient.mk _ y : Orb H) = j).card := by
  conv_rhs => rw [← Finset.card_map g.toEmbedding]
  congr 1
  ext x
  simp only [orbitFS, mem_inter, mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨hx, y, hy, rfl⟩; exact ⟨y, ⟨hx, hy⟩, rfl⟩
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, y, h2, rfl⟩

lemma cosetMat_eq (H : Subgroup (Perm ι)) (g : Perm ι) :
    cosetMat H g = Dm H + (Rm H)ᵀ * pm g * Rm H := by
  ext i j
  simp only [cosetMat, Dm, Matrix.add_apply, diagonal_apply, bsz]
  congr 1
  rw [card_inter_map, Finset.card_filter, Nat.cast_sum]
  simp only [Matrix.mul_apply, transpose_apply, Rm, pm, Matrix.of_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (g y)]
  · by_cases h1 : (Quotient.mk _ (g y) : Orb H) = i <;>
      by_cases h2 : (Quotient.mk _ y : Orb H) = j <;> simp [h1, h2]
  · intro x _ hx; simp [Ne.symm hx]
  · simp

lemma hH_sylow (P : Sylow 2 (Perm ι)) :
    ∑ p : (P : Subgroup (Perm ι)), det (1 + pm (p : Perm ι)) ≤
      (Fintype.card (P : Subgroup (Perm ι)) : ℚ) * det (1 + piM (P : Subgroup (Perm ι))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc : Fintype.card (P : Subgroup (Perm ι)) =
      2 ^ (Fintype.card ι).factorial.factorization 2 := by
    rw [← Nat.card_eq_fintype_card, P.card_eq_multiplicity, Nat.card_perm, Nat.card_eq_fintype_card]
  rw [sum_det_sylow, det_one_add_piM, hc]
  have := v2_bound P
  have h2 : (2 : ℕ) ^ Fintype.card ι ≤ 2 ^ (Fintype.card ι).factorial.factorization 2 *
      2 ^ Fintype.card (Orb (P : Subgroup (Perm ι))) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) this
  exact_mod_cast h2

/-- **Theorem 21, identity** (with `det(1 + u)` in place of `2^{c(u)}`, multiplied out). -/
theorem sylow_identity_det (P : Sylow 2 (Perm ι)) (g : Perm ι) :
    (∑ p : (P : Subgroup (Perm ι)), det (1 + pm ((p : Perm ι) * g))) *
        ∏ i, (bsz (P : Subgroup (Perm ι)) i : ℚ) =
      (Fintype.card (P : Subgroup (Perm ι)) : ℚ) * det (cosetMat (P : Subgroup (Perm ι)) g) := by
  set H := (P : Subgroup (Perm ι))
  rw [avg_identity H (hH_sylow P) g, det_one_add_piM_mul, ← cosetMat_eq]
  have hD : det (Dinv H) * ∏ i, (bsz H i : ℚ) = 1 := by
    rw [Dinv, det_diagonal, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => inv_mul_cancel₀ (by exact_mod_cast (bsz_pos H i).ne')
  calc (Fintype.card H : ℚ) * (det (Dinv H) * det (cosetMat H g)) * ∏ i, (bsz H i : ℚ)
      = (Fintype.card H : ℚ) * det (cosetMat H g) * (det (Dinv H) * ∏ i, (bsz H i : ℚ)) := by ring
    _ = _ := by rw [hD, mul_one]

end

end ECI
