import ECI.Compound
import ECI.PermMat

/-!
# The averaging argument behind Theorem 21

For a subgroup `H ≤ Sym(ι)` with orbit indicator matrix `R` and orbit sizes `D`, put
`π = R D⁻¹ Rᵀ`. If `∑_{p ∈ H} det(1 + p) ≤ |H| det(1 + π)`, then for every `g`,
`∑_{p ∈ H} det(1 + p g) = |H| det(1 + π g)`.
-/

open Matrix BigOperators Finset Equiv

set_option linter.unusedSectionVars false

namespace ECI

noncomputable section
open Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The orbit index type of a subgroup `H ≤ Sym(ι)`. -/
abbrev Orb (H : Subgroup (Perm ι)) := MulAction.orbitRel.Quotient H ι

/-- The orbit with index `q`, as a finset. -/
def orbitFS (H : Subgroup (Perm ι)) (q : Orb H) : Finset ι :=
  univ.filter fun x => (Quotient.mk _ x : Orb H) = q

/-- normalised compound -/
def Dk (k : ℕ) (A : Matrix ι ι ℚ) : Matrix (Fin k → ι) (Fin k → ι) ℚ :=
  ((k.factorial : ℚ)⁻¹) • cpd k A

lemma Dk_mul (k : ℕ) (A B : Matrix ι ι ℚ) : Dk k A * Dk k B = Dk k (A * B) := by
  have hk : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  unfold Dk
  rw [Matrix.smul_mul, Matrix.mul_smul, cpd_mul, smul_smul, smul_smul]
  congr 1
  field_simp

lemma Dk_transpose (k : ℕ) (A : Matrix ι ι ℚ) : Dk k Aᵀ = (Dk k A)ᵀ := by
  unfold Dk; rw [cpd_transpose, transpose_smul]

lemma det_one_add_eq_sum_trace_Dk (A : Matrix ι ι ℚ) :
    det (1 + A) = ∑ k ∈ range (Fintype.card ι + 1), trace (Dk k A) := by
  rw [det_one_add_eq_sum_trace_cpd]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Dk, trace_smul, smul_eq_mul, div_eq_inv_mul]

lemma pm_mul (a b : Perm ι) : pm (a * b) = pm a * pm b := by
  ext i j
  simp only [pm, Matrix.of_apply, Matrix.mul_apply, Perm.mul_apply]
  rw [Finset.sum_eq_single (b j)]
  · by_cases h : a (b j) = i <;> simp [h]
  · intro c _ hc; simp [Ne.symm hc]
  · simp

lemma pm_transpose (a : Perm ι) : (pm a)ᵀ = pm a⁻¹ := by
  ext i j
  simp only [pm, transpose_apply, Matrix.of_apply]
  by_cases h : a i = j
  · subst h; simp
  · rw [if_neg h, if_neg]; intro h'; apply h; rw [← h']; simp

/-! ### Orbit matrices -/

variable (H : Subgroup (Perm ι))

/-- orbit indicator `R x i = [x ∈ B_i]` -/
def Rm : Matrix ι (Orb H) ℚ := fun x i => if (Quotient.mk _ x : Orb H) = i then 1 else 0

/-- orbit sizes -/
def bsz (i : Orb H) : ℕ := (orbitFS H i).card

lemma bsz_pos (i : Orb H) : 0 < bsz H i := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep i
  exact Finset.card_pos.2 ⟨x, by simp [orbitFS]⟩

def Dm : Matrix (Orb H) (Orb H) ℚ := diagonal fun i => (bsz H i : ℚ)
def Dinv : Matrix (Orb H) (Orb H) ℚ := diagonal fun i => (bsz H i : ℚ)⁻¹

/-- the projection `π = R D⁻¹ Rᵀ` -/
def piM : Matrix ι ι ℚ := Rm H * Dinv H * (Rm H)ᵀ

lemma RtR : (Rm H)ᵀ * Rm H = Dm H := by
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, Rm, Dm, diagonal_apply, bsz, orbitFS]
  by_cases hij : i = j
  · subst hij
    rw [Finset.card_filter, Nat.cast_sum, if_pos rfl]
    exact Finset.sum_congr rfl (fun (x : ι) _ => by
      by_cases h : (Quotient.mk _ x : Orb H) = i <;> simp [h])
  · rw [if_neg hij]
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with h1 h2 <;> simp_all

lemma Dinv_Dm : Dinv H * Dm H = 1 := by
  rw [Dinv, Dm, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext i
  exact inv_mul_cancel₀ (by exact_mod_cast (bsz_pos H i).ne')

lemma orbit_mk_smul (p : Perm ι) (hp : p ∈ H) (x : ι) :
    (Quotient.mk _ (p x) : Orb H) = Quotient.mk _ x := by
  apply Quotient.sound
  show p x ∈ MulAction.orbit H x
  exact ⟨⟨p, hp⟩, rfl⟩

lemma pm_mul_Rm (p : Perm ι) (hp : p ∈ H) : pm p * Rm H = Rm H := by
  ext x i
  simp only [Matrix.mul_apply, pm, Matrix.of_apply, Rm]
  rw [Finset.sum_eq_single (p⁻¹ x)]
  · have := orbit_mk_smul H p⁻¹ (H.inv_mem hp) x
    rw [this]
    simp
  · intro y _ hy; rw [if_neg]; · simp
    intro h; apply hy; rw [← h]; simp
  · simp

lemma Rmt_mul_pm (p : Perm ι) (hp : p ∈ H) : (Rm H)ᵀ * pm p = (Rm H)ᵀ := by
  have := congrArg transpose (pm_mul_Rm H p⁻¹ (H.inv_mem hp))
  rwa [transpose_mul, pm_transpose, inv_inv] at this

lemma piM_mul_pm (p : Perm ι) (hp : p ∈ H) : piM H * pm p = piM H := by
  rw [piM, Matrix.mul_assoc, Rmt_mul_pm H p hp]

lemma pm_mul_piM (p : Perm ι) (hp : p ∈ H) : pm p * piM H = piM H := by
  rw [piM, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pm_mul_Rm H p hp]

lemma piM_mul_piM : piM H * piM H = piM H := by
  rw [piM]
  calc Rm H * Dinv H * (Rm H)ᵀ * (Rm H * Dinv H * (Rm H)ᵀ)
      = Rm H * (Dinv H * ((Rm H)ᵀ * Rm H) * Dinv H) * (Rm H)ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [RtR, Dinv_Dm, Matrix.one_mul]

lemma Dinv_transpose : (Dinv H)ᵀ = Dinv H := diagonal_transpose _

lemma piM_transpose : (piM H)ᵀ = piM H := by
  rw [piM, transpose_mul, transpose_mul, transpose_transpose, Dinv_transpose, Matrix.mul_assoc]

/-- `det (1 + π A) = det D⁻¹ · det (D + Rᵀ A R)` -/
lemma det_one_add_piM_mul (A : Matrix ι ι ℚ) :
    det (1 + piM H * A) = det (Dinv H) * det (Dm H + (Rm H)ᵀ * A * Rm H) := by
  rw [piM, show Rm H * Dinv H * (Rm H)ᵀ * A = Rm H * (Dinv H * (Rm H)ᵀ * A) by
    simp only [Matrix.mul_assoc], det_one_add_mul_comm, ← det_mul, Matrix.mul_add,
    ← Matrix.mul_assoc, Dinv_Dm]
  congr 2
  simp only [Matrix.mul_assoc]

/-! ### The averaging argument -/

/-- `∑_{p ∈ H} Dk(p)` -/
def Sk (k : ℕ) : Matrix (Fin k → ι) (Fin k → ι) ℚ := ∑ p : H, Dk k (pm (p : Perm ι))

lemma card_H_ne : (Fintype.card H : ℚ) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

lemma Sk_mul_Sk (k : ℕ) : Sk H k * Sk H k = (Fintype.card H : ℚ) • Sk H k := by
  rw [Sk, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Dk_mul, ← pm_mul]
  have : ∀ p : H, ∑ q : H, Dk k (pm ((p : Perm ι) * (q : Perm ι))) = ∑ q : H, Dk k (pm (q : Perm ι)) :=
    fun p => Fintype.sum_equiv (Equiv.mulLeft p) _ _ (fun q => by simp)
  rw [Finset.sum_congr rfl (fun p _ => this p), Finset.sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℚ]

lemma piD_mul_Sk (k : ℕ) : Dk k (piM H) * Sk H k = (Fintype.card H : ℚ) • Dk k (piM H) := by
  rw [Sk, Finset.mul_sum]
  simp_rw [Dk_mul]
  rw [Finset.sum_congr rfl (fun (p : H) _ => by rw [piM_mul_pm H p p.2]), Finset.sum_const, card_univ,
    ← Nat.cast_smul_eq_nsmul ℚ]

lemma Sk_mul_piD (k : ℕ) : Sk H k * Dk k (piM H) = (Fintype.card H : ℚ) • Dk k (piM H) := by
  rw [Sk, Finset.sum_mul]
  simp_rw [Dk_mul]
  rw [Finset.sum_congr rfl (fun (p : H) _ => by rw [pm_mul_piM H p p.2]), Finset.sum_const, card_univ,
    ← Nat.cast_smul_eq_nsmul ℚ]

lemma Sk_transpose (k : ℕ) : (Sk H k)ᵀ = Sk H k := by
  rw [Sk, transpose_sum]
  simp_rw [← Dk_transpose, pm_transpose]
  exact Fintype.sum_equiv (Equiv.inv H) _ _ (fun q => by simp)

/-- `M = |H|⁻¹ Sk - Dk(π)` -/
def Mk (k : ℕ) : Matrix (Fin k → ι) (Fin k → ι) ℚ :=
  ((Fintype.card H : ℚ)⁻¹) • Sk H k - Dk k (piM H)

lemma Mk_idem (k : ℕ) : Mk H k * Mk H k = Mk H k := by
  have hc := card_H_ne H
  have h1 := Sk_mul_Sk H k
  have h2 := piD_mul_Sk H k
  have h3 := Sk_mul_piD H k
  have h4 : Dk k (piM H) * Dk k (piM H) = Dk k (piM H) := by rw [Dk_mul, piM_mul_piM]
  simp only [Mk, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, h1, h2, h3, h4,
    smul_smul]
  rw [inv_mul_cancel₀ hc]
  simp only [one_smul, smul_sub, smul_smul, inv_mul_cancel₀ hc, sub_self, sub_zero]

lemma Mk_transpose (k : ℕ) : (Mk H k)ᵀ = Mk H k := by
  rw [Mk, transpose_sub, transpose_smul, Sk_transpose, ← Dk_transpose, piM_transpose]

lemma trace_eq_sum_sq {m : Type*} [Fintype m] (M : Matrix m m ℚ) (h1 : M * M = M) (h2 : Mᵀ = M) :
    trace M = ∑ i, ∑ j, M i j * M i j := by
  conv_lhs => rw [← h1]
  conv_lhs => enter [1, 2]; rw [← h2]
  simp [trace, Matrix.mul_apply]

lemma trace_nonneg_of {m : Type*} [Fintype m] (M : Matrix m m ℚ) (h1 : M * M = M) (h2 : Mᵀ = M) :
    0 ≤ trace M := by
  rw [trace_eq_sum_sq M h1 h2]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

lemma eq_zero_of_trace {m : Type*} [Fintype m] (M : Matrix m m ℚ) (h1 : M * M = M) (h2 : Mᵀ = M)
    (h0 : trace M = 0) : M = 0 := by
  rw [trace_eq_sum_sq M h1 h2] at h0
  ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
    mul_self_nonneg (M i j))).1 h0 i (mem_univ _)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (M i j))).1 hi j (mem_univ _)
  simpa using mul_self_eq_zero.1 hj

lemma sum_trace_Sk :
    ∑ k ∈ range (Fintype.card ι + 1), trace (Sk H k) = ∑ p : H, det (1 + pm (p : Perm ι)) := by
  simp_rw [Sk, trace_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => (det_one_add_eq_sum_trace_Dk _).symm

/-- **The averaging theorem.** -/
theorem avg_identity
    (hH : ∑ p : H, det (1 + pm (p : Perm ι)) ≤ (Fintype.card H : ℚ) * det (1 + piM H))
    (g : Perm ι) :
    ∑ p : H, det (1 + pm ((p : Perm ι) * g)) = (Fintype.card H : ℚ) * det (1 + piM H * pm g) := by
  have hc := card_H_ne H
  have hcpos : (0 : ℚ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  -- the traces of the `Mk` sum to something `≤ 0`
  have hsum : ∑ k ∈ range (Fintype.card ι + 1), trace (Mk H k) =
      (Fintype.card H : ℚ)⁻¹ * (∑ p : H, det (1 + pm (p : Perm ι))) - det (1 + piM H) := by
    simp only [Mk, trace_sub, trace_smul, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_trace_Sk, ← det_one_add_eq_sum_trace_Dk]
  have hle : ∑ k ∈ range (Fintype.card ι + 1), trace (Mk H k) ≤ 0 := by
    rw [hsum, sub_nonpos]
    calc (Fintype.card H : ℚ)⁻¹ * (∑ p : H, det (1 + pm (p : Perm ι)))
        ≤ (Fintype.card H : ℚ)⁻¹ * ((Fintype.card H : ℚ) * det (1 + piM H)) :=
          mul_le_mul_of_nonneg_left hH (inv_nonneg.2 hcpos.le)
      _ = det (1 + piM H) := by rw [inv_mul_cancel_left₀ hc]
  have hnn : ∀ k ∈ range (Fintype.card ι + 1), 0 ≤ trace (Mk H k) :=
    fun k _ => trace_nonneg_of _ (Mk_idem H k) (Mk_transpose H k)
  have hzero : ∀ k ∈ range (Fintype.card ι + 1), Mk H k = 0 := by
    intro k hk
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
      (le_antisymm hle (Finset.sum_nonneg hnn)) k hk
    exact eq_zero_of_trace _ (Mk_idem H k) (Mk_transpose H k) h0
  have hS : ∀ k ∈ range (Fintype.card ι + 1), Sk H k = (Fintype.card H : ℚ) • Dk k (piM H) := by
    intro k hk
    have := hzero k hk
    rw [Mk, sub_eq_zero] at this
    rw [← this, smul_smul, mul_inv_cancel₀ hc, one_smul]
  -- the final computation
  calc ∑ p : H, det (1 + pm ((p : Perm ι) * g))
      = ∑ k ∈ range (Fintype.card ι + 1), trace (Sk H k * Dk k (pm g)) := by
        simp_rw [pm_mul, det_one_add_eq_sum_trace_Dk, ← Dk_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Sk, Finset.sum_mul, trace_sum]
    _ = ∑ k ∈ range (Fintype.card ι + 1), (Fintype.card H : ℚ) * trace (Dk k (piM H * pm g)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hS k hk, Matrix.smul_mul, trace_smul, smul_eq_mul, Dk_mul]
    _ = (Fintype.card H : ℚ) * det (1 + piM H * pm g) := by
        rw [← Finset.mul_sum, det_one_add_eq_sum_trace_Dk]

end

end ECI
