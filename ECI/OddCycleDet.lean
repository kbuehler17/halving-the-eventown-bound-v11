import ECI.SylowCoset

/-!
# `det (I + u) = 2^{c(u)}` for a permutation with only odd cycles, and `det (S + N) > 0`

`c(u)` is the number of cycles of `u`, fixed points included: the number of orbits of the cyclic
group `⟨u⟩`, written `numCycles u`.

Proof: `det (1 + A) = ∑_T pminor A T` (`det_one_add_smul_eq_sum`). For `A = pm u` the principal
minor on `T` is `0` unless `T` is `u`-invariant, and then it is `sign (u|_T) = 1`, since `u|_T` has
odd order. The `u`-invariant sets are the unions of cycles: `2^{c(u)}` of them.
-/

open Equiv Function Finset Matrix

set_option linter.unusedSectionVars false

namespace ECI

noncomputable section
open Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- number of cycles of `u` (fixed points included) -/
def numCycles (u : Perm ι) : ℕ := Fintype.card (Orb (Subgroup.zpowers u))

/-- a principal minor of `pm u` on a set that `u` does not map into itself vanishes -/
lemma pminor_pm_eq_zero (u : Perm ι) (T : Finset ι) (j : ι) (hj : j ∈ T) (hu : u j ∉ T) :
    pminor (pm u) T = 0 := by
  unfold pminor
  apply Matrix.det_eq_zero_of_column_eq_zero ⟨j, hj⟩
  intro i
  simp only [submatrix_apply, pm, of_apply]
  split_ifs with h
  · exact absurd (h ▸ i.2) hu
  · rfl

/-- forward invariance of a finset gives invariance both ways -/
lemma inv_iff_of_forward (u : Perm ι) (T : Finset ι) (h : ∀ j ∈ T, u j ∈ T) :
    ∀ x, u x ∈ T ↔ x ∈ T := by
  have hsub : T.map u.toEmbedding ⊆ T := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
    exact h x hx
  have heq : T.map u.toEmbedding = T :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_map])
  intro x
  constructor
  · intro hx
    rw [← heq] at hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_map.1 hx
    have : y = x := u.injective hyx
    exact this ▸ hy
  · exact h x

lemma det_pm_eq_sign {κ : Type*} [Fintype κ] [DecidableEq κ] (σ : Perm κ) :
    det (pm σ) = (Perm.sign σ : ℚ) := by
  have : pm σ = (σ.permMatrix ℚ)ᵀ := by
    ext i j
    simp [pm, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, eq_comm]
  rw [this, det_transpose, det_permutation]

/-- a permutation of odd order is even -/
lemma sign_eq_one_of_odd_orderOf {κ : Type*} [Fintype κ] [DecidableEq κ] (σ : Perm κ)
    (h : Odd (orderOf σ)) : Perm.sign σ = 1 := by
  have h1 : Perm.sign σ ^ orderOf σ = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
  rcases Int.units_eq_one_or (Perm.sign σ) with h2 | h2
  · exact h2
  · rw [h2, h.neg_one_pow] at h1
    exact absurd h1 (by decide)

/-- a principal minor of `pm u` on a `u`-invariant set, for `u` of odd order, is `1` -/
lemma pminor_pm_eq_one (u : Perm ι) (hu : Odd (orderOf u)) (T : Finset ι)
    (h : ∀ j ∈ T, u j ∈ T) : pminor (pm u) T = 1 := by
  have hT := inv_iff_of_forward u T h
  set σ : Perm T := u.subtypePerm (p := fun x => x ∈ T) hT with hσ
  have hsub : (pm u).submatrix (Subtype.val : T → ι) (Subtype.val : T → ι) = pm σ := by
    ext a b
    simp only [submatrix_apply, pm, of_apply, hσ]
    congr 1
    apply propext
    constructor
    · intro e; apply Subtype.ext; simpa using e
    · intro e; have := congrArg Subtype.val e; simpa using this
  have hord : orderOf σ ∣ orderOf u := by
    apply orderOf_dvd_of_pow_eq_one
    rw [hσ, Perm.subtypePerm_pow]
    ext x
    simp [pow_orderOf_eq_one]
  unfold pminor
  rw [hsub, det_pm_eq_sign, sign_eq_one_of_odd_orderOf σ (Odd.of_dvd_nat hu hord)]
  simp

/-- a `u`-invariant set is closed under the orbits of `⟨u⟩` -/
lemma mem_of_orbitRel (u : Perm ι) (T : Finset ι) (h : ∀ j ∈ T, u j ∈ T) (x y : ι)
    (hxy : (Quotient.mk _ x : Orb (Subgroup.zpowers u)) = Quotient.mk _ y) (hy : y ∈ T) :
    x ∈ T := by
  have hT := inv_iff_of_forward u T h
  have hr : MulAction.orbitRel (Subgroup.zpowers u) ι x y := Quotient.exact hxy
  obtain ⟨⟨g, hg⟩, hgx⟩ := hr
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
  have hgx' : (u ^ k) y = x := hgx
  rw [← hgx']
  have key : ∀ k : ℤ, ∀ z, (u ^ k) z ∈ T ↔ z ∈ T := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      intro z
      rw [_root_.zpow_add, zpow_one, Perm.mul_apply, ih, hT]
    | pred n ih =>
      intro z
      have e : u ((u ^ (-(n : ℤ) - 1)) z) = (u ^ (-(n : ℤ))) z := by
        rw [← Perm.mul_apply, ← _root_.zpow_one_add]; congr 2; ring
      rw [← hT, e, ih]
  exact (key k y).2 hy

/-- the number of `u`-invariant sets is `2^{c(u)}` -/
lemma card_invariant (u : Perm ι) :
    (univ.filter fun T : Finset ι => ∀ j ∈ T, u j ∈ T).card = 2 ^ numCycles u := by
  let Q := Orb (Subgroup.zpowers u)
  let mk : ι → Q := Quotient.mk _
  let Φ : Finset Q → Finset ι := fun S => univ.filter fun x => mk x ∈ S
  have hmk : ∀ x, mk (u x) = mk x := by
    intro x
    apply Quotient.sound
    exact ⟨⟨u, Subgroup.mem_zpowers u⟩, rfl⟩
  have hΦinj : Function.Injective Φ := by
    intro S S' hSS
    ext q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    have := congrArg (fun F => x ∈ F) hSS
    simpa [Φ, mk] using this
  have himage : univ.image Φ = univ.filter fun T : Finset ι => ∀ j ∈ T, u j ∈ T := by
    ext T
    simp only [mem_image, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨S, rfl⟩ j hj
      simp only [Φ, mem_filter, mem_univ, true_and] at hj ⊢
      rw [hmk]; exact hj
    · intro h
      refine ⟨T.image mk, ?_⟩
      ext x
      simp only [Φ, mem_filter, mem_univ, true_and, mem_image]
      constructor
      · rintro ⟨y, hy, hyx⟩
        exact mem_of_orbitRel u T h x y hyx.symm hy
      · intro hx; exact ⟨x, hx, rfl⟩
  rw [← himage, card_image_of_injective _ hΦinj, card_univ, Fintype.card_finset]
  rfl

/-- **`det (I + u) = 2^{c(u)}`** when every cycle of `u` has odd length. -/
theorem det_one_add_pm_of_odd (u : Perm ι) (h : ∀ x, ¬ Even (minimalPeriod u x)) :
    det (1 + pm u) = 2 ^ numCycles u := by
  have hu := odd_orderOf_of_no_even u h
  have e := det_one_add_smul_eq_sum (pm u) (1 : ℚ)
  rw [one_smul] at e
  rw [e]
  simp only [one_pow, one_mul]
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun T : Finset ι => ∀ j ∈ T, u j ∈ T)]
  rw [Finset.sum_congr rfl (fun T hT => pminor_pm_eq_one u hu T (mem_filter.1 hT).2)]
  rw [Finset.sum_eq_zero (s := univ.filter fun T : Finset ι => ¬ ∀ j ∈ T, u j ∈ T)]
  · rw [add_zero, sum_const, nsmul_eq_mul, mul_one, card_invariant]
    push_cast; rfl
  · intro T hT
    have hT' := (mem_filter.1 hT).2
    push Not at hT'
    obtain ⟨j, hj, hjT⟩ := hT'
    exact pminor_pm_eq_zero u T j hj hjT

/-- `det (I + u) = 2^{c(u)}` if all cycles of `u` are odd, `0` otherwise. -/
theorem det_one_add_pm_eq (u : Perm ι) :
    det (1 + pm u) = if (∀ x, ¬ Even (minimalPeriod u x)) then 2 ^ numCycles u else 0 := by
  split_ifs with h
  · exact det_one_add_pm_of_odd u h
  · push Not at h
    obtain ⟨x, hx⟩ := h
    exact det_one_add_pm_eq_zero_of_even_period u x hx

lemma det_one_add_pm_nonneg (u : Perm ι) : 0 ≤ det (1 + pm u) := by
  rw [det_one_add_pm_eq]; split_ifs <;> positivity

/-- **Theorem 21, displayed formula.**
`∑_{u ∈ Pg, all cycles odd} 2^{c(u)} · ∏ |B_i| = |P| · det (S + N)`. -/
theorem sylow_coset_formula (P : Sylow 2 (Perm ι)) (g : Perm ι) :
    (∑ p : (P : Subgroup (Perm ι)),
        (if (∀ x, ¬ Even (minimalPeriod ((p : Perm ι) * g) x))
          then (2 : ℚ) ^ numCycles ((p : Perm ι) * g) else 0)) *
        ∏ i, ((orbitFS (P : Subgroup (Perm ι)) i).card : ℚ) =
      (Nat.card P : ℚ) * det (cosetMat (P : Subgroup (Perm ι)) g) := by
  rw [← sylow_coset_identity]
  congr 1
  exact Finset.sum_congr rfl fun p _ => (det_one_add_pm_eq _).symm

/-- **Theorem 21, positivity.** `det (S + N) > 0`. -/
theorem sylow_cosetMat_det_pos (P : Sylow 2 (Perm ι)) (g : Perm ι) :
    0 < det (cosetMat (P : Subgroup (Perm ι)) g) := by
  have hid := sylow_coset_identity P g
  set S0 := ∑ p : (P : Subgroup (Perm ι)), det (1 + pm ((p : Perm ι) * g)) with hS0
  have hnn : 0 ≤ S0 := Finset.sum_nonneg fun p _ => det_one_add_pm_nonneg _
  have hprod : 0 < ∏ i, ((orbitFS (P : Subgroup (Perm ι)) i).card : ℚ) :=
    Finset.prod_pos fun i _ => by exact_mod_cast bsz_pos _ i
  have hcard : (0 : ℚ) < Nat.card P := by
    rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_pos
  have hne := sylow_cosetMat_det_ne P g
  have hSpos : 0 < S0 := by
    rcases hnn.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h, zero_mul] at hid
      exact mul_ne_zero hcard.ne' hne hid.symm
  have : 0 < (Nat.card P : ℚ) * det (cosetMat (P : Subgroup (Perm ι)) g) := by
    rw [← hid]; exact mul_pos hSpos hprod
  exact pos_of_mul_pos_right this hcard.le

end

end ECI
