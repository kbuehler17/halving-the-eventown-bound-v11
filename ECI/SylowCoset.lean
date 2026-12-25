import ECI.DetNe

/-!
# Theorem 21 and Corollary 22 of v10

Theorem 21. Let `P` be a Sylow `2`-subgroup of `Sₙ` and `g ∈ Sₙ`. Then the coset `Pg` contains an
element of odd order. More precisely, with `B₁, …, B_s` the orbits of `P`, `S = diag(|B_i|)` and
`N_ij = |B_i ∩ g(B_j)|`,
  `∑_{u ∈ Pg} det(I + u) = |P| det(S + N) / ∏ |B_i|`, and `det(S + N) ≠ 0`.
(`det(I + u)` is `2^{c(u)}` when all cycles of `u` are odd and `0` otherwise; the `0` case is
`det_one_add_pm_eq_zero_of_even_period`. The `2^{c(u)}` evaluation, the displayed formula with `2^{c(u)}` and
`det(S + N) > 0` are in `ECI.OddCycleDet`: `det_one_add_pm_of_odd`, `sylow_coset_formula`,
`sylow_cosetMat_det_pos`.)

Corollary 22. A Sylow `2`-subgroup is an inclusion-maximal ECI family, and any two Sylow
`2`-subgroups are conjugate by an element of odd order.
-/

open Equiv Function Finset Matrix

set_option linter.unusedSectionVars false

namespace ECI

noncomputable section
open Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Theorem 21, identity** (multiplied out by `∏ |B_i|`). -/
theorem sylow_coset_identity (P : Sylow 2 (Perm ι)) (g : Perm ι) :
    (∑ p : (P : Subgroup (Perm ι)), det (1 + pm ((p : Perm ι) * g))) *
        ∏ i, ((orbitFS (P : Subgroup (Perm ι)) i).card : ℚ) =
      (Nat.card P : ℚ) * det (cosetMat (P : Subgroup (Perm ι)) g) := by
  rw [Nat.card_eq_fintype_card]
  exact sylow_identity_det P g

/-- **Theorem 21, nonsingularity.** -/
theorem sylow_cosetMat_det_ne (P : Sylow 2 (Perm ι)) (g : Perm ι) :
    det (cosetMat (P : Subgroup (Perm ι)) g) ≠ 0 :=
  cosetMat_det_ne P g

lemma minimalPeriod_dvd_orderOf' (u : Perm ι) (x : ι) : minimalPeriod u x ∣ orderOf u := by
  apply IsPeriodicPt.minimalPeriod_dvd
  simp [IsPeriodicPt, IsFixedPt, ← Perm.coe_pow, pow_orderOf_eq_one]

/-- a permutation with no even cycle has odd order -/
lemma odd_orderOf_of_no_even (u : Perm ι) (h : ∀ x, ¬ Even (minimalPeriod u x)) :
    Odd (orderOf u) := by
  by_contra hodd
  rw [Nat.not_odd_iff_even] at hodd
  obtain ⟨a, q, hq, hqa⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos u).ne'
  have ha : a ≠ 0 := by
    rintro rfl; rw [pow_zero, one_mul] at hqa; rw [hqa] at hodd
    exact (Nat.not_even_iff_odd.2 hq) hodd
  have hw : (u ^ q) ^ (2 ^ a) = 1 := by rw [← pow_mul, mul_comm, ← hqa, pow_orderOf_eq_one]
  have hw1 : u ^ q ≠ 1 := by
    intro h1
    have := orderOf_dvd_of_pow_eq_one h1
    rw [hqa] at this
    have : 2 ^ a * q ≤ q := Nat.le_of_dvd hq.pos this
    have : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_iff_ne_zero.2 ha)
    nlinarith [hq.pos]
  obtain ⟨x, hx⟩ := exists_even_of_pow_two (u ^ q) a hw hw1
  rw [Perm.coe_pow, minimalPeriod_iterate_eq_div_gcd hq.pos.ne'] at hx
  have hmo : Odd (minimalPeriod u x) := Nat.not_even_iff_odd.1 (h x)
  exact (Nat.not_even_iff_odd.2 (Odd.of_dvd_nat hmo (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)))) hx

/-- **Theorem 21, first sentence.** The coset `Pg` contains an element of odd order. -/
theorem sylow_coset_odd (P : Sylow 2 (Perm ι)) (g : Perm ι) :
    ∃ p ∈ (P : Subgroup (Perm ι)), Odd (orderOf (p * g)) := by
  have hid := sylow_identity_det P g
  have hne : (∑ p : (P : Subgroup (Perm ι)), det (1 + pm ((p : Perm ι) * g))) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hid
    exact mul_ne_zero (by exact_mod_cast Fintype.card_ne_zero) (cosetMat_det_ne P g) hid.symm
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  refine ⟨p, p.2, odd_orderOf_of_no_even _ fun x hx => hp ?_⟩
  exact det_one_add_pm_eq_zero_of_even_period _ x hx

/-- an element of odd order has no even cycle -/
lemma no_even_of_odd_orderOf (u : Perm ι) (h : Odd (orderOf u)) (x : ι) :
    ¬ Even (minimalPeriod u x) := by
  intro he
  exact (Nat.not_even_iff_odd.2 h) (he.two_dvd.trans (minimalPeriod_dvd_orderOf' u x) |> even_iff_two_dvd.2)

/-- **Corollary 22 (a), first part.** A Sylow `2`-subgroup is ECI. -/
theorem sylow_isECI (P : Sylow 2 (Perm ι)) :
    IsECI (P : Subgroup (Perm ι)).carrier.toFinset := by
  intro a ha b hb hab
  simp only [Set.mem_toFinset, Subgroup.mem_carrier] at ha hb
  set c : (P : Subgroup (Perm ι)) := ⟨a⁻¹ * b, (P : Subgroup (Perm ι)).mul_mem
    ((P : Subgroup (Perm ι)).inv_mem ha) hb⟩
  obtain ⟨k, hk⟩ := P.isPGroup c
  refine exists_even_of_pow_two (a⁻¹ * b) k ?_ ?_
  · have := congrArg Subtype.val hk; simpa [c] using this
  · intro h; apply hab; rw [inv_mul_eq_one] at h; exact h

/-- **Corollary 22 (a).** No permutation can be added to a Sylow `2`-subgroup keeping ECI. -/
theorem sylow_eci_maximal (P : Sylow 2 (Perm ι)) (F : Finset (Perm ι))
    (hPF : ∀ p ∈ (P : Subgroup (Perm ι)), p ∈ F) (hF : IsECI F) :
    ∀ g ∈ F, g ∈ (P : Subgroup (Perm ι)) := by
  intro g hg
  by_contra hgP
  obtain ⟨p, hp, hodd⟩ := sylow_coset_odd P g
  have hpi : p⁻¹ ∈ F := hPF _ ((P : Subgroup (Perm ι)).inv_mem hp)
  have hne : p⁻¹ ≠ g := fun h => hgP (h ▸ (P : Subgroup (Perm ι)).inv_mem hp)
  obtain ⟨x, hx⟩ := hF _ hpi _ hg hne
  rw [inv_inv] at hx
  exact no_even_of_odd_orderOf _ hodd x hx

/-- **Corollary 22 (b).** Any two Sylow `2`-subgroups are conjugate by an element of odd order. -/
theorem sylow_conj_odd (P Q : Sylow 2 (Perm ι)) :
    ∃ y : Perm ι, Odd (orderOf y) ∧ Q = y • P := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := MulAction.exists_smul_eq (Perm ι) P Q
  obtain ⟨p, hp, hodd⟩ := sylow_coset_odd P x⁻¹
  refine ⟨(p * x⁻¹)⁻¹, by rwa [orderOf_inv], ?_⟩
  rw [_root_.mul_inv_rev, inv_inv, mul_smul, ← hx]
  congr 1
  exact (Sylow.smul_eq_iff_mem_normalizer.2
    (Subgroup.le_normalizer ((P : Subgroup (Perm ι)).inv_mem hp))).symm

end

end ECI
