import ECI.SylowCount

/-! # `det (S + N) ≠ 0` for a Sylow `2`-subgroup -/

open Matrix BigOperators Finset Equiv Function

set_option linter.unusedSectionVars false

namespace ECI

noncomputable section
open Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- disjoint sets of distinct powers of two with equal sums are empty -/
lemma pow2_sum_eq_empty {α : Type*} (A B : Finset α) (e : α → ℕ) (he : Function.Injective e)
    (hAB : Disjoint A B) (h : ∑ a ∈ A, 2 ^ e a = ∑ b ∈ B, 2 ^ e b) : A = ∅ := by
  have hA : Set.InjOn e ↑A := he.injOn
  have hB : Set.InjOn e ↑B := he.injOn
  rw [← Finset.sum_image (f := fun k => 2 ^ k) hA, ← Finset.sum_image (f := fun k => 2 ^ k) hB] at h
  have himg : A.image e = B.image e := by
    have := congrArg (fun n : ℕ => n.bitIndices.toFinset) h
    simpa only [Finset.toFinset_bitIndices_sum_two_pow] using this
  by_contra hne
  obtain ⟨a, ha⟩ := Finset.nonempty_of_ne_empty hne
  have : e a ∈ B.image e := himg ▸ mem_image_of_mem e ha
  obtain ⟨b, hb, hba⟩ := mem_image.1 this
  have hab : b = a := he hba
  exact Finset.disjoint_left.1 hAB ha (hab ▸ hb)

/-- `N_ij = |B_i ∩ g(B_j)|` -/
def Nm (H : Subgroup (Perm ι)) (g : Perm ι) (i j : Orb H) : ℕ :=
  (orbitFS H i ∩ (orbitFS H j).map g.toEmbedding).card

lemma Nm_row (H : Subgroup (Perm ι)) (g : Perm ι) (i : Orb H) : ∑ j, Nm H g i j = bsz H i := by
  simp only [Nm, card_inter_map]
  have h := Finset.card_eq_sum_card_fiberwise (f := fun y => (Quotient.mk _ y : Orb H))
    (s := univ.filter fun y => (Quotient.mk _ (g y) : Orb H) = i) (t := univ) (fun _ _ => mem_univ _)
  simp only [Finset.filter_filter] at h
  rw [← h, bsz, orbitFS, ← Finset.card_map g.toEmbedding]
  congr 1; ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx; exact ⟨g⁻¹ x, by simpa using hx, by simp⟩

lemma Nm_col (H : Subgroup (Perm ι)) (g : Perm ι) (j : Orb H) : ∑ i, Nm H g i j = bsz H j := by
  simp only [Nm, card_inter_map]
  have h := Finset.card_eq_sum_card_fiberwise (f := fun y => (Quotient.mk _ (g y) : Orb H))
    (s := univ.filter fun y => (Quotient.mk _ y : Orb H) = j) (t := univ) (fun _ _ => mem_univ _)
  simp only [Finset.filter_filter] at h
  rw [bsz, orbitFS, h]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1; ext y; simp [and_comm]

lemma cosetMat_apply (H : Subgroup (Perm ι)) (g : Perm ι) (i j : Orb H) :
    cosetMat H g i j = (if i = j then (bsz H i : ℚ) else 0) + (Nm H g i j : ℚ) := rfl

/-- `|P| · 2^r = 2^n`, hence `v₂(n!) + r = n` -/
lemma v2_eq (P : Sylow 2 (Perm ι)) :
    (Fintype.card ι).factorial.factorization 2 + Fintype.card (Orb (P : Subgroup (Perm ι))) =
      Fintype.card ι := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set H := (P : Subgroup (Perm ι))
  have h := avg_identity H (hH_sylow P) 1
  simp only [mul_one, pm_one] at h
  rw [sum_det_sylow, det_one_add_piM] at h
  have hc : Fintype.card H = 2 ^ (Fintype.card ι).factorial.factorization 2 := by
    rw [← Nat.card_eq_fintype_card, P.card_eq_multiplicity, Nat.card_perm, Nat.card_eq_fintype_card]
  rw [hc] at h
  have h' : (2 : ℕ) ^ Fintype.card ι = 2 ^ ((Fintype.card ι).factorial.factorization 2 +
      Fintype.card (Orb H)) := by rw [pow_add]; exact_mod_cast h
  exact (Nat.pow_right_injective le_rfl h').symm

/-- the orbit sizes of a Sylow `2`-subgroup are distinct -/
lemma bsz_inj (P : Sylow 2 (Perm ι)) (i j : Orb (P : Subgroup (Perm ι)))
    (hij : bsz (P : Subgroup (Perm ι)) i = bsz (P : Subgroup (Perm ι)) j) : i = j := by
  by_contra hne
  obtain ⟨m, hm⟩ := bsz_pow2 P i
  let f : Orb (P : Subgroup (Perm ι)) → ℕ := fun l => if l = i then 2 * bsz (P : Subgroup (Perm ι)) i else if l = j then 0 else bsz (P : Subgroup (Perm ι)) l
  have split : ∀ φ : Orb (P : Subgroup (Perm ι)) → ℕ, ∑ l, φ l = φ i + φ j + ∑ l ∈ (univ.erase i).erase j, φ l := by
    intro φ
    rw [← Finset.add_sum_erase univ φ (mem_univ i),
      ← Finset.add_sum_erase _ φ (mem_erase.2 ⟨Ne.symm hne, mem_univ j⟩), add_assoc]
  have rest : ∀ φ ψ : Orb (P : Subgroup (Perm ι)) → ℕ, (∀ l, l ≠ i → l ≠ j → φ l = ψ l) →
      ∑ l ∈ (univ.erase i).erase j, φ l = ∑ l ∈ (univ.erase i).erase j, ψ l := by
    intro φ ψ hφ
    refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨hlj, hl'⟩ := mem_erase.1 hl
    exact hφ l (mem_erase.1 hl').1 hlj
  have hfi : f i = 2 * bsz (P : Subgroup (Perm ι)) i := by simp [f]
  have hfj : f j = 0 := by simp [f, Ne.symm hne]
  have hfl : ∀ l, l ≠ i → l ≠ j → f l = bsz (P : Subgroup (Perm ι)) l := by intro l h1 h2; simp [f, h1, h2]
  have hsumf : ∑ l, f l = Fintype.card ι := by
    rw [← sum_bsz (P : Subgroup (Perm ι)), split f, split (bsz (P : Subgroup (Perm ι))), rest f (bsz (P : Subgroup (Perm ι))) hfl, hfi, hfj, ← hij]; ring
  have hdvd : (∏ l, (f l).factorial) ∣ (Fintype.card ι).factorial := by
    rw [← hsumf]; exact Nat.prod_factorial_dvd_factorial_sum _ _
  have hle := (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.2 fun i _ =>
    Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).2 hdvd 2
  rw [Nat.factorization_prod (fun i _ => Nat.factorial_ne_zero _), Finset.sum_apply'] at hle
  have hv : ∀ l, (bsz (P : Subgroup (Perm ι)) l).factorial.factorization 2 = bsz (P : Subgroup (Perm ι)) l - 1 := by
    intro l; obtain ⟨m, hm⟩ := bsz_pow2 P l; rw [hm, v2_factorial_two_pow]
  have hvi : (f i).factorial.factorization 2 = 2 * bsz (P : Subgroup (Perm ι)) i - 1 := by
    rw [hfi, hm, ← pow_succ', v2_factorial_two_pow]
  have hvj : (f j).factorial.factorization 2 = 0 := by rw [hfj]; simp
  have hsplit := split (fun l => (f l).factorial.factorization 2)
  rw [rest _ (fun l => (bsz (P : Subgroup (Perm ι)) l).factorial.factorization 2) (fun l h1 h2 => by simp only [hfl l h1 h2]),
    hvi, hvj] at hsplit
  have hsplit2 := split (fun l => (bsz (P : Subgroup (Perm ι)) l).factorial.factorization 2)
  simp only [hv] at hsplit2
  have hpos : ∀ l, 1 ≤ bsz (P : Subgroup (Perm ι)) l := fun l => bsz_pos (P : Subgroup (Perm ι)) l
  have hsum1 : ∑ l, (bsz (P : Subgroup (Perm ι)) l - 1) + Fintype.card (Orb (P : Subgroup (Perm ι))) = Fintype.card ι := by
    rw [← sum_bsz (P : Subgroup (Perm ι)), Finset.card_univ.symm, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => Nat.sub_add_cancel (bsz_pos (P : Subgroup (Perm ι)) l)
  have heq := v2_eq P
  have h1 := hpos i
  have h2 := hpos j
  simp only [hv] at hsplit
  omega

/-- the extremal step of the weighted-mean argument -/
lemma extremal_step (H : Subgroup (Perm ι)) (g : Perm ι) (w : Orb H → ℚ) (m : ℚ)
    (heq : ∀ i, (bsz H i : ℚ) * w i + ∑ j, (Nm H g i j : ℚ) * w j = 0)
    (hm : ∀ j, -m ≤ w j) (i : Orb H) (hi : w i = m) (j : Orb H) (hN : Nm H g i j ≠ 0) :
    w j = -m := by
  have hsum : ∑ j, (Nm H g i j : ℚ) * (m + w j) = 0 := by
    have hr : (∑ j, (Nm H g i j : ℚ)) = bsz H i := by exact_mod_cast Nm_row H g i
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hr]
    rw [mul_comm, ← hi]; linarith [heq i]
  have hnn : ∀ j ∈ univ, 0 ≤ (Nm H g i j : ℚ) * (m + w j) :=
    fun j _ => mul_nonneg (Nat.cast_nonneg _) (by linarith [hm j])
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum j (mem_univ _)
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (by exact_mod_cast h) hN
  · linarith

/-- **`det (S + N) ≠ 0`** for a Sylow `2`-subgroup. -/
theorem cosetMat_det_ne (P : Sylow 2 (Perm ι)) (g : Perm ι) :
    det (cosetMat (P : Subgroup (Perm ι)) g) ≠ 0 := by
  intro h0
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 h0
  have heq : ∀ i, (bsz (P : Subgroup (Perm ι)) i : ℚ) * v i +
      ∑ j, (Nm (P : Subgroup (Perm ι)) g i j : ℚ) * v j = 0 := by
    intro i
    have := congrFun hv i
    simp only [mulVec, dotProduct, cosetMat_apply, add_mul, Finset.sum_add_distrib, ite_mul,
      zero_mul, Finset.sum_ite_eq, mem_univ, if_true, Pi.zero_apply] at this
    exact this
  have hne : (univ : Finset (Orb (P : Subgroup (Perm ι)))).Nonempty := by
    obtain ⟨i, -⟩ : ∃ i, v i ≠ 0 := by
      by_contra h; push Not at h; exact hv0 (funext h)
    exact ⟨i, mem_univ _⟩
  set m := univ.sup' hne (fun i => |v i|) with hmdef
  have hle : ∀ j, |v j| ≤ m := fun j => Finset.le_sup' (fun i => |v i|) (mem_univ j)
  obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_eq_sup' hne (fun i => |v i|)
  have hmpos : 0 < m := by
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra h; push Not at h; exact hv0 (funext h)
    exact lt_of_lt_of_le (abs_pos.2 hi) (hle i)
  have hlo : ∀ j, -m ≤ v j := fun j => (abs_le.1 (hle j)).1
  have hlo' : ∀ j, -m ≤ -v j := fun j => by linarith [(abs_le.1 (hle j)).2]
  have heq' : ∀ i, (bsz (P : Subgroup (Perm ι)) i : ℚ) * (-v i) +
      ∑ j, (Nm (P : Subgroup (Perm ι)) g i j : ℚ) * (-v j) = 0 := by
    intro i; simp only [mul_neg, Finset.sum_neg_distrib]; linarith [heq i]
  set Ip := univ.filter fun i => v i = m
  set Im := univ.filter fun i => v i = -m
  -- from `Ip`, every `N`-neighbour is in `Im`, and conversely
  have stepP : ∀ i ∈ Ip, ∀ j, Nm (P : Subgroup (Perm ι)) g i j ≠ 0 → j ∈ Im := by
    intro i hi j hN
    exact mem_filter.2 ⟨mem_univ _, extremal_step _ g v m heq hlo i (mem_filter.1 hi).2 j hN⟩
  have stepM : ∀ i ∈ Im, ∀ j, Nm (P : Subgroup (Perm ι)) g i j ≠ 0 → j ∈ Ip := by
    intro i hi j hN
    have := extremal_step _ g (fun k => -v k) m heq' hlo' i (by simp [(mem_filter.1 hi).2]) j hN
    exact mem_filter.2 ⟨mem_univ _, by linarith⟩
  -- a row with positive sum has a nonzero entry
  have hasN : ∀ i, ∃ j, Nm (P : Subgroup (Perm ι)) g i j ≠ 0 := by
    intro i; by_contra h; push Not at h
    have := Nm_row (P : Subgroup (Perm ι)) g i
    simp only [h, Finset.sum_const_zero] at this
    exact (bsz_pos _ i).ne this
  -- the sums over `Ip` and `Im`
  have hPM : ∀ (A B : Finset (Orb (P : Subgroup (Perm ι)))),
      (∀ i ∈ A, ∀ j, Nm (P : Subgroup (Perm ι)) g i j ≠ 0 → j ∈ B) →
      ∑ i ∈ A, bsz (P : Subgroup (Perm ι)) i ≤ ∑ j ∈ B, bsz (P : Subgroup (Perm ι)) j := by
    intro A B hAB
    calc ∑ i ∈ A, bsz (P : Subgroup (Perm ι)) i
        = ∑ i ∈ A, ∑ j ∈ B, Nm (P : Subgroup (Perm ι)) g i j := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [← Nm_row]
          symm
          refine Finset.sum_subset (subset_univ B) fun j _ hj => ?_
          by_contra hN; exact hj (hAB i hi j hN)
      _ = ∑ j ∈ B, ∑ i ∈ A, Nm (P : Subgroup (Perm ι)) g i j := Finset.sum_comm
      _ ≤ ∑ j ∈ B, ∑ i, Nm (P : Subgroup (Perm ι)) g i j :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum_of_subset (subset_univ A)
      _ = ∑ j ∈ B, bsz (P : Subgroup (Perm ι)) j :=
          Finset.sum_congr rfl fun j _ => Nm_col _ g j
  have hsumeq : ∑ i ∈ Ip, bsz (P : Subgroup (Perm ι)) i = ∑ j ∈ Im, bsz (P : Subgroup (Perm ι)) j :=
    le_antisymm (hPM Ip Im stepP) (hPM Im Ip stepM)
  -- exponents
  choose e he using bsz_pow2 P
  have hdisj : Disjoint Ip Im := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    have := (mem_filter.1 hi).2.symm.trans (mem_filter.1 hi').2
    linarith
  have hinj : Function.Injective e := by
    intro a b hab
    exact bsz_inj P a b (by rw [he a, he b, hab])
  have hIp := pow2_sum_eq_empty Ip Im e hinj hdisj (by simpa only [he] using hsumeq)
  have hIm := pow2_sum_eq_empty Im Ip e hinj hdisj.symm
    (by simpa only [he] using hsumeq.symm)
  -- but one of them contains `i0`
  rcases abs_choice (v i0) with h | h
  · have : i0 ∈ Ip := mem_filter.2 ⟨mem_univ _, by rw [← h]; exact hi0.symm⟩
    rw [hIp] at this; simp at this
  · have : i0 ∈ Im := mem_filter.2 ⟨mem_univ _, by linarith⟩
    rw [hIm] at this; simp at this

end

end ECI
