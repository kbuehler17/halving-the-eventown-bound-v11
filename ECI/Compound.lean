import ECI.CauchyBinet
import ECI.Minors

/-!
# Compound matrices indexed by functions `Fin k → ι`

`cpd k A f h = det (A.submatrix f h)`. Then `cpd k A * cpd k B = k! • cpd k (A * B)`
(symmetrised Cauchy–Binet), `cpd k Aᵀ = (cpd k A)ᵀ`, and
`∑ k ≤ n, trace (cpd k A) / k! = det (1 + A)`.
-/

open Matrix BigOperators Finset Equiv

set_option linter.unusedSectionVars false

namespace ECI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the `k`-th compound, indexed by all functions `Fin k → ι` -/
noncomputable def cpd (k : ℕ) (A : Matrix ι ι ℚ) : Matrix (Fin k → ι) (Fin k → ι) ℚ :=
  fun f h => det (A.submatrix f h)

lemma cpd_mul (k : ℕ) (A B : Matrix ι ι ℚ) :
    cpd k A * cpd k B = ((k.factorial : ℚ)) • cpd k (A * B) := by
  ext f h
  simp only [Matrix.mul_apply, cpd, Matrix.smul_apply, smul_eq_mul]
  have := sum_det_rows_mul (κ := Fin k) (Matrix.of fun i j => A (f j) i)
    (Matrix.of fun i j => B i (h j))
  simp only [Fintype.card_fin] at this
  have e1 : ∀ u : Fin k → ι, det (A.submatrix f u) = det (rows (Matrix.of fun i j => A (f j) i) u) := by
    intro u; rw [← det_transpose]; rfl
  have e2 : ∀ u : Fin k → ι, det (B.submatrix u h) = det (rows (Matrix.of fun i j => B i (h j)) u) := by
    intro u; rfl
  simp_rw [e1, e2, this]
  congr 2

lemma cpd_transpose (k : ℕ) (A : Matrix ι ι ℚ) : cpd k Aᵀ = (cpd k A)ᵀ := by
  ext f h; simp only [cpd, transpose_apply]; rw [← det_transpose]; rfl


lemma det_submatrix_eq_zero_of_not_inj (k : ℕ) (A : Matrix ι ι ℚ) (f : Fin k → ι)
    (hf : ¬ Function.Injective f) : det (A.submatrix f f) = 0 := by
  simp only [Function.Injective, not_forall] at hf
  obtain ⟨i, j, hij, hne⟩ := hf
  exact det_zero_of_row_eq hne (by ext c; simp [hij])

/-- the equivalence `Fin k ≃ image f` of an injective `f` -/
noncomputable def injEquiv {k : ℕ} (f : Fin k → ι) (hf : Function.Injective f) :
    Fin k ≃ (univ.image f : Finset ι) :=
  Equiv.ofBijective (fun i => ⟨f i, mem_image_of_mem f (mem_univ i)⟩)
    ⟨fun a b hab => hf (congrArg Subtype.val hab),
     fun ⟨y, hy⟩ => by obtain ⟨a, -, rfl⟩ := mem_image.1 hy; exact ⟨a, rfl⟩⟩

lemma det_submatrix_equiv (k : ℕ) (A : Matrix ι ι ℚ) (s : Finset ι) (e : Fin k ≃ s) :
    det (A.submatrix (Subtype.val ∘ e) (Subtype.val ∘ e)) = pminor A s := by
  rw [pminor, show A.submatrix (Subtype.val ∘ e) (Subtype.val ∘ e) =
    (A.submatrix (Subtype.val : s → ι) Subtype.val).submatrix e e from rfl, det_submatrix_equiv_self]

lemma det_submatrix_inj (k : ℕ) (A : Matrix ι ι ℚ) (f : Fin k → ι) (hf : Function.Injective f) :
    det (A.submatrix f f) = pminor A (univ.image f) := by
  rw [← det_submatrix_equiv k A _ (injEquiv f hf)]; rfl

lemma card_fiber (k : ℕ) (s : Finset ι) (hs : s.card = k) :
    ((univ.filter (fun f : Fin k → ι => Function.Injective f)).filter
      (fun f => univ.image f = s)).card = k.factorial := by
  have : ((univ.filter (fun f : Fin k → ι => Function.Injective f)).filter
      (fun f => univ.image f = s)).card = (univ : Finset (Fin k ≃ s)).card := by
    refine Finset.card_bij' (fun f hf => (injEquiv f (mem_filter.1 (mem_filter.1 hf).1).2).trans
        (Equiv.subtypeEquivRight (fun y => by rw [(mem_filter.1 hf).2])))
      (fun e _ => Subtype.val ∘ e) ?_ ?_ ?_ ?_
    · intro f hf; exact mem_univ _
    · intro e _
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨Subtype.val_injective.comp e.injective, ?_⟩
      ext y; constructor
      · intro hy; obtain ⟨a, -, rfl⟩ := mem_image.1 hy; exact (e a).2
      · intro hy; exact mem_image.2 ⟨e.symm ⟨y, hy⟩, mem_univ _, by simp⟩
    · intro f hf; ext i; rfl
    · intro e _; ext i; rfl
  rw [this, card_univ, Fintype.card_equiv (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, hs])).symm, Fintype.card_fin]

lemma trace_cpd (k : ℕ) (A : Matrix ι ι ℚ) :
    trace (cpd k A) = (k.factorial : ℚ) * ∑ s ∈ powersetCard k univ, pminor A s := by
  have h1 : trace (cpd k A) = ∑ f ∈ univ.filter (fun f : Fin k → ι => Function.Injective f),
      det (A.submatrix f f) := by
    rw [trace, Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs with h
    · rfl
    · exact det_submatrix_eq_zero_of_not_inj k A f h
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := fun f => univ.image f)
    (t := powersetCard k univ) ?_, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.sum_congr rfl (g := fun _ => pminor A s) (fun f hf => by
      rw [det_submatrix_inj k A f (mem_filter.1 (mem_filter.1 hf).1).2, (mem_filter.1 hf).2]),
      Finset.sum_const, card_fiber k s (mem_powersetCard.1 hs).2, nsmul_eq_mul]
  · intro f hf
    simp only [mem_powersetCard, subset_univ, true_and]
    rw [card_image_of_injective _ (mem_filter.1 hf).2, card_univ, Fintype.card_fin]

lemma det_one_add_eq_sum_trace_cpd (A : Matrix ι ι ℚ) :
    det (1 + A) = ∑ k ∈ range (Fintype.card ι + 1), trace (cpd k A) / (k.factorial : ℚ) := by
  have h := det_one_add_smul_eq_sum A (1 : ℚ)
  simp only [one_smul, one_pow, one_mul] at h
  rw [h, ← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Finset ι)))
    (t := range (Fintype.card ι + 1)) (g := Finset.card)
    (fun s _ => mem_range.2 (Nat.lt_succ_of_le (card_le_univ s)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [trace_cpd, mul_div_cancel_left₀ _ (by exact_mod_cast k.factorial_ne_zero),
    powersetCard_eq_filter, powerset_univ]

end ECI
