import Target

namespace BkmReconstruction

open Polynomial Matrix

private noncomputable def low {n k : ℕ} (v : Fin (n+k) → ℝ) : Polynomial ℝ :=
  ∑ j : Fin n, C (v (Fin.castAdd k j)) * X ^ (n-1-j.val)

private noncomputable def high {n k : ℕ} (v : Fin (n+k) → ℝ) : Polynomial ℝ :=
  ∑ j : Fin k, C (v (Fin.natAdd n j)) * X ^ j.val

private theorem coeff_low {n k : ℕ} (v : Fin (n+k) → ℝ) (j : Fin n) :
    (low v).coeff (n-1-j.val) = v (Fin.castAdd k j) := by
  classical
  rw [low, finsetSum_coeff, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [coeff_C_mul_X_pow, ite_eq_right]
    intro he
    apply hij
    apply Fin.ext
    omega
  · simp

private theorem coeff_high {n k : ℕ} (v : Fin (n+k) → ℝ) (j : Fin k) :
    (high v).coeff j.val = v (Fin.natAdd n j) := by
  classical
  rw [high, finsetSum_coeff, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [show j.val ≠ i.val from fun h => hij (Fin.ext h.symm)]
  · simp

private theorem low_degree {n k : ℕ} (hn : 0 < n) (v : Fin (n+k) → ℝ) :
    (low v).natDegree < n := by
  apply Nat.lt_of_le_pred hn
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow, Nat.pred_eq_sub_one]; have := j.isLt; omega)

private theorem high_degree {n k : ℕ} (hk : 0 < k) (v : Fin (n+k) → ℝ) :
    (high v).natDegree < k := by
  apply Nat.lt_of_le_pred hk
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow, Nat.pred_eq_sub_one]; have := j.isLt; omega)

private theorem bounded_coeff_ext {d : ℕ} (p q : Polynomial ℝ)
    (hp : p.natDegree < d) (hq : q.natDegree < d) (h : ∀ i : Fin d, p.coeff i = q.coeff i) :
    p = q := by
  ext i
  by_cases hi : i < d
  · exact h ⟨i,hi⟩
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i),
        coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < i)]

private theorem reconstruct {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (m W c : Polynomial ℝ) (_hm : m ≠ 0) (hmd : m.natDegree ≤ n)
    (hW : IsMonicOfDegree W k) (hc : IsMonicOfDegree c (n+k))
    (hcop : IsCoprime m W) :
    let A : Matrix (Fin (n+k)) (Fin (n+k)) ℝ := fun r j =>
      if j.val < n then (X^(n-1-j.val)*W).coeff r.val
      else (-(m*X^(j.val-n))).coeff r.val
    let b : Fin (n+k) → ℝ := fun r => (c-X^n*W).coeff r.val
    let d : Fin (n+k) → ℝ := fun j => (A.updateCol j b).det / A.det
    A.det ≠ 0 ∧ (X^n+low d)*W - m*high d = c := by
  classical
  dsimp only
  let A : Matrix (Fin (n+k)) (Fin (n+k)) ℝ := fun r j =>
    if j.val < n then (X^(n-1-j.val)*W).coeff r.val
    else (-(m*X^(j.val-n))).coeff r.val
  let b : Fin (n+k) → ℝ := fun r => (c-X^n*W).coeff r.val
  let L (v : Fin (n+k) → ℝ) := low v*W - m*high v
  have hWd : W.natDegree = k := hW.natDegree_eq
  have hW0 : W ≠ 0 := hW.monic.ne_zero
  have hL (v : Fin (n+k) → ℝ) : (L v).natDegree < n+k := by
    unfold L
    apply (natDegree_sub_le _ _).trans_lt
    apply max_lt
    · exact natDegree_mul_le.trans_lt (by rw [hWd]; have := low_degree hn v; omega)
    · exact natDegree_mul_le.trans_lt (by have := high_degree hk v; omega)
  have hav (v : Fin (n+k) → ℝ) (r : Fin (n+k)) : (A *ᵥ v) r = (L v).coeff r.val := by
    unfold L low high
    rw [coeff_sub, Finset.sum_mul, Finset.mul_sum, finsetSum_coeff, finsetSum_coeff]
    change (∑ j : Fin (n+k), A r j * v j) = _
    rw [Fin.sum_univ_add]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      simp only [A, Fin.val_castAdd, j.isLt, ite_true]
      rw [mul_assoc, coeff_C_mul, mul_comm]
    · rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have hj : ¬ n + j.val < n := by omega
      simp only [A, Fin.val_natAdd, hj, ite_false, Nat.add_sub_cancel_left, coeff_neg]
      rw [← mul_assoc, mul_comm m (C _), mul_assoc, coeff_C_mul, neg_mul, mul_comm]
  have hkernel (v : Fin (n+k) → ℝ) (hv : A *ᵥ v = 0) : v = 0 := by
    have hzero : L v = 0 :=
      bounded_coeff_ext _ _ (hL v) (by simp; omega) fun r => by
        rw [← hav, hv]
        rfl
    have heq : low v*W = m*high v := sub_eq_zero.mp hzero
    have hdiv : W ∣ m*high v := ⟨low v, by rw [← heq, mul_comm]⟩
    have hhigh : high v = 0 := by
      apply eq_zero_of_dvd_of_natDegree_lt (hcop.symm.dvd_of_dvd_mul_left hdiv)
      rw [hWd]
      exact high_degree hk v
    have hlow : low v = 0 := by
      rw [hhigh, mul_zero] at heq
      exact (mul_eq_zero.mp heq).resolve_right hW0
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa [hlow] using (coeff_low v i).symm
    · simpa [hhigh] using (coeff_high v i).symm
  have hinj : Function.Injective A.mulVec := by
    intro v y h
    have he : A *ᵥ (v-y) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
    exact sub_eq_zero.mp (hkernel _ he)
  have hAd : A.det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj))
  let d : Fin (n+k) → ℝ := fun j => (A.updateCol j b).det / A.det
  have hd : d = A.det⁻¹ • A.cramer b := by
    funext j
    simp [d, Matrix.cramer_apply, div_eq_mul_inv, mul_comm]
  have hsolve : A *ᵥ d = b := by
    rw [hd, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hAd, one_smul]
  have hc' : IsMonicOfDegree (X ^ n * W) (n+k) :=
    IsMonicOfDegree.mul ⟨by simp, monic_X_pow n⟩ hW
  have hb : (c-X^n*W).natDegree < n+k := hc.natDegree_sub_lt (by omega) hc'
  have hpoly : L d = c-X^n*W :=
    bounded_coeff_ext _ _ (hL d) hb fun r => by rw [← hav, hsolve]
  refine ⟨hAd, ?_⟩
  change (X^n+low d)*W - m*high d = c
  rw [add_mul, add_sub_assoc, show low d*W-m*high d = L d from rfl, hpoly]
  abel

theorem ambient_reconstruction : wishpool_target_prop := by
  classical
  unfold wishpool_target_prop
  intro N n a x q m c hN hn _ _ _ hm hmd hcm hcd
  dsimp only
  intro hw hcop
  let w : Polynomial ℝ :=
    ∑ α : Fin (N+1), C ((x α)^2) *
      ∏ β ∈ Finset.univ.erase α, (X - C (a β))
  change w = (∏ i : Fin N, (X - C (q i))) at hw
  have hw0 : w.Monic := hw ▸ monic_prod_X_sub_C q Finset.univ
  have hwd : w.natDegree = N := by rw [hw, natDegree_finsetProd_X_sub_C_eq_card]; simp
  have hW : IsMonicOfDegree (w^2) (2*N) := ⟨by simp [hwd],hw0.pow 2⟩
  have hc : IsMonicOfDegree c (n+2*N) := ⟨by omega,hcm⟩
  let A : Matrix (Fin (n+2*N)) (Fin (n+2*N)) ℝ := fun r j =>
    if j.val < n then (X^(n-1-j.val)*w^2).coeff r.val
    else (-(m*X^(j.val-n))).coeff r.val
  let b : Fin (n+2*N) → ℝ := fun r => (c-X^n*w^2).coeff r.val
  let d (k : ℕ) : ℝ :=
    Matrix.det (fun (r j : Fin (n+2*N)) => if j.val = k then b r else A r j) / Matrix.det A
  let v : Fin (n+2*N) → ℝ := fun j => (A.updateCol j b).det / A.det
  have hv (j : Fin (n+2*N)) : d j.val = v j := by
    have hmat : (fun (r i : Fin (n+2*N)) => if i.val = j.val then b r else A r i) =
        A.updateCol j b := by
      ext r i
      simp [Matrix.updateCol_apply, ← Fin.val_inj]
    unfold d v
    rw [hmat]
  have hlow : low v = -(∑ j : Fin n, C (-d j.val) * X^(n-1-j.val)) := by
    rw [low, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_neg, neg_mul, neg_neg]
    rw [← hv]
    rfl
  have hhigh : high v = ∑ j : Fin (2*N), C (d (n+j.val)) * X^j.val := by
    unfold high
    apply Finset.sum_congr rfl
    intro j _
    rw [← hv]
    rfl
  obtain ⟨hdet, hpol⟩ := reconstruct hn (by omega : 0 < 2*N) m (w^2) c hm hmd hW hc (hcop.pow_right)
  change A.det ≠ 0 at hdet
  change (X^n+low v)*w^2-m*high v = c at hpol
  rw [hlow, hhigh, ← sub_eq_add_neg] at hpol
  exact ⟨hdet,hpol⟩

end BkmReconstruction
