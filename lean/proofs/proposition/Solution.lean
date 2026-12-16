import Target
import BkmReconstruction

open Polynomial BkmReconstruction

theorem wishpool_solution : wishpool_target_prop := by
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
