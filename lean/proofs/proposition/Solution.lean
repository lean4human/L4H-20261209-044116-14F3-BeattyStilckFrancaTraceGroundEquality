-- trureturing-ref: 150fa8326d7ceb83d193426db10090878718f520
import Target
import D5.S3.Quantum.QuantumChannels.CouplingWassersteinEquality

open D5.S3.Quantum.QuantumChannels

private theorem traceGroundWasserstein_eq {n : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) :
    traceGroundWasserstein ρ σ = CouplingWassersteinTriangleRefutation.wasserstein ρ σ := by
  unfold traceGroundWasserstein CouplingWassersteinTriangleRefutation.wasserstein
  congr 1
  ext c
  constructor
  · rintro ⟨Q, hQ⟩
    let P : CouplingWassersteinTriangleRefutation.Plan ρ σ :=
      ⟨Q.weight, Q.nonneg, Q.source, Q.target, Q.left, Q.right, Q.mass⟩
    exact ⟨P, hQ⟩
  · rintro ⟨P, hP⟩
    let Q : TraceGroundPlan ρ σ :=
      ⟨P.weight, P.nonneg, P.source, P.target, P.left, P.right, P.mass⟩
    exact ⟨Q, hP⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro n ρ σ hn hρ hρtr hσ hσtr
  rw [traceGroundWasserstein_eq]
  exact CouplingWassersteinEquality.wasserstein_eq_traceNorm_iff hn hρ hρtr hσ hσtr
