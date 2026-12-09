import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.Analysis.Matrix.Spectrum

open Matrix
open scoped ComplexOrder MatrixOrder

def traceGroundUnitVector (n : ℕ) := {v : Fin n → ℂ // ∑ i, Complex.normSq (v i) = 1}

noncomputable def traceGroundProjector {n : ℕ} (v : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.vecMulVec v (star v)

noncomputable def traceGroundDistance {n : ℕ} (u v : traceGroundUnitVector n) : ℝ :=
  Real.sqrt (1 - Complex.normSq (∑ i, star (u.val i) * v.val i))

/-- A countable coupling, with weights zero where the index is unused. -/
structure TraceGroundPlan {n : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) where
  weight : ℕ → ℝ
  nonneg : ∀ j, 0 ≤ weight j
  source : ℕ → traceGroundUnitVector n
  target : ℕ → traceGroundUnitVector n
  left : HasSum (fun j => (weight j : ℂ) • traceGroundProjector (source j).val) ρ
  right : HasSum (fun j => (weight j : ℂ) • traceGroundProjector (target j).val) σ
  mass : HasSum weight 1

noncomputable def traceGroundWasserstein {n : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  sInf {c | ∃ Q : TraceGroundPlan ρ σ,
    (∑' j, Q.weight j * traceGroundDistance (Q.source j) (Q.target j)) = c}

noncomputable def traceGroundHalfTraceNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  RCLike.re (CFC.sqrt (Aᴴ * A)).trace / 2

/-- The span of eigenvectors whose eigenvalues satisfy the given sign condition. -/
noncomputable def traceGroundSpectralSubspace {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (select : ℝ → Prop) : Submodule ℂ (Fin n → ℂ) :=
  Submodule.span ℂ ((fun i => (hA.eigenvectorBasis i).ofLp) '' {i | select (hA.eigenvalues i)})

noncomputable def traceGroundBlend {n : ℕ} (a b : ℝ) (u v : traceGroundUnitVector n) : Fin n → ℂ :=
  (a : ℂ) • u.val + (b : ℂ) • v.val

def traceGroundCertificate {n : ℕ} {ρ σ : Matrix (Fin n) (Fin n) ℂ}
    (hΔ : (ρ - σ).IsHermitian) : Prop :=
  ∃ (R : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (w t : Fin m → ℝ)
    (u v : Fin m → traceGroundUnitVector n),
    R.PosSemidef ∧
    (∀ i, 0 < w i ∧ 0 < t i ∧ t i ≤ 1 ∧
      (u i).val ∈ traceGroundSpectralSubspace hΔ (fun x => 0 < x) ∧
      (v i).val ∈ traceGroundSpectralSubspace hΔ (fun x => x < 0)) ∧
    (let a (i : Fin m) := Real.sqrt ((1 + t i) / 2)
     let b (i : Fin m) := Real.sqrt ((1 - t i) / 2)
     ρ = R + ∑ i, (w i : ℂ) • traceGroundProjector (traceGroundBlend (a i) (b i) (u i) (v i))) ∧
    (let a (i : Fin m) := Real.sqrt ((1 + t i) / 2)
     let b (i : Fin m) := Real.sqrt ((1 - t i) / 2)
     σ = R + ∑ i, (w i : ℂ) • traceGroundProjector (traceGroundBlend (b i) (a i) (u i) (v i)))

/-- Equality in Eq. (62) for order one and the normalized pure-state trace ground. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (ρ σ : Matrix (Fin n) (Fin n) ℂ),
    0 < n → ∀ (hρ : ρ.PosSemidef), ρ.trace = 1 →
      ∀ (hσ : σ.PosSemidef), σ.trace = 1 →
        (traceGroundWasserstein ρ σ = traceGroundHalfTraceNorm (ρ - σ) ↔
          traceGroundCertificate (hρ.isHermitian.sub hσ.isHermitian))
