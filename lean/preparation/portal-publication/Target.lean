import Mathlib

open scoped BigOperators ComplexOrder

def wishpool_target_prop : Prop :=
  let transposeOutput {ι ο : Type}
      (X : Matrix (ι × ο) (ι × ο) ℂ) : Matrix (ι × ο) (ι × ο) ℂ :=
    fun p q => X (p.1, q.2) (q.1, p.2)
  let traceInput {ι ο : Type} [Fintype ι]
      (X : Matrix (ι × ο) (ι × ο) ℂ) : Matrix ο ο ℂ :=
    fun b bAlt => ∑ a : ι, X (a, b) (a, bAlt)
  let traceOutput {ι ο : Type} [Fintype ο]
      (X : Matrix (ι × ο) (ι × ο) ℂ) : Matrix ι ι ℂ :=
    fun a aAlt => ∑ b : ο, X (a, b) (aAlt, b)
  let pptValue {ι ο : Type} [Fintype ι] [Fintype ο] [DecidableEq ι] [DecidableEq ο]
      (J : Matrix (ι × ο) (ι × ο) ℂ) : ℝ :=
    sSup {r : ℝ | ∃ X : Matrix (ι × ο) (ι × ο) ℂ,
      X.PosSemidef ∧ (transposeOutput X).PosSemidef ∧
      traceInput X = (1 : Matrix ο ο ℂ) ∧ r = (Matrix.trace (J * X)).re}
  let tensorChoi {ι₁ ο₁ ι₂ ο₂ : Type}
      (J : Matrix (ι₁ × ο₁) (ι₁ × ο₁) ℂ)
      (K : Matrix (ι₂ × ο₂) (ι₂ × ο₂) ℂ) :
      Matrix ((ι₁ × ι₂) × (ο₁ × ο₂)) ((ι₁ × ι₂) × (ο₁ × ο₂)) ℂ :=
    fun p q =>
      J (p.1.1, p.2.1) (q.1.1, q.2.1) * K (p.1.2, p.2.2) (q.1.2, q.2.2)
  ∀ (a₁ b₁ a₂ b₂ : ℕ), 0 < a₁ → 0 < b₁ → 0 < a₂ → 0 < b₂ →
    ∀ (J : Matrix (Fin a₁ × Fin b₁) (Fin a₁ × Fin b₁) ℂ)
      (K : Matrix (Fin a₂ × Fin b₂) (Fin a₂ × Fin b₂) ℂ),
      J.PosSemidef → traceOutput J = (1 : Matrix (Fin a₁) (Fin a₁) ℂ) →
      K.PosSemidef → traceOutput K = (1 : Matrix (Fin a₂) (Fin a₂) ℂ) →
      ((transposeOutput J).PosSemidef ∨ (transposeOutput K).PosSemidef) →
      pptValue (tensorChoi J K) = pptValue J * pptValue K
