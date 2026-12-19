import Target

noncomputable def ae11_transposeOutput {ι ο : Type}
    (X : Matrix (ι × ο) (ι × ο) ℂ) : Matrix (ι × ο) (ι × ο) ℂ :=
  fun p q => X (p.1, q.2) (q.1, p.2)

noncomputable def ae11_traceInput {ι ο : Type} [Fintype ι]
    (X : Matrix (ι × ο) (ι × ο) ℂ) : Matrix ο ο ℂ :=
  fun b bAlt => ∑ a : ι, X (a, b) (a, bAlt)

noncomputable def ae11_traceOutput {ι ο : Type} [Fintype ο]
    (X : Matrix (ι × ο) (ι × ο) ℂ) : Matrix ι ι ℂ :=
  fun a aAlt => ∑ b : ο, X (a, b) (aAlt, b)

noncomputable def ae11_pptValue {ι ο : Type} [Fintype ι] [Fintype ο]
    [DecidableEq ι] [DecidableEq ο]
    (J : Matrix (ι × ο) (ι × ο) ℂ) : ℝ :=
  let : PartialOrder ℂ := Complex.partialOrder
  sSup {r : ℝ | ∃ X : Matrix (ι × ο) (ι × ο) ℂ,
    X.PosSemidef ∧ (ae11_transposeOutput X).PosSemidef ∧
    ae11_traceInput X = (1 : Matrix ο ο ℂ) ∧ r = (Matrix.trace (J * X)).re}

noncomputable def ae11_tensorChoi {ι₁ ο₁ ι₂ ο₂ : Type}
    (J : Matrix (ι₁ × ο₁) (ι₁ × ο₁) ℂ)
    (K : Matrix (ι₂ × ο₂) (ι₂ × ο₂) ℂ) :
    Matrix ((ι₁ × ι₂) × (ο₁ × ο₂)) ((ι₁ × ι₂) × (ο₁ × ο₂)) ℂ :=
  fun p q =>
    J (p.1.1, p.2.1) (q.1.1, q.2.1) * K (p.1.2, p.2.2) (q.1.2, q.2.2)

noncomputable def ae11_idTensor {ι ο : Type} [DecidableEq ι]
    (Y : Matrix ο ο ℂ) : Matrix (ι × ο) (ι × ο) ℂ :=
  fun p q => (if p.1 = q.1 then (1 : ℂ) else 0) * Y p.2 q.2

noncomputable def ae11_kron {ο₁ ο₂ : Type}
    (Y₁ : Matrix ο₁ ο₁ ℂ) (Y₂ : Matrix ο₂ ο₂ ℂ) :
    Matrix (ο₁ × ο₂) (ο₁ × ο₂) ℂ :=
  fun p q => Y₁ p.1 q.1 * Y₂ p.2 q.2

lemma ae11_posSemidef_add {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ}
    (hA : @Matrix.PosSemidef ι ℂ _ Complex.partialOrder _ A)
    (hB : @Matrix.PosSemidef ι ℂ _ Complex.partialOrder _ B) :
    @Matrix.PosSemidef ι ℂ _ Complex.partialOrder _ (A + B) := by
  let : PartialOrder ℂ := Complex.partialOrder
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA hB ⊢
  refine ⟨hA.1.add hB.1, fun x => ?_⟩
  have hval : star x ⬝ᵥ (A + B).mulVec x = star x ⬝ᵥ A.mulVec x + star x ⬝ᵥ B.mulVec x := by
    rw [Matrix.add_mulVec, dotProduct_add]
  rw [hval, Complex.le_def]
  rcases Complex.le_def.mp (hA.2 x) with ⟨hreA, himA⟩
  rcases Complex.le_def.mp (hB.2 x) with ⟨hreB, himB⟩
  simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im] at hreA himA hreB himB ⊢
  exact ⟨by linarith, by linarith⟩

lemma ae11_posSemidef_conjTranspose_mul_self {ι : Type*} [Fintype ι]
    (C : Matrix ι ι ℂ) :
    @Matrix.PosSemidef ι ℂ _ Complex.partialOrder _ (C.conjTranspose * C) := by
  let : PartialOrder ℂ := Complex.partialOrder
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_conjTranspose_mul_self C, fun x => ?_⟩
  have hval : star x ⬝ᵥ (C.conjTranspose * C).mulVec x =
      ∑ k : ι, (C.mulVec x k) * star (C.mulVec x k) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Pi.star_apply, Finset.mul_sum, Finset.sum_mul, star_sum, star_mul]
    calc ∑ i : ι, ∑ j : ι, ∑ k : ι, star (x i) * (star (C k i) * C k j * x j)
        = ∑ i : ι, ∑ k : ι, ∑ j : ι, star (x i) * (star (C k i) * C k j * x j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k : ι, ∑ i : ι, ∑ j : ι, star (x i) * (star (C k i) * C k j * x j) :=
          Finset.sum_comm
      _ = ∑ k : ι, ∑ i : ι, ∑ j : ι, C k j * x j * (star (x i) * star (C k i)) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by ring
  rw [hval, Complex.le_def]
  simp only [Complex.zero_re, Complex.zero_im, Complex.re_sum, Complex.im_sum]
  refine ⟨Finset.sum_nonneg fun k _ => ?_, (Finset.sum_eq_zero fun k _ => ?_).symm⟩
  · rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    positivity
  · rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_im]

lemma ae11_posSemidef_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    @Matrix.PosSemidef ι ℂ _ Complex.partialOrder _ (1 : Matrix ι ι ℂ) := by
  have : (1 : Matrix ι ι ℂ) = (1 : Matrix ι ι ℂ).conjTranspose * (1 : Matrix ι ι ℂ) := by
    simp
  rw [this]
  exact ae11_posSemidef_conjTranspose_mul_self 1

lemma ae11_exists_conjTranspose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : @Matrix.PosSemidef ι ℂ _ Complex.partialOrder _ A) :
    ∃ C : Matrix ι ι ℂ, A = C.conjTranspose * C := by
  let : PartialOrder ℂ := Complex.partialOrder
  let U : Matrix ι ι ℂ := (hA.1.eigenvectorUnitary : Matrix ι ι ℂ)
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i => ((Real.sqrt (hA.1.eigenvalues i) : ℝ) : ℂ))
  refine ⟨D * U.conjTranspose, ?_⟩
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc D.conjTranspose D, Matrix.diagonal_conjTranspose]
  have hD : Matrix.diagonal (star (fun i : ι => ((Real.sqrt (hA.1.eigenvalues i) : ℝ) : ℂ))) * D =
      Matrix.diagonal (RCLike.ofReal ∘ hA.1.eigenvalues) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_mul]
    rw [Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
  rw [hD, ← Matrix.mul_assoc]
  have hspec := hA.1.spectral_theorem
  simpa [U, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc, Matrix.star_eq_conjTranspose] using hspec

lemma ae11_posSemidef_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : @Matrix.PosSemidef ι ℂ _ Complex.partialOrder _ A) (i : ι) :
    0 ≤ (A i i).re ∧ (A i i).im = 0 := by
  let : PartialOrder ℂ := Complex.partialOrder
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (Pi.single i 1)
  have hval : star (Pi.single i (1 : ℂ)) ⬝ᵥ A.mulVec (Pi.single i 1) = A i i := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [hval] at h
  exact ⟨(Complex.le_def.mp h).1, (Complex.le_def.mp h).2.symm⟩

lemma ae11_posSemidef_trace_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ}
    (hA : @Matrix.PosSemidef ι ℂ _ Complex.partialOrder _ A)
    (hB : @Matrix.PosSemidef ι ℂ _ Complex.partialOrder _ B) :
    0 ≤ (Matrix.trace (A * B)).re ∧ (Matrix.trace (A * B)).im = 0 := by
  let : PartialOrder ℂ := Complex.partialOrder
  rcases ae11_exists_conjTranspose_mul_self hA with ⟨C, rfl⟩
  have hcyc : Matrix.trace (C.conjTranspose * C * B) = Matrix.trace (C * B * C.conjTranspose) := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_assoc]
  rw [hcyc]
  have hP : @Matrix.PosSemidef ι ℂ _ Complex.partialOrder _ (C * B * C.conjTranspose) := by
    have h1 := hB.conjTranspose_mul_mul_same C.conjTranspose
    simpa [Matrix.conjTranspose_conjTranspose] using h1
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Complex.im_sum]
  refine ⟨Finset.sum_nonneg fun i _ => (ae11_posSemidef_diag hP i).1,
    Finset.sum_eq_zero fun i _ => (ae11_posSemidef_diag hP i).2⟩

lemma ae11_posSemidef_real_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hA : @Matrix.PosSemidef ι ℂ _ Complex.partialOrder _ A) :
    @Matrix.PosSemidef ι ℂ _ Complex.partialOrder _ ((c : ℂ) • A) := by
  let : PartialOrder ℂ := Complex.partialOrder
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
      star_mul, Complex.star_def, Complex.conj_ofReal]
    have := congr_fun (congr_fun hA.1.eq i) j
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at this
    rw [this, mul_comm]
  · have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 x
    have hval : star x ⬝ᵥ ((c : ℂ) • A).mulVec x = (c : ℂ) * (star x ⬝ᵥ A.mulVec x) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Pi.star_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hval, Complex.le_def]
    rcases Complex.le_def.mp h with ⟨hre, him⟩
    simp only [Complex.zero_re, Complex.zero_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at hre him ⊢
    exact ⟨mul_nonneg hc hre, by rw [← him, mul_zero]⟩

lemma ae11_posSemidef_entry_norm_le_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : @Matrix.PosSemidef ι ℂ _ Complex.partialOrder _ A) (i j : ι) :
    ‖A i j‖ ≤ (Matrix.trace A).re := by
  let : PartialOrder ℂ := Complex.partialOrder
  rcases ae11_exists_conjTranspose_mul_self hA with ⟨C, hC⟩
  have htr : ∀ k : ι, (A k k).re = ∑ r : ι, ‖C r k‖ ^ 2 := by
    intro k
    rw [hC]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hij : ‖A i j‖ ≤ ∑ r : ι, ‖C r i‖ * ‖C r j‖ := by
    rw [hC, Matrix.mul_apply]
    calc ‖∑ r : ι, C.conjTranspose i r * C r j‖
        ≤ ∑ r : ι, ‖C.conjTranspose i r * C r j‖ := norm_sum_le _ _
      _ = ∑ r : ι, ‖C r i‖ * ‖C r j‖ := by
          refine Finset.sum_congr rfl fun r _ => ?_
          simp [Matrix.conjTranspose_apply]
  have hcs : (∑ r : ι, ‖C r i‖ * ‖C r j‖) ^ 2 ≤
      (∑ r : ι, ‖C r i‖ ^ 2) * (∑ r : ι, ‖C r j‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r => ‖C r i‖) (fun r => ‖C r j‖)
  have htr_nonneg : 0 ≤ (Matrix.trace A).re := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    exact Finset.sum_nonneg fun k _ => (ae11_posSemidef_diag hA k).1
  have hle_tr : ∀ k : ι, (A k k).re ≤ (Matrix.trace A).re := by
    intro k
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    exact Finset.single_le_sum (fun m _ => (ae11_posSemidef_diag hA m).1) (Finset.mem_univ k)
  have hsq : ‖A i j‖ ^ 2 ≤ (Matrix.trace A).re ^ 2 := by
    calc ‖A i j‖ ^ 2
        ≤ (∑ r : ι, ‖C r i‖ * ‖C r j‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hij 2
      _ ≤ (∑ r : ι, ‖C r i‖ ^ 2) * (∑ r : ι, ‖C r j‖ ^ 2) := hcs
      _ = (A i i).re * (A j j).re := by rw [← htr i, ← htr j]
      _ ≤ (Matrix.trace A).re * (Matrix.trace A).re :=
          mul_le_mul (hle_tr i) (hle_tr j) (ae11_posSemidef_diag hA j).1 htr_nonneg
      _ = (Matrix.trace A).re ^ 2 := (sq _).symm
  nlinarith [norm_nonneg (A i j)]

lemma ae11_posSemidef_tensorChoi {ι₁ ο₁ ι₂ ο₂ : Type}
    [Fintype ι₁] [Fintype ο₁] [Fintype ι₂] [Fintype ο₂]
    [DecidableEq ι₁] [DecidableEq ο₁] [DecidableEq ι₂] [DecidableEq ο₂]
    {A : Matrix (ι₁ × ο₁) (ι₁ × ο₁) ℂ} {B : Matrix (ι₂ × ο₂) (ι₂ × ο₂) ℂ}
    (hA : @Matrix.PosSemidef (ι₁ × ο₁) ℂ _ Complex.partialOrder _ A)
    (hB : @Matrix.PosSemidef (ι₂ × ο₂) ℂ _ Complex.partialOrder _ B) :
    @Matrix.PosSemidef ((ι₁ × ι₂) × (ο₁ × ο₂)) ℂ _ Complex.partialOrder _ (ae11_tensorChoi A B) := by
  rcases ae11_exists_conjTranspose_mul_self hA with ⟨C, rfl⟩
  rcases ae11_exists_conjTranspose_mul_self hB with ⟨D, rfl⟩
  have heq : ae11_tensorChoi (C.conjTranspose * C) (D.conjTranspose * D) =
      (ae11_tensorChoi C D).conjTranspose * ae11_tensorChoi C D := by
    ext p q
    simp only [ae11_tensorChoi, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type]
    have hmul : (∑ a₁ : ι₁, ∑ b₁ : ο₁, star (C (a₁, b₁) (p.1.1, p.2.1)) * C (a₁, b₁) (q.1.1, q.2.1)) *
        (∑ a₂ : ι₂, ∑ b₂ : ο₂, star (D (a₂, b₂) (p.1.2, p.2.2)) * D (a₂, b₂) (q.1.2, q.2.2)) =
        ∑ a₁ : ι₁, ∑ a₂ : ι₂, ∑ b₁ : ο₁, ∑ b₂ : ο₂,
          star (C (a₁, b₁) (p.1.1, p.2.1) * D (a₂, b₂) (p.1.2, p.2.2)) *
            (C (a₁, b₁) (q.1.1, q.2.1) * D (a₂, b₂) (q.1.2, q.2.2)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      simp only [star_mul]
      ring
    exact hmul
  rw [heq]
  exact ae11_posSemidef_conjTranspose_mul_self (ae11_tensorChoi C D)

lemma ae11_posSemidef_idTensor {ι ο : Type} [Fintype ι] [Fintype ο]
    [DecidableEq ι] [DecidableEq ο]
    {Y : Matrix ο ο ℂ} (hY : @Matrix.PosSemidef ο ℂ _ Complex.partialOrder _ Y) :
    @Matrix.PosSemidef (ι × ο) ℂ _ Complex.partialOrder _ (ae11_idTensor Y) := by
  rcases ae11_exists_conjTranspose_mul_self hY with ⟨C, rfl⟩
  have heq : ae11_idTensor (ι := ι) (C.conjTranspose * C) =
      (ae11_idTensor (ι := ι) C).conjTranspose * ae11_idTensor (ι := ι) C := by
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    simp only [ae11_idTensor, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    by_cases h : p1 = q1
    · subst h
      rw [Finset.sum_eq_single p1]
      · simp only [↓reduceIte, one_mul]
      · intro i _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ p1) hm
    · simp only [h, ↓reduceIte, zero_mul]
      symm
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases hi : i = p1
      · subst hi; simp [h]
      · simp [hi]
  rw [heq]
  exact ae11_posSemidef_conjTranspose_mul_self (ae11_idTensor (ι := ι) C)

lemma ae11_trace_transposeOutput_mul {ι ο : Type} [Fintype ι] [Fintype ο]
    (A B : Matrix (ι × ο) (ι × ο) ℂ) :
    Matrix.trace (ae11_transposeOutput A * B) = Matrix.trace (A * ae11_transposeOutput B) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ae11_transposeOutput,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext a₂; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

lemma ae11_trace_idTensor_mul {ι ο : Type} [Fintype ι] [Fintype ο] [DecidableEq ι]
    (Y : Matrix ο ο ℂ) (X : Matrix (ι × ο) (ι × ο) ℂ) :
    Matrix.trace (ae11_idTensor Y * X) = Matrix.trace (Y * ae11_traceInput X) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ae11_idTensor, ae11_traceInput,
    Fintype.sum_prod_type]
  have hinner : ∀ (a₁ : ι) (b₁ : ο),
      ∑ a₂ : ι, ∑ b₂ : ο, ((if a₁ = a₂ then (1 : ℂ) else 0) * Y b₁ b₂) * X (a₂, b₂) (a₁, b₁) =
      ∑ b₂ : ο, Y b₁ b₂ * X (a₁, b₂) (a₁, b₁) := by
    intro a₁ b₁
    rw [Finset.sum_eq_single a₁]
    · simp
    · intro a₂ _ hne
      simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ a₁) h
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₂ _ => ?_
  rw [Finset.mul_sum]

lemma ae11_hermitian_trace_mul_im {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Matrix.trace (A * B)).im = 0 := by
  have hconj : star (Matrix.trace (A * B)) = Matrix.trace (A * B) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
      Matrix.trace_mul_comm]
  have := congr_arg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at this
  linarith

lemma ae11_isHermitian_transposeOutput {ι ο : Type}
    {A : Matrix (ι × ο) (ι × ο) ℂ} (hA : A.IsHermitian) :
    (ae11_transposeOutput A).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, ae11_transposeOutput]
  have := congr_fun (congr_fun hA.eq (p.1, q.2)) (q.1, p.2)
  simpa [Matrix.conjTranspose_apply] using this

lemma ae11_isHermitian_idTensor {ι ο : Type} [DecidableEq ι]
    {Y : Matrix ο ο ℂ} (hY : Y.IsHermitian) :
    (ae11_idTensor (ι := ι) Y).IsHermitian := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp only [Matrix.conjTranspose_apply, ae11_idTensor]
  by_cases h : p1 = q1
  · subst h
    have := congr_fun (congr_fun hY.eq p2) q2
    simpa [Matrix.conjTranspose_apply] using this
  · have h' : q1 ≠ p1 := Ne.symm h
    simp [h, h']

lemma ae11_ppt_feasible_id {ι ο : Type} [Fintype ι] [Fintype ο] [DecidableEq ι] [DecidableEq ο]
    (ha : 0 < Fintype.card ι) :
    let : PartialOrder ℂ := Complex.partialOrder
    let X : Matrix (ι × ο) (ι × ο) ℂ := (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix _ _ ℂ)
    X.PosSemidef ∧ (ae11_transposeOutput X).PosSemidef ∧
      ae11_traceInput X = (1 : Matrix ο ο ℂ) := by
  let : PartialOrder ℂ := Complex.partialOrder
  have ha_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr ha
  have hX : ((((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (ι × ο) (ι × ο) ℂ)).PosSemidef :=
    ae11_posSemidef_real_smul (inv_nonneg.mpr ha_pos.le) ae11_posSemidef_one
  have hXT : ae11_transposeOutput ((((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (ι × ο) (ι × ο) ℂ)) =
      (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (ι × ο) (ι × ο) ℂ) := by
    ext p q
    simp only [ae11_transposeOutput, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Prod.ext_iff]
    by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2, eq_comm]
  refine ⟨hX, by rw [hXT]; exact hX, ?_⟩
  ext b₁ b₂
  simp only [ae11_traceInput, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Prod.ext_iff]
  by_cases h : b₁ = b₂
  · subst h
    simp only [and_self, ↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt ha_pos),
      Complex.ofReal_one]
  · simp [h]

lemma ae11_pptValue_nonempty_and_ge_one {ι ο : Type} [Fintype ι] [Fintype ο]
    [DecidableEq ι] [DecidableEq ο] (ha : 0 < Fintype.card ι)
    {J : Matrix (ι × ο) (ι × ο) ℂ}
    (hJtr : ae11_traceOutput J = 1) :
    let : PartialOrder ℂ := Complex.partialOrder
    (1 : ℝ) ∈ {r : ℝ | ∃ X : Matrix (ι × ο) (ι × ο) ℂ,
      X.PosSemidef ∧ (ae11_transposeOutput X).PosSemidef ∧
      ae11_traceInput X = (1 : Matrix ο ο ℂ) ∧ r = (Matrix.trace (J * X)).re} := by
  let : PartialOrder ℂ := Complex.partialOrder
  rcases ae11_ppt_feasible_id (ι := ι) (ο := ο) ha with ⟨h1, h2, h3⟩
  refine ⟨(((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix _ _ ℂ), h1, h2, h3, ?_⟩
  have htrJ : Matrix.trace J = (Fintype.card ι : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
    have : ∀ i : ι, ∑ j : ο, J (i, j) (i, j) = 1 := fun i => by
      have := congr_fun (congr_fun hJtr i) i
      simpa [ae11_traceOutput, Matrix.one_apply] using this
    simp [this]
  have ha_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr ha
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, htrJ, smul_eq_mul,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt ha_pos),
    Complex.ofReal_one, Complex.one_re]

lemma ae11_pptValue_bddAbove {ι ο : Type} [Fintype ι] [Fintype ο]
    [DecidableEq ι] [DecidableEq ο]
    (J : Matrix (ι × ο) (ι × ο) ℂ) :
    let : PartialOrder ℂ := Complex.partialOrder
    BddAbove {r : ℝ | ∃ X : Matrix (ι × ο) (ι × ο) ℂ,
      X.PosSemidef ∧ (ae11_transposeOutput X).PosSemidef ∧
      ae11_traceInput X = (1 : Matrix ο ο ℂ) ∧ r = (Matrix.trace (J * X)).re} := by
  let : PartialOrder ℂ := Complex.partialOrder
  refine ⟨∑ p : ι × ο, ∑ q : ι × ο, ‖J p q‖ * (Fintype.card ο : ℝ), ?_⟩
  rintro r ⟨X, hX, _, hXtr, rfl⟩
  have htrX : (Matrix.trace X).re = (Fintype.card ο : ℝ) := by
    have : Matrix.trace X = (Fintype.card ο : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      have hdiag : ∀ j : ο, ∑ i : ι, X (i, j) (i, j) = 1 := fun j => by
        have := congr_fun (congr_fun hXtr j) j
        simpa [ae11_traceInput, Matrix.one_apply] using this
      simp [hdiag]
    rw [this]
    simp
  calc (Matrix.trace (J * X)).re
      ≤ ‖Matrix.trace (J * X)‖ := Complex.re_le_norm _
    _ = ‖∑ p : ι × ο, ∑ q : ι × ο, J p q * X q p‖ := by
        simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    _ ≤ ∑ p : ι × ο, ‖∑ q : ι × ο, J p q * X q p‖ := norm_sum_le _ _
    _ ≤ ∑ p : ι × ο, ∑ q : ι × ο, ‖J p q * X q p‖ :=
        Finset.sum_le_sum fun p _ => norm_sum_le _ _
    _ ≤ ∑ p : ι × ο, ∑ q : ι × ο, ‖J p q‖ * (Fintype.card ο : ℝ) := by
        refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          (by simpa [htrX] using ae11_posSemidef_entry_norm_le_trace hX q p) (norm_nonneg _)

lemma ae11_pptValue_ge_one {ι ο : Type} [Fintype ι] [Fintype ο]
    [DecidableEq ι] [DecidableEq ο] (ha : 0 < Fintype.card ι)
    {J : Matrix (ι × ο) (ι × ο) ℂ}
    (hJtr : ae11_traceOutput J = 1) :
    1 ≤ ae11_pptValue J :=
  le_csSup (ae11_pptValue_bddAbove J) (ae11_pptValue_nonempty_and_ge_one ha hJtr)

lemma ae11_traceOutput_tensorChoi {ι₁ ο₁ ι₂ ο₂ : Type}
    [Fintype ο₁] [Fintype ο₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {J : Matrix (ι₁ × ο₁) (ι₁ × ο₁) ℂ} {K : Matrix (ι₂ × ο₂) (ι₂ × ο₂) ℂ}
    (hJtr : ae11_traceOutput J = 1) (hKtr : ae11_traceOutput K = 1) :
    ae11_traceOutput (ae11_tensorChoi J K) = 1 := by
  ext p q
  simp only [ae11_traceOutput, ae11_tensorChoi, Fintype.sum_prod_type]
  rw [← Finset.sum_mul_sum]
  have hx := congr_fun (congr_fun hJtr p.1) q.1
  have hy := congr_fun (congr_fun hKtr p.2) q.2
  simp only [ae11_traceOutput, Matrix.one_apply] at hx hy
  rw [hx, hy]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;>
    simp [Matrix.one_apply, Prod.ext_iff, h1, h2]

lemma ae11_pptValue_tensor_ge {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    {J : Matrix (Fin a₁ × Fin b₁) (Fin a₁ × Fin b₁) ℂ}
    {K : Matrix (Fin a₂ × Fin b₂) (Fin a₂ × Fin b₂) ℂ}
    (hJ : @Matrix.PosSemidef _ ℂ _ Complex.partialOrder _ J)
    (hJtr : ae11_traceOutput J = 1)
    (hK : @Matrix.PosSemidef _ ℂ _ Complex.partialOrder _ K)
    (hKtr : ae11_traceOutput K = 1) :
    ae11_pptValue J * ae11_pptValue K ≤ ae11_pptValue (ae11_tensorChoi J K) := by
  let : PartialOrder ℂ := Complex.partialOrder
  have ha₁' : 0 < Fintype.card (Fin a₁) := by simpa using ha₁
  have ha₂' : 0 < Fintype.card (Fin a₂) := by simpa using ha₂
  have hJ_ge1 : (0 : ℝ) < ae11_pptValue J :=
    lt_of_lt_of_le zero_lt_one (ae11_pptValue_ge_one ha₁' hJtr)
  have hpair : ∀ r₁ r₂ : ℝ,
      r₁ ∈ {r : ℝ | ∃ X, X.PosSemidef ∧ (ae11_transposeOutput X).PosSemidef ∧
        ae11_traceInput X = 1 ∧ r = (Matrix.trace (J * X)).re} →
      r₂ ∈ {r : ℝ | ∃ Y, Y.PosSemidef ∧ (ae11_transposeOutput Y).PosSemidef ∧
        ae11_traceInput Y = 1 ∧ r = (Matrix.trace (K * Y)).re} →
      r₁ * r₂ ≤ ae11_pptValue (ae11_tensorChoi J K) := by
    rintro r₁ r₂ ⟨X, hX, hXT, hXtr, rfl⟩ ⟨Y, hY, hYT, hYtr, rfl⟩
    refine le_csSup (ae11_pptValue_bddAbove (ae11_tensorChoi J K)) ?_
    refine ⟨ae11_tensorChoi X Y, ae11_posSemidef_tensorChoi hX hY, ?_, ?_, ?_⟩
    · have : ae11_transposeOutput (ae11_tensorChoi X Y) =
          ae11_tensorChoi (ae11_transposeOutput X) (ae11_transposeOutput Y) := rfl
      rw [this]
      exact ae11_posSemidef_tensorChoi hXT hYT
    · ext p q
      simp only [ae11_traceInput, ae11_tensorChoi, Fintype.sum_prod_type]
      rw [← Finset.sum_mul_sum]
      have hx := congr_fun (congr_fun hXtr p.1) q.1
      have hy := congr_fun (congr_fun hYtr p.2) q.2
      simp only [ae11_traceInput, Matrix.one_apply] at hx hy
      rw [hx, hy]
      by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;>
        simp [Matrix.one_apply, Prod.ext_iff, h1, h2]
    · have hmul : Matrix.trace (ae11_tensorChoi J K * ae11_tensorChoi X Y) =
          Matrix.trace (J * X) * Matrix.trace (K * Y) := by
        let e : ((Fin a₁ × Fin a₂) × (Fin b₁ × Fin b₂)) ≃ ((Fin a₁ × Fin b₁) × (Fin a₂ × Fin b₂)) :=
          { toFun := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
            invFun := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        rw [← Equiv.sum_comp e.symm (fun p => ∑ q, ae11_tensorChoi J K p q * ae11_tensorChoi X Y q p)]
        have hinner : ∀ p : (Fin a₁ × Fin b₁) × (Fin a₂ × Fin b₂),
            ∑ q : (Fin a₁ × Fin a₂) × (Fin b₁ × Fin b₂),
              ae11_tensorChoi J K (e.symm p) q * ae11_tensorChoi X Y q (e.symm p) =
            ∑ q : (Fin a₁ × Fin b₁) × (Fin a₂ × Fin b₂),
              ae11_tensorChoi J K (e.symm p) (e.symm q) *
                ae11_tensorChoi X Y (e.symm q) (e.symm p) :=
          fun p => (Equiv.sum_comp e.symm (fun q => ae11_tensorChoi J K (e.symm p) q * ae11_tensorChoi X Y q (e.symm p))).symm
        simp_rw [hinner]
        simp only [e, Equiv.coe_fn_symm_mk, ae11_tensorChoi]
        rw [Fintype.sum_prod_type]
        have hq : ∀ (p₁ : Fin a₁ × Fin b₁) (p₂ : Fin a₂ × Fin b₂),
            ∑ q : (Fin a₁ × Fin b₁) × (Fin a₂ × Fin b₂),
              J p₁ q.1 * K p₂ q.2 * (X q.1 p₁ * Y q.2 p₂) =
            (∑ q₁ : Fin a₁ × Fin b₁, J p₁ q₁ * X q₁ p₁) *
              (∑ q₂ : Fin a₂ × Fin b₂, K p₂ q₂ * Y q₂ p₂) := by
          intro p₁ p₂
          rw [Fintype.sum_prod_type]
          symm
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun q₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q₂ _ => ?_
          ring
        simp_rw [hq]
        symm
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.mul_sum]
      rw [hmul, Complex.mul_re]
      have h1 := (ae11_posSemidef_trace_mul hJ hX).2
      have h2 := (ae11_posSemidef_trace_mul hK hY).2
      rw [h1, h2]
      ring
  have hstep1 : ∀ r₂,
      r₂ ∈ {r : ℝ | ∃ Y, Y.PosSemidef ∧ (ae11_transposeOutput Y).PosSemidef ∧
        ae11_traceInput Y = 1 ∧ r = (Matrix.trace (K * Y)).re} →
      ae11_pptValue J * r₂ ≤ ae11_pptValue (ae11_tensorChoi J K) := by
    intro r₂ hr₂
    rcases hr₂ with ⟨Y, hY, hYT, hYtr, rfl⟩
    have hr2_nn : 0 ≤ (Matrix.trace (K * Y)).re := (ae11_posSemidef_trace_mul hK hY).1
    by_cases hr2_zero : (Matrix.trace (K * Y)).re = 0
    · rw [hr2_zero, mul_zero]
      have ha12 : 0 < Fintype.card (Fin a₁ × Fin a₂) := by
        simp [Fintype.card_prod, Nat.mul_pos ha₁ ha₂]
      exact le_trans zero_le_one
        (ae11_pptValue_ge_one ha12 (ae11_traceOutput_tensorChoi hJtr hKtr))
    · have hr2_pos : 0 < (Matrix.trace (K * Y)).re := lt_of_le_of_ne hr2_nn (Ne.symm hr2_zero)
      rw [← le_div_iff₀ hr2_pos]
      refine csSup_le ⟨1, ae11_pptValue_nonempty_and_ge_one ha₁' hJtr⟩ ?_
      intro r₁ hr₁
      rw [le_div_iff₀ hr2_pos]
      exact hpair r₁ _ hr₁ ⟨Y, hY, hYT, hYtr, rfl⟩
  rw [mul_comm, ← le_div_iff₀ hJ_ge1]
  refine csSup_le ⟨1, ae11_pptValue_nonempty_and_ge_one ha₂' hKtr⟩ ?_
  intro r₂ hr₂
  rw [le_div_iff₀ hJ_ge1, mul_comm]
  exact hstep1 r₂ hr₂

noncomputable def ae11_rankOne {ι : Type*} (v : ι → ℂ) : Matrix ι ι ℂ :=
  fun i j => v i * star (v j)

lemma ae11_rankOne_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    @Matrix.PosSemidef ι ℂ _ Complex.partialOrder _ (ae11_rankOne v) := by
  let : PartialOrder ℂ := Complex.partialOrder
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp [ae11_rankOne, Matrix.conjTranspose_apply, mul_comm]
  · intro x
    have hval : star x ⬝ᵥ (ae11_rankOne v).mulVec x =
        (∑ i, star (v i) * x i) * star (∑ j, star (v j) * x j) := by
      simp only [ae11_rankOne, dotProduct, Matrix.mulVec, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul, star_sum, star_mul, star_star]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hval, Complex.le_def, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
    simp only [Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨sq_nonneg _, trivial⟩

lemma ae11_posSemidef_of_trace_rankOne_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hH : A.IsHermitian)
    (h : ∀ v : ι → ℂ, 0 ≤ (Matrix.trace (A * ae11_rankOne v)).re) :
    @Matrix.PosSemidef ι ℂ _ Complex.partialOrder _ A := by
  let : PartialOrder ℂ := Complex.partialOrder
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun x => ?_⟩
  have hval : star x ⬝ᵥ A.mulVec x = Matrix.trace (A * ae11_rankOne x) := by
    simp only [ae11_rankOne, dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hval, Complex.le_def]
  exact ⟨h x, (ae11_hermitian_trace_mul_im hH (ae11_rankOne_posSemidef x).1).symm⟩

lemma ae11_dual_Y_posSemidef {a b : ℕ} (ha : 0 < a)
    {J P Q : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ}
    {Y : Matrix (Fin b) (Fin b) ℂ}
    (hY : Y.IsHermitian)
    (hJ : @Matrix.PosSemidef _ ℂ _ Complex.partialOrder _ J)
    (hP : @Matrix.PosSemidef _ ℂ _ Complex.partialOrder _ P)
    (hQ : @Matrix.PosSemidef _ ℂ _ Complex.partialOrder _ Q)
    (heq : ae11_idTensor (ι := Fin a) Y - J = P + ae11_transposeOutput Q) :
    @Matrix.PosSemidef (Fin b) ℂ _ Complex.partialOrder _ Y := by
  let : PartialOrder ℂ := Complex.partialOrder
  refine ae11_posSemidef_of_trace_rankOne_nonneg hY fun v => ?_
  let R : Matrix (Fin b) (Fin b) ℂ := ae11_rankOne v
  have hR : R.PosSemidef := ae11_rankOne_posSemidef v
  have hE : (ae11_idTensor (ι := Fin a) R).PosSemidef := ae11_posSemidef_idTensor hR
  have hET : (ae11_transposeOutput (ae11_idTensor (ι := Fin a) R)).PosSemidef := by
    have : ae11_transposeOutput (ae11_idTensor (ι := Fin a) R) =
        ae11_idTensor (ι := Fin a) R.transpose := by
      ext p q
      simp [ae11_transposeOutput, ae11_idTensor, Matrix.transpose_apply]
    rw [this]
    exact ae11_posSemidef_idTensor hR.transpose
  have hsum : ae11_idTensor (ι := Fin a) Y = J + P + ae11_transposeOutput Q := by
    have h1 := congr_arg (· + J) heq
    simp only [sub_add_cancel] at h1
    rw [h1]; abel
  have hlhs : Matrix.trace (ae11_idTensor (ι := Fin a) Y * ae11_idTensor (ι := Fin a) R) =
      (a : ℂ) * Matrix.trace (Y * R) := by
    rw [ae11_trace_idTensor_mul]
    have htrI : ae11_traceInput (ae11_idTensor (ι := Fin a) R) = (a : ℂ) • R := by
      ext i j
      simp [ae11_traceInput, ae11_idTensor, Finset.sum_const, nsmul_eq_mul]
    rw [htrI, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hrhs : 0 ≤ (Matrix.trace (ae11_idTensor (ι := Fin a) Y * ae11_idTensor (ι := Fin a) R)).re := by
    rw [hsum, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
      Complex.add_re, Complex.add_re]
    have h1 := (ae11_posSemidef_trace_mul hJ hE).1
    have h2 := (ae11_posSemidef_trace_mul hP hE).1
    have h3 : 0 ≤ (Matrix.trace (ae11_transposeOutput Q * ae11_idTensor (ι := Fin a) R)).re := by
      rw [ae11_trace_transposeOutput_mul]
      exact (ae11_posSemidef_trace_mul hQ hET).1
    linarith
  rw [hlhs] at hrhs
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hre : ((a : ℂ) * Matrix.trace (Y * R)).re = (a : ℝ) * (Matrix.trace (Y * R)).re := by
    simp
  rw [hre] at hrhs
  nlinarith

lemma ae11_weak_duality {ι ο : Type} [Fintype ι] [Fintype ο] [DecidableEq ι] [DecidableEq ο]
    {J X P Q : Matrix (ι × ο) (ι × ο) ℂ}
    {Y : Matrix ο ο ℂ}
    (hX : @Matrix.PosSemidef _ ℂ _ Complex.partialOrder _ X)
    (hXT : @Matrix.PosSemidef _ ℂ _ Complex.partialOrder _ (ae11_transposeOutput X))
    (hXtr : ae11_traceInput X = 1)
    (hP : @Matrix.PosSemidef _ ℂ _ Complex.partialOrder _ P)
    (hQ : @Matrix.PosSemidef _ ℂ _ Complex.partialOrder _ Q)
    (heq : ae11_idTensor (ι := ι) Y - J = P + ae11_transposeOutput Q) :
    (Matrix.trace (J * X)).re ≤ (Matrix.trace Y).re := by
  have hJeq : J = ae11_idTensor (ι := ι) Y - P - ae11_transposeOutput Q := by
    have h1 := congr_arg (fun M => ae11_idTensor (ι := ι) Y - M) heq
    have h2 : ae11_idTensor (ι := ι) Y - (ae11_idTensor (ι := ι) Y - J) = J := by abel
    rw [h2] at h1
    rw [h1]; abel
  rw [hJeq, Matrix.sub_mul, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub,
    Complex.sub_re, Complex.sub_re, ae11_trace_idTensor_mul, hXtr, Matrix.mul_one,
    ae11_trace_transposeOutput_mul]
  have h1 := (ae11_posSemidef_trace_mul hP hX).1
  have h2 := (ae11_posSemidef_trace_mul hQ hXT).1
  linarith

lemma ae11_linear_functional_rep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ι → ℂ) →L[ℝ] ℝ) :
    ∃ X : Matrix ι ι ℂ, X.IsHermitian ∧
      ∀ M : Matrix ι ι ℂ, M.IsHermitian → (Matrix.trace (X * M)).re = f (Matrix.of.symm M) := by
  let E : ι → ι → (ι → ι → ℂ) := fun p q => Matrix.of.symm (Matrix.single p q 1)
  let X₀ : Matrix ι ι ℂ := fun q p => Complex.mk (f (E p q)) (-f (Complex.I • E p q))
  have hX₀ : ∀ M : Matrix ι ι ℂ, (Matrix.trace (X₀ * M)).re = f (Matrix.of.symm M) := by
    intro M
    have hM : Matrix.of.symm M =
        ∑ p : ι, ∑ q : ι, ((M p q).re • E p q + (M p q).im • (Complex.I • E p q)) := by
      ext r s
      simp only [E, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Matrix.single,
        Equiv.symm_apply_apply, smul_eq_mul]
      have hinner : ∀ p : ι,
          ∑ q : ι, ((M p q).re • (if p = r ∧ q = s then (1 : ℂ) else 0) +
            (M p q).im • (Complex.I * (if p = r ∧ q = s then (1 : ℂ) else 0))) =
          if p = r then M r s else 0 := by
        intro p
        by_cases hp : p = r
        · subst hp
          rw [Finset.sum_eq_single s]
          · simp only [and_self, ↓reduceIte, mul_one, Complex.real_smul]
            apply Complex.ext <;> simp
          · intro q _ hqs
            simp [hqs]
          · intro h; exact absurd (Finset.mem_univ s) h
        · simp [hp]
      simp_rw [hinner]
      rw [Finset.sum_eq_single r]
      · simp
      · intro p _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ r) h
    conv_rhs => rw [hM]
    simp only [map_sum, map_add, map_smul, smul_eq_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp [X₀, Complex.mul_re]
    ring
  let X : Matrix ι ι ℂ := ((2 : ℂ)⁻¹) • (X₀ + X₀.conjTranspose)
  refine ⟨X, ?_, ?_⟩
  · ext p q
    simp only [X, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul, star_mul, star_add, star_star]
    have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
    rw [h2]
    ring
  · intro M hM
    have h1 : Matrix.trace (X₀.conjTranspose * M) = star (Matrix.trace (X₀ * M)) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hM.eq, Matrix.trace_mul_comm]
    have h2 : (Matrix.trace (X * M)).re = (Matrix.trace (X₀ * M)).re := by
      simp only [X, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, h1]
      have hre : ∀ z : ℂ, (((2 : ℂ)⁻¹) • (z + star z)).re = z.re := by
        intro z
        simp only [smul_eq_mul]
        have : ((2 : ℂ)⁻¹) = ((2⁻¹ : ℝ) : ℂ) := by simp
        rw [this, Complex.re_ofReal_mul, Complex.add_re, Complex.star_def, Complex.conj_re]
        ring
      exact hre (Matrix.trace (X₀ * M))
    rw [h2, hX₀ M]

lemma ae11_strong_duality {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {J : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ}
    (hJ : @Matrix.PosSemidef _ ℂ _ Complex.partialOrder _ J)
    (hJtr : ae11_traceOutput J = 1)
    {t : ℝ} (ht : ae11_pptValue J < t) :
    ∃ (Y : Matrix (Fin b) (Fin b) ℂ) (P Q : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ),
      Y.IsHermitian ∧
      @Matrix.PosSemidef _ ℂ _ Complex.partialOrder _ P ∧
      @Matrix.PosSemidef _ ℂ _ Complex.partialOrder _ Q ∧
      ae11_idTensor (ι := Fin a) Y - J = P + ae11_transposeOutput Q ∧
      (Matrix.trace Y).re ≤ t := by
  let : PartialOrder ℂ := Complex.partialOrder
  let E := (Fin a × Fin b) → (Fin a × Fin b) → ℂ
  let Eb := Fin b → Fin b → ℂ
  let C : Set E := {Z | ∃ (Y : Matrix (Fin b) (Fin b) ℂ) (P Q : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ),
    Y.IsHermitian ∧ (Matrix.trace Y).re ≤ t ∧
    P.PosSemidef ∧ Q.PosSemidef ∧
    Z = Matrix.of.symm (ae11_idTensor (ι := Fin a) Y - P - ae11_transposeOutput Q)}
  have ha' : 0 < Fintype.card (Fin a) := by simpa using ha
  have ht_pos : 0 < t := lt_trans (lt_of_lt_of_le zero_lt_one (ae11_pptValue_ge_one ha' hJtr)) ht
  by_contra hnot
  have hJ_not_mem : Matrix.of.symm J ∉ C := by
    rintro ⟨Y, P, Q, hY, hYtr, hP, hQ, hZ⟩
    apply hnot
    refine ⟨Y, P, Q, hY, hP, hQ, ?_, hYtr⟩
    have hZ' : J = ae11_idTensor (ι := Fin a) Y - P - ae11_transposeOutput Q :=
      Matrix.of.symm.injective hZ
    rw [hZ']; abel
  have hConv : Convex ℝ C := by
    rintro Z₁ ⟨Y₁, P₁, Q₁, hY₁, htr₁, hP₁, hQ₁, rfl⟩
      Z₂ ⟨Y₂, P₂, Q₂, hY₂, htr₂, hP₂, hQ₂, rfl⟩ c₁ c₂ hc₁ hc₂ hc12
    have hsmul_pos : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ} {c : ℝ},
        0 ≤ c → M.PosSemidef → (c • M).PosSemidef := by
      intro ι _ _ M c hc hM
      have : c • M = (c : ℂ) • M := by ext i j; simp [Complex.real_smul]
      rw [this]
      exact ae11_posSemidef_real_smul hc hM
    refine ⟨c₁ • Y₁ + c₂ • Y₂, c₁ • P₁ + c₂ • P₂, c₁ • Q₁ + c₂ • Q₂, ?_, ?_,
      ae11_posSemidef_add (hsmul_pos hc₁ hP₁) (hsmul_pos hc₂ hP₂),
      ae11_posSemidef_add (hsmul_pos hc₁ hQ₁) (hsmul_pos hc₂ hQ₂), ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
        star_add, star_smul, star_trivial]
      rw [show star (Y₁ j i) = Y₁ i j from congr_fun (congr_fun hY₁.eq i) j,
          show star (Y₂ j i) = Y₂ i j from congr_fun (congr_fun hY₂.eq i) j]
    · simp only [Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul]
      nlinarith
    · ext p q
      change c₁ • (ae11_idTensor (ι := Fin a) Y₁ - P₁ - ae11_transposeOutput Q₁) p q +
          c₂ • (ae11_idTensor (ι := Fin a) Y₂ - P₂ - ae11_transposeOutput Q₂) p q =
        (ae11_idTensor (ι := Fin a) (c₁ • Y₁ + c₂ • Y₂) - (c₁ • P₁ + c₂ • P₂) -
          ae11_transposeOutput (c₁ • Q₁ + c₂ • Q₂)) p q
      simp only [ae11_idTensor, ae11_transposeOutput, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Complex.real_smul]
      ring
  have hClosed : IsClosed C := by
    rw [← isSeqClosed_iff_isClosed]
    intro Zs Z hZs hZt
    choose Ys Ps Qs hYs_H hYs_tr hPs hQs hZs_eq using hZs
    obtain ⟨R, hR_nonneg, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ n p q, ‖Zs n p q‖ ≤ R := by
      rcases hZt.norm.bddAbove_range with ⟨R, hR⟩
      refine ⟨max R 0, le_max_right _ _, fun n p q => ?_⟩
      have h1 : ‖Zs n p q‖ ≤ ‖Zs n p‖ := norm_le_pi_norm (Zs n p) q
      have h2 : ‖Zs n p‖ ≤ ‖Zs n‖ := norm_le_pi_norm (Zs n) p
      have h3 : ‖Zs n‖ ≤ R := hR ⟨n, rfl⟩
      linarith [le_max_left R 0]
    let C₀ : ℝ := (b : ℝ) * (b : ℝ) * R
    have hC₀_nn : 0 ≤ C₀ := by positivity
    have hY_shift_psd : ∀ n, (Ys n + (C₀ : ℂ) • (1 : Matrix (Fin b) (Fin b) ℂ)).PosSemidef := by
      intro n
      have hH : (Ys n + (C₀ : ℂ) • (1 : Matrix (Fin b) (Fin b) ℂ)).IsHermitian := by
        ext i j
        simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, star_add, star_mul, Complex.star_def, Complex.conj_ofReal]
        have := congr_fun (congr_fun (hYs_H n).eq i) j
        simp only [Matrix.conjTranspose_apply, Complex.star_def] at this
        rw [this]
        by_cases hij : i = j <;> simp [hij, eq_comm]
      refine ae11_posSemidef_of_trace_rankOne_nonneg hH fun v => ?_
      by_cases hv : ∑ j : Fin b, ‖v j‖ ^ 2 = 0
      · have hv0 : v = 0 := by
          ext j
          have h0 : ‖v j‖ ^ 2 = 0 := by
            have hle := Finset.single_le_sum (f := fun k => ‖v k‖ ^ 2)
              (fun k _ => sq_nonneg _) (Finset.mem_univ j)
            linarith [sq_nonneg ‖v j‖]
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
        have hR0 : ae11_rankOne v = 0 := by ext i j; simp [ae11_rankOne, hv0]
        rw [hR0, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
      · let nv : ℝ := ∑ j : Fin b, ‖v j‖ ^ 2
        let Rv : Matrix (Fin b) (Fin b) ℂ := ae11_rankOne v
        have hRv : Rv.PosSemidef := ae11_rankOne_posSemidef v
        have hEv : (ae11_idTensor (ι := Fin a) Rv).PosSemidef := ae11_posSemidef_idTensor hRv
        have hEvT : (ae11_transposeOutput (ae11_idTensor (ι := Fin a) Rv)).PosSemidef := by
          have : ae11_transposeOutput (ae11_idTensor (ι := Fin a) Rv) =
              ae11_idTensor (ι := Fin a) Rv.transpose := by
            ext p q; simp [ae11_transposeOutput, ae11_idTensor, Matrix.transpose_apply]
          rw [this]
          exact ae11_posSemidef_idTensor hRv.transpose
        have hZn : Matrix.of (Zs n) =
            ae11_idTensor (ι := Fin a) (Ys n) - Ps n - ae11_transposeOutput (Qs n) := by
          rw [hZs_eq n]; simp
        have hge : (Matrix.trace (Matrix.of (Zs n) * ae11_idTensor (ι := Fin a) Rv)).re ≤
            (Matrix.trace (ae11_idTensor (ι := Fin a) (Ys n) * ae11_idTensor (ι := Fin a) Rv)).re := by
          rw [hZn, Matrix.sub_mul, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub,
            Complex.sub_re, Complex.sub_re, ae11_trace_transposeOutput_mul]
          have h1 := (ae11_posSemidef_trace_mul (hPs n) hEv).1
          have h2 := (ae11_posSemidef_trace_mul (hQs n) hEvT).1
          linarith
        have hlhs_eq : (Matrix.trace (ae11_idTensor (ι := Fin a) (Ys n) * ae11_idTensor (ι := Fin a) Rv)).re =
            (a : ℝ) * (Matrix.trace (Ys n * Rv)).re := by
          rw [ae11_trace_idTensor_mul]
          have htrI : ae11_traceInput (ae11_idTensor (ι := Fin a) Rv) = (a : ℂ) • Rv := by
            ext i j; simp [ae11_traceInput, ae11_idTensor, Finset.sum_const, nsmul_eq_mul]
          rw [htrI, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
          simp
        have htr_bound : ‖Matrix.trace (Matrix.of (Zs n) * ae11_idTensor (ι := Fin a) Rv)‖ ≤
            (a : ℝ) * C₀ * nv := by
          have hval : Matrix.trace (Matrix.of (Zs n) * ae11_idTensor (ι := Fin a) Rv) =
              ∑ i : Fin a, ∑ j₁ : Fin b, ∑ j₂ : Fin b,
                Zs n (i, j₁) (i, j₂) * (v j₂ * star (v j₁)) := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ae11_idTensor, Rv,
              ae11_rankOne, Matrix.of_apply, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j₁ _ => ?_
            rw [Finset.sum_eq_single i]
            · simp
            · intro i' _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [hval]
          have hnorm_v : ∀ j : Fin b, ‖v j‖ ^ 2 ≤ nv := fun j =>
            Finset.single_le_sum (f := fun k => ‖v k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
          have hprod : ∀ j₁ j₂ : Fin b, ‖v j₂ * star (v j₁)‖ ≤ nv := fun j₁ j₂ => by
            rw [norm_mul, norm_star]
            have h1 := hnorm_v j₁
            have h2 := hnorm_v j₂
            nlinarith [sq_nonneg (‖v j₂‖ - ‖v j₁‖)]
          calc ‖∑ i : Fin a, ∑ j₁ : Fin b, ∑ j₂ : Fin b,
                  Zs n (i, j₁) (i, j₂) * (v j₂ * star (v j₁))‖
              ≤ ∑ i : Fin a, ‖∑ j₁ : Fin b, ∑ j₂ : Fin b,
                  Zs n (i, j₁) (i, j₂) * (v j₂ * star (v j₁))‖ := norm_sum_le _ _
            _ ≤ ∑ i : Fin a, ∑ j₁ : Fin b, ‖∑ j₂ : Fin b,
                  Zs n (i, j₁) (i, j₂) * (v j₂ * star (v j₁))‖ :=
                Finset.sum_le_sum fun i _ => norm_sum_le _ _
            _ ≤ ∑ i : Fin a, ∑ j₁ : Fin b, ∑ j₂ : Fin b,
                  ‖Zs n (i, j₁) (i, j₂) * (v j₂ * star (v j₁))‖ :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j₁ _ => norm_sum_le _ _
            _ ≤ ∑ _i : Fin a, ∑ _j₁ : Fin b, ∑ _j₂ : Fin b, R * nv := by
                refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j₁ _ =>
                  Finset.sum_le_sum fun j₂ _ => ?_
                rw [norm_mul]
                exact mul_le_mul (hR n _ _) (hprod j₁ j₂) (norm_nonneg _) hR_nonneg
            _ = (a : ℝ) * C₀ * nv := by
                simp only [C₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                ring
        have hre_ge : -((a : ℝ) * C₀ * nv) ≤
            (Matrix.trace (Matrix.of (Zs n) * ae11_idTensor (ι := Fin a) Rv)).re :=
          neg_le_of_abs_le (le_trans (Complex.abs_re_le_norm _) htr_bound)
        have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
        have hYR : -(C₀ * nv) ≤ (Matrix.trace (Ys n * Rv)).re := by
          rw [hlhs_eq] at hge
          nlinarith
        have htrR : (Matrix.trace Rv).re = nv := by
          simp only [Matrix.trace, Matrix.diag_apply, Rv, ae11_rankOne, nv, Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
        have hgoal_eq : (Matrix.trace ((Ys n + (C₀ : ℂ) • (1 : Matrix (Fin b) (Fin b) ℂ)) * Rv)).re =
            (Matrix.trace (Ys n * Rv)).re + C₀ * nv := by
          rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
            smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, htrR]
        change 0 ≤ (Matrix.trace ((Ys n + (C₀ : ℂ) • (1 : Matrix (Fin b) (Fin b) ℂ)) * Rv)).re
        linarith
    let RY : ℝ := (t + (b : ℝ) * C₀) + C₀
    have hRY_nn : 0 ≤ RY := by positivity
    have hYs_bdd : ∀ n, Matrix.of.symm (Ys n) ∈ Metric.closedBall (0 : Eb) RY := by
      intro n
      rw [Metric.mem_closedBall, dist_zero_right]
      have htr_sh : (Matrix.trace (Ys n + (C₀ : ℂ) • (1 : Matrix (Fin b) (Fin b) ℂ))).re ≤
          t + (b : ℝ) * C₀ := by
        rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
          Complex.add_re]
        have : ((C₀ : ℂ) * (b : ℂ)).re = (b : ℝ) * C₀ := by simp; ring
        rw [this]
        linarith [hYs_tr n]
      rw [pi_norm_le_iff_of_nonneg hRY_nn]
      intro i
      rw [pi_norm_le_iff_of_nonneg hRY_nn]
      intro j
      have h1 := ae11_posSemidef_entry_norm_le_trace (hY_shift_psd n) i j
      have h2 : ‖Ys n i j‖ ≤ ‖(Ys n + (C₀ : ℂ) • (1 : Matrix (Fin b) (Fin b) ℂ)) i j‖ + C₀ := by
        have htri := norm_sub_le ((Ys n + (C₀ : ℂ) • (1 : Matrix (Fin b) (Fin b) ℂ)) i j)
          (((C₀ : ℂ) • (1 : Matrix (Fin b) (Fin b) ℂ)) i j)
        have hsub : (Ys n + (C₀ : ℂ) • (1 : Matrix (Fin b) (Fin b) ℂ)) i j -
            ((C₀ : ℂ) • (1 : Matrix (Fin b) (Fin b) ℂ)) i j = Ys n i j := by
          simp only [Matrix.add_apply]; ring
        rw [hsub] at htri
        have hsm : ‖((C₀ : ℂ) • (1 : Matrix (Fin b) (Fin b) ℂ)) i j‖ ≤ C₀ := by
          simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          by_cases hij : i = j
          · simp [hij, abs_of_nonneg hC₀_nn]
          · simp [hij, hC₀_nn]
        linarith
      simpa only [Matrix.of_symm_apply] using le_trans h2 (by linarith)
    let RPQ : ℝ := (a : ℝ) * (b : ℝ) * (RY + R)
    have hRPQ_nn : 0 ≤ RPQ := by positivity
    have hPQ_bdd : ∀ n, Matrix.of.symm (Ps n) ∈ Metric.closedBall (0 : E) RPQ ∧
        Matrix.of.symm (Qs n) ∈ Metric.closedBall (0 : E) RPQ := by
      intro n
      have htr_sum : (Matrix.trace (Ps n)).re + (Matrix.trace (Qs n)).re ≤ RPQ := by
        have htrQ : Matrix.trace (ae11_transposeOutput (Qs n)) = Matrix.trace (Qs n) := by
          simp [Matrix.trace, Matrix.diag_apply, ae11_transposeOutput]
        have heq : Ps n + ae11_transposeOutput (Qs n) =
            ae11_idTensor (ι := Fin a) (Ys n) - Matrix.of (Zs n) := by
          have hZn : Matrix.of (Zs n) =
              ae11_idTensor (ι := Fin a) (Ys n) - Ps n - ae11_transposeOutput (Qs n) := by
            rw [hZs_eq n]; simp
          rw [hZn]; abel
        have htr_eq : (Matrix.trace (Ps n)).re + (Matrix.trace (Qs n)).re =
            (Matrix.trace (ae11_idTensor (ι := Fin a) (Ys n))).re -
              (Matrix.trace (Matrix.of (Zs n))).re := by
          rw [← htrQ, ← Complex.add_re, ← Matrix.trace_add, heq, Matrix.trace_sub, Complex.sub_re]
        rw [htr_eq]
        have htrY_le : (Matrix.trace (ae11_idTensor (ι := Fin a) (Ys n))).re ≤
            (a : ℝ) * (b : ℝ) * RY := by
          have : Matrix.trace (ae11_idTensor (ι := Fin a) (Ys n)) =
              ∑ _i : Fin a, ∑ j : Fin b, Ys n j j := by
            simp [Matrix.trace, Matrix.diag_apply, ae11_idTensor, Fintype.sum_prod_type]
          rw [this, Complex.re_sum]
          calc ∑ _i : Fin a, (∑ j : Fin b, Ys n j j).re
              = ∑ _i : Fin a, ∑ j : Fin b, (Ys n j j).re := by simp [Complex.re_sum]
            _ ≤ ∑ _i : Fin a, ∑ _j : Fin b, RY := by
                refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun j _ => ?_
                have hle := hYs_bdd n
                rw [Metric.mem_closedBall, dist_zero_right] at hle
                exact le_trans (Complex.re_le_norm _)
                  (le_trans (norm_le_pi_norm (Matrix.of.symm (Ys n) j) j)
                    (le_trans (norm_le_pi_norm (Matrix.of.symm (Ys n)) j) hle))
            _ = (a : ℝ) * (b : ℝ) * RY := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                ring
        have htrZ_ge : -((a : ℝ) * (b : ℝ) * R) ≤ (Matrix.trace (Matrix.of (Zs n))).re := by
          have h1 : ‖Matrix.trace (Matrix.of (Zs n))‖ ≤ (a : ℝ) * (b : ℝ) * R := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
            calc ‖∑ p : Fin a × Fin b, Zs n p p‖
                ≤ ∑ p : Fin a × Fin b, ‖Zs n p p‖ := norm_sum_le _ _
              _ ≤ ∑ _p : Fin a × Fin b, R := Finset.sum_le_sum fun p _ => hR n p p
              _ = (a : ℝ) * (b : ℝ) * R := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
                    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
          exact neg_le_of_abs_le (le_trans (Complex.abs_re_le_norm _) h1)
        linarith
      have htrP_nn : 0 ≤ (Matrix.trace (Ps n)).re := by
        simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
        exact Finset.sum_nonneg fun p _ => (ae11_posSemidef_diag (hPs n) p).1
      have htrQ_nn : 0 ≤ (Matrix.trace (Qs n)).re := by
        simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
        exact Finset.sum_nonneg fun p _ => (ae11_posSemidef_diag (hQs n) p).1
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hRPQ_nn]
        intro p
        rw [pi_norm_le_iff_of_nonneg hRPQ_nn]
        intro q
        exact le_trans (ae11_posSemidef_entry_norm_le_trace (hPs n) p q) (by linarith)
      · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hRPQ_nn]
        intro p
        rw [pi_norm_le_iff_of_nonneg hRPQ_nn]
        intro q
        exact le_trans (ae11_posSemidef_entry_norm_le_trace (hQs n) p q) (by linarith)
    let Kset : Set (Eb × (E × E)) := Metric.closedBall (0 : Eb) RY ×ˢ
      (Metric.closedBall (0 : E) RPQ ×ˢ Metric.closedBall (0 : E) RPQ)
    have hKcomp : IsCompact Kset :=
      (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    have hmem : ∀ n, (Matrix.of.symm (Ys n), (Matrix.of.symm (Ps n), Matrix.of.symm (Qs n))) ∈ Kset :=
      fun n => ⟨hYs_bdd n, (hPQ_bdd n).1, (hPQ_bdd n).2⟩
    rcases hKcomp.tendsto_subseq hmem with ⟨⟨Y, P, Q⟩, _, φ, hφ_mono, hφ_lim⟩
    have hY_lim : Filter.Tendsto (fun n => Matrix.of.symm (Ys (φ n))) Filter.atTop (nhds Y) :=
      (continuous_fst.tendsto _).comp hφ_lim
    have hP_lim : Filter.Tendsto (fun n => Matrix.of.symm (Ps (φ n))) Filter.atTop (nhds P) :=
      ((continuous_fst.comp continuous_snd).tendsto _).comp hφ_lim
    have hQ_lim : Filter.Tendsto (fun n => Matrix.of.symm (Qs (φ n))) Filter.atTop (nhds Q) :=
      ((continuous_snd.comp continuous_snd).tendsto _).comp hφ_lim
    have hZ_lim : Filter.Tendsto (fun n => Zs (φ n)) Filter.atTop (nhds Z) :=
      hZt.comp hφ_mono.tendsto_atTop
    have hIsHerm_lim : ∀ {ι : Type} [Fintype ι] {Ms : ℕ → (ι → ι → ℂ)} {M : ι → ι → ℂ},
        (∀ n, (Matrix.of (Ms n)).IsHermitian) →
        Filter.Tendsto Ms Filter.atTop (nhds M) → (Matrix.of M).IsHermitian := by
      intro ι _ Ms M hMs hlim
      ext i j
      have h1 : Filter.Tendsto (fun n => star (Ms n j i)) Filter.atTop (nhds (star (M j i))) :=
        (continuous_star.tendsto _).comp
          ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hlim) j)) i)
      have h2 : Filter.Tendsto (fun n => Ms n i j) Filter.atTop (nhds (M i j)) :=
        (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hlim) i)) j
      have heq_fn : (fun n => star (Ms n j i)) = (fun n => Ms n i j) := by
        ext n; exact congr_fun (congr_fun (hMs n).eq i) j
      rw [heq_fn] at h1
      exact tendsto_nhds_unique h1 h2
    have hPSD_lim : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {Ms : ℕ → (ι → ι → ℂ)} {M : ι → ι → ℂ},
        (∀ n, (Matrix.of (Ms n)).PosSemidef) →
        Filter.Tendsto Ms Filter.atTop (nhds M) → (Matrix.of M).PosSemidef := by
      intro ι _ _ Ms M hMs hlim
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hIsHerm_lim (fun n => (hMs n).1) hlim, fun x => ?_⟩
      have hcont : Continuous (fun A : ι → ι → ℂ => star x ⬝ᵥ (Matrix.of A).mulVec x) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
        fun_prop
      have hlim_val := (hcont.tendsto M).comp hlim
      have hre := (Complex.continuous_re.tendsto _).comp hlim_val
      have him := (Complex.continuous_im.tendsto _).comp hlim_val
      rw [Complex.le_def]
      refine ⟨ge_of_tendsto' hre fun n => (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hMs n)).2 x)).1,
        (tendsto_nhds_unique him (tendsto_const_nhds.congr fun n =>
          (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hMs n)).2 x)).2)).symm⟩
    have htrY_lim : (Matrix.trace (Matrix.of Y)).re ≤ t := by
      have hcont : Continuous (fun A : Eb => (Matrix.trace (Matrix.of A)).re) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Complex.re_sum]
        exact continuous_finsetSum _ fun j _ =>
          Complex.continuous_re.comp ((continuous_apply j).comp (continuous_apply j))
      exact le_of_tendsto' ((hcont.tendsto Y).comp hY_lim) fun n => by simpa using hYs_tr (φ n)
    have hZ_eq : Z = Matrix.of.symm (ae11_idTensor (ι := Fin a) (Matrix.of Y) - Matrix.of P -
        ae11_transposeOutput (Matrix.of Q)) := by
      have hcont : Continuous (fun p : Eb × (E × E) =>
          Matrix.of.symm (ae11_idTensor (ι := Fin a) (Matrix.of p.1) - Matrix.of p.2.1 -
            ae11_transposeOutput (Matrix.of p.2.2))) := by
        refine continuous_pi fun r => continuous_pi fun s => ?_
        simp only [Matrix.of_symm_apply, Matrix.sub_apply, ae11_idTensor, ae11_transposeOutput,
          Matrix.of_apply]
        fun_prop
      have hlim_rhs := (hcont.tendsto (Y, (P, Q))).comp hφ_lim
      have heq_fn : (fun n => Zs (φ n)) =
          (fun n => Matrix.of.symm (ae11_idTensor (ι := Fin a) (Matrix.of (Matrix.of.symm (Ys (φ n)))) -
            Matrix.of (Matrix.of.symm (Ps (φ n))) -
            ae11_transposeOutput (Matrix.of (Matrix.of.symm (Qs (φ n)))))) := by
        ext n r s; simpa using congr_fun (congr_fun (hZs_eq (φ n)) r) s
      rw [heq_fn] at hZ_lim
      exact tendsto_nhds_unique hZ_lim hlim_rhs
    exact ⟨Matrix.of Y, Matrix.of P, Matrix.of Q,
      hIsHerm_lim (fun n => by simpa using hYs_H (φ n)) hY_lim, htrY_lim,
      hPSD_lim (fun n => by simpa using hPs (φ n)) hP_lim,
      hPSD_lim (fun n => by simpa using hQs (φ n)) hQ_lim, hZ_eq⟩
  rcases geometric_hahn_banach_point_closed hConv hClosed hJ_not_mem with ⟨f, u, hfJ, hfC⟩
  rcases ae11_linear_functional_rep (-f) with ⟨X, hX_H, hX_rep⟩
  have hX_J : -u < (Matrix.trace (X * J)).re := by
    rw [hX_rep J hJ.1]
    change -u < -(f (Matrix.of.symm J))
    linarith
  have hX_C : ∀ Z ∈ C, (Matrix.trace (X * Matrix.of Z)).re < -u := by
    intro Z hZ
    rcases hZ with ⟨Y, P, Q, hY, htrY, hP, hQ, rfl⟩
    have hZH : (ae11_idTensor (ι := Fin a) Y - P - ae11_transposeOutput Q).IsHermitian := by
      have h1 := ae11_isHermitian_idTensor (ι := Fin a) hY
      have h2 := hP.1
      have h3 := ae11_isHermitian_transposeOutput hQ.1
      ext p q
      simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, star_sub]
      rw [show star (ae11_idTensor Y q p) = ae11_idTensor Y p q from congr_fun (congr_fun h1.eq p) q,
          show star (P q p) = P p q from congr_fun (congr_fun h2.eq p) q,
          show star (ae11_transposeOutput Q q p) = ae11_transposeOutput Q p q from congr_fun (congr_fun h3.eq p) q]
    have hf := hfC _ ⟨Y, P, Q, hY, htrY, hP, hQ, rfl⟩
    simp only [Equiv.apply_symm_apply]
    rw [hX_rep _ hZH]
    change -(f _) < -u
    linarith
  have hX_psd : X.PosSemidef := by
    refine ae11_posSemidef_of_trace_rankOne_nonneg hX_H fun v => ?_
    by_contra hneg
    push Not at hneg
    let R : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ := ae11_rankOne v
    have hR : R.PosSemidef := ae11_rankOne_posSemidef v
    have hval_neg : (Matrix.trace (X * R)).re < 0 := hneg
    let s : ℝ := max 0 ((-u + 1) / (-(Matrix.trace (X * R)).re))
    have hs_nn : 0 ≤ s := le_max_left _ _
    have hs_ge : (-u + 1) / (-(Matrix.trace (X * R)).re) ≤ s := le_max_right _ _
    have hmem : Matrix.of.symm (-(s • R)) ∈ C := by
      refine ⟨0, s • R, 0, Matrix.isHermitian_zero, by simp [ht_pos.le], ?_, Matrix.PosSemidef.zero, ?_⟩
      · have : s • R = (s : ℂ) • R := by ext p q; simp [Complex.real_smul]
        rw [this]; exact ae11_posSemidef_real_smul hs_nn hR
      · ext p q; simp [ae11_idTensor, ae11_transposeOutput]
    have hlt := hX_C _ hmem
    simp only [Equiv.apply_symm_apply] at hlt
    have hcalc : (Matrix.trace (X * -(s • R))).re = s * (-(Matrix.trace (X * R)).re) := by
      rw [Matrix.mul_neg, Matrix.mul_smul, Matrix.trace_neg, Matrix.trace_smul,
        Complex.neg_re, Complex.smul_re, smul_eq_mul]
      ring
    rw [hcalc] at hlt
    have hpos : 0 < -(Matrix.trace (X * R)).re := by linarith
    have hmul : -u + 1 ≤ s * (-(Matrix.trace (X * R)).re) := (div_le_iff₀ hpos).mp hs_ge
    linarith
  have hXT_psd : (ae11_transposeOutput X).PosSemidef := by
    refine ae11_posSemidef_of_trace_rankOne_nonneg (ae11_isHermitian_transposeOutput hX_H) fun v => ?_
    by_contra hneg
    push Not at hneg
    let R : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ := ae11_rankOne v
    have hR : R.PosSemidef := ae11_rankOne_posSemidef v
    have hval_neg : (Matrix.trace (X * ae11_transposeOutput R)).re < 0 := by
      rw [← ae11_trace_transposeOutput_mul]; exact hneg
    let s : ℝ := max 0 ((-u + 1) / (-(Matrix.trace (X * ae11_transposeOutput R)).re))
    have hs_nn : 0 ≤ s := le_max_left _ _
    have hs_ge : (-u + 1) / (-(Matrix.trace (X * ae11_transposeOutput R)).re) ≤ s := le_max_right _ _
    have hmem : Matrix.of.symm (-ae11_transposeOutput (s • R)) ∈ C := by
      refine ⟨0, 0, s • R, Matrix.isHermitian_zero, by simp [ht_pos.le], Matrix.PosSemidef.zero, ?_, ?_⟩
      · have : s • R = (s : ℂ) • R := by ext p q; simp [Complex.real_smul]
        rw [this]; exact ae11_posSemidef_real_smul hs_nn hR
      · ext p q; simp [ae11_idTensor, ae11_transposeOutput]
    have hlt := hX_C _ hmem
    simp only [Equiv.apply_symm_apply] at hlt
    have hcalc : (Matrix.trace (X * -ae11_transposeOutput (s • R))).re =
        s * (-(Matrix.trace (X * ae11_transposeOutput R)).re) := by
      have : ae11_transposeOutput (s • R) = s • ae11_transposeOutput R := by
        ext p q; simp [ae11_transposeOutput]
      rw [this, Matrix.mul_neg, Matrix.mul_smul, Matrix.trace_neg, Matrix.trace_smul,
        Complex.neg_re, Complex.smul_re, smul_eq_mul]
      ring
    rw [hcalc] at hlt
    have hpos : 0 < -(Matrix.trace (X * ae11_transposeOutput R)).re := by linarith
    have hmul : -u + 1 ≤ s * (-(Matrix.trace (X * ae11_transposeOutput R)).re) := (div_le_iff₀ hpos).mp hs_ge
    linarith
  have htr_zero_orth : ∀ H : Matrix (Fin b) (Fin b) ℂ,
      H.IsHermitian → (Matrix.trace H).re = 0 →
      (Matrix.trace (ae11_traceInput X * H)).re = 0 := by
    intro H hH htrH
    have hle : ∀ s : ℝ, s * (Matrix.trace (ae11_traceInput X * H)).re < -u := by
      intro s
      have hmem : Matrix.of.symm (ae11_idTensor (ι := Fin a) (s • H)) ∈ C := by
        refine ⟨s • H, 0, 0, ?_, ?_, Matrix.PosSemidef.zero, Matrix.PosSemidef.zero, ?_⟩
        · ext i j
          simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, star_smul, star_trivial]
          exact congr_arg (s • ·) (congr_fun (congr_fun hH.eq i) j)
        · simp [Matrix.trace_smul, htrH, ht_pos.le]
        · ext p q; simp [ae11_transposeOutput]
      have hlt := hX_C _ hmem
      simp only [Equiv.apply_symm_apply] at hlt
      have hcalc : (Matrix.trace (X * ae11_idTensor (ι := Fin a) (s • H))).re =
          s * (Matrix.trace (ae11_traceInput X * H)).re := by
        rw [Matrix.trace_mul_comm, ae11_trace_idTensor_mul, Matrix.trace_mul_comm,
          Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
      rw [hcalc] at hlt
      exact hlt
    by_contra hne
    have := hle ((-u + 1) / (Matrix.trace (ae11_traceInput X * H)).re)
    rw [div_mul_cancel₀ _ hne] at this
    linarith
  let lam : ℝ := (Matrix.trace (ae11_traceInput X)).re / (b : ℝ)
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hb_ne : (b : ℝ) ≠ 0 := ne_of_gt hb_pos
  have htrX_H : (ae11_traceInput X).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, ae11_traceInput, star_sum]
    refine Finset.sum_congr rfl fun k _ => congr_fun (congr_fun hX_H.eq (k, i)) (k, j)
  have htrX_eq : ae11_traceInput X = (lam : ℂ) • (1 : Matrix (Fin b) (Fin b) ℂ) := by
    let D : Matrix (Fin b) (Fin b) ℂ := ae11_traceInput X - (lam : ℂ) • (1 : Matrix (Fin b) (Fin b) ℂ)
    have hD_H : D.IsHermitian := by
      ext i j
      simp only [D, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, star_sub, star_mul, Complex.star_def, Complex.conj_ofReal]
      have hji := congr_fun (congr_fun htrX_H.eq i) j
      simp only [Matrix.conjTranspose_apply, Complex.star_def] at hji
      rw [hji]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    have hD_tr : (Matrix.trace D).re = 0 := by
      simp only [D, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        smul_eq_mul, Complex.sub_re]
      have : ((lam : ℂ) * (b : ℂ)).re = lam * (b : ℝ) := by simp
      rw [this]
      simp only [lam]
      rw [div_mul_cancel₀ _ hb_ne, sub_self]
    have hD_orth : (Matrix.trace (ae11_traceInput X * D)).re = 0 := htr_zero_orth D hD_H hD_tr
    have hD_sq : (Matrix.trace (D * D)).re = 0 := by
      have : D * D = ae11_traceInput X * D - (lam : ℂ) • D := by
        simp only [D, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
      rw [this, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.sub_re, hD_orth]
      have : ((lam : ℂ) * Matrix.trace D).re = lam * (Matrix.trace D).re := by simp
      rw [this, hD_tr]
      ring
    have hD_zero : D = 0 := by
      have hsum : ∑ i : Fin b, ∑ j : Fin b, ‖D i j‖ ^ 2 = 0 := by
        have heq : (Matrix.trace (D * D)).re = ∑ i : Fin b, ∑ j : Fin b, ‖D i j‖ ^ 2 := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hij : D j i = star (D i j) := (congr_fun (congr_fun hD_H.eq j) i).symm
          rw [hij, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
        rw [← heq, hD_sq]
      ext i j
      have hle1 : ‖D i j‖ ^ 2 ≤ ∑ l : Fin b, ‖D i l‖ ^ 2 :=
        Finset.single_le_sum (f := fun l => ‖D i l‖ ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ j)
      have hle2 : ∑ l : Fin b, ‖D i l‖ ^ 2 ≤ ∑ k : Fin b, ∑ l : Fin b, ‖D k l‖ ^ 2 :=
        Finset.single_le_sum (f := fun k => ∑ l : Fin b, ‖D k l‖ ^ 2)
          (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _) (Finset.mem_univ i)
      have h0 : ‖D i j‖ ^ 2 = 0 := by linarith [sq_nonneg ‖D i j‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    exact sub_eq_zero.mp hD_zero
  have htrX_real : (Matrix.trace X).re = lam * (b : ℝ) := by
    have : Matrix.trace X = Matrix.trace (ae11_traceInput X) := by
      simp only [Matrix.trace, Matrix.diag_apply, ae11_traceInput, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
    rw [this, htrX_eq, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    simp
  have hlam_nn : 0 ≤ lam := by
    have htr_nn : 0 ≤ (Matrix.trace X).re := by
      simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
      exact Finset.sum_nonneg fun p _ => (ae11_posSemidef_diag hX_psd p).1
    rw [htrX_real] at htr_nn
    nlinarith
  have hlam_pos : 0 < lam := by
    by_contra hle
    have hlam0 : lam = 0 := le_antisymm (not_lt.mp hle) hlam_nn
    have htr0 : (Matrix.trace X).re = 0 := by rw [htrX_real, hlam0, zero_mul]
    have hX0 : X = 0 := by
      ext p q
      have hle := ae11_posSemidef_entry_norm_le_trace hX_psd p q
      rw [htr0] at hle
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    have h0C : (0 : E) ∈ C :=
      ⟨0, 0, 0, Matrix.isHermitian_zero, by simp [ht_pos.le], Matrix.PosSemidef.zero,
        Matrix.PosSemidef.zero, by ext p q; simp [ae11_idTensor, ae11_transposeOutput]; rfl⟩
    have h1 := hX_C 0 h0C
    have hof0 : Matrix.of (0 : E) = (0 : Matrix _ _ ℂ) := rfl
    rw [hof0, hX0, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re] at h1
    rw [hX0, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re] at hX_J
    linarith
  have hlt_lam_t : lam * t < -u := by
    let Yt : Matrix (Fin b) (Fin b) ℂ := ((t / (b : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin b) (Fin b) ℂ)
    have hmem : Matrix.of.symm (ae11_idTensor (ι := Fin a) Yt) ∈ C := by
      refine ⟨Yt, 0, 0, ?_, ?_, Matrix.PosSemidef.zero, Matrix.PosSemidef.zero, ?_⟩
      · ext i j
        simp only [Yt, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, star_mul, Complex.star_def, Complex.conj_ofReal]
        by_cases hij : i = j <;> simp [hij, eq_comm]
      · simp only [Yt, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
        have : (((t / (b : ℝ) : ℝ) : ℂ) * (b : ℂ)).re = (t / (b : ℝ)) * (b : ℝ) := by simp
        rw [this, div_mul_cancel₀ _ hb_ne]
      · ext p q; simp [ae11_transposeOutput]
    have hlt := hX_C _ hmem
    simp only [Equiv.apply_symm_apply] at hlt
    have hcalc : (Matrix.trace (X * ae11_idTensor (ι := Fin a) Yt)).re = lam * t := by
      rw [Matrix.trace_mul_comm, ae11_trace_idTensor_mul, htrX_eq]
      simp only [Yt, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.trace_smul,
        Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      have : ((lam : ℂ) * (((t / (b : ℝ) : ℝ) : ℂ) * (b : ℂ))).re =
          lam * ((t / (b : ℝ)) * (b : ℝ)) := by simp
      rw [this, div_mul_cancel₀ _ hb_ne]
    rw [hcalc] at hlt
    exact hlt
  let X' : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ := ((lam⁻¹ : ℝ) : ℂ) • X
  have hX'_feas : (Matrix.trace (J * X')).re ∈
      {r : ℝ | ∃ Z : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ,
        Z.PosSemidef ∧ (ae11_transposeOutput Z).PosSemidef ∧
        ae11_traceInput Z = 1 ∧ r = (Matrix.trace (J * Z)).re} := by
    refine ⟨X', ae11_posSemidef_real_smul (inv_nonneg.mpr hlam_pos.le) hX_psd, ?_, ?_, rfl⟩
    · have : ae11_transposeOutput X' = ((lam⁻¹ : ℝ) : ℂ) • ae11_transposeOutput X := by
        ext p q; simp [X', ae11_transposeOutput]
      rw [this]; exact ae11_posSemidef_real_smul (inv_nonneg.mpr hlam_pos.le) hXT_psd
    · have : ae11_traceInput X' = ((lam⁻¹ : ℝ) : ℂ) • ae11_traceInput X := by
        ext i j; simp [X', ae11_traceInput, Finset.mul_sum]
      rw [this, htrX_eq, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hlam_pos)]
      simp
  have hX'_le : (Matrix.trace (J * X')).re ≤ ae11_pptValue J :=
    le_csSup (ae11_pptValue_bddAbove J) hX'_feas
  have hX'_gt : t < (Matrix.trace (J * X')).re := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
      Matrix.trace_mul_comm]
    have : lam * t < (Matrix.trace (X * J)).re := lt_trans hlt_lam_t hX_J
    have hmul := mul_lt_mul_of_pos_left this (inv_pos.mpr hlam_pos)
    rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hlam_pos), one_mul] at hmul
  linarith

lemma ae11_pptValue_tensor_le_left {a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    {J : Matrix (Fin a₁ × Fin b₁) (Fin a₁ × Fin b₁) ℂ}
    {K : Matrix (Fin a₂ × Fin b₂) (Fin a₂ × Fin b₂) ℂ}
    (hJ : @Matrix.PosSemidef _ ℂ _ Complex.partialOrder _ J)
    (hJtr : ae11_traceOutput J = 1)
    (hK : @Matrix.PosSemidef _ ℂ _ Complex.partialOrder _ K)
    (hKtr : ae11_traceOutput K = 1)
    (hJT : @Matrix.PosSemidef _ ℂ _ Complex.partialOrder _ (ae11_transposeOutput J)) :
    ae11_pptValue (ae11_tensorChoi J K) ≤ ae11_pptValue J * ae11_pptValue K := by
  let : PartialOrder ℂ := Complex.partialOrder
  have ha₁' : 0 < Fintype.card (Fin a₁) := by simpa using ha₁
  have ha₂' : 0 < Fintype.card (Fin a₂) := by simpa using ha₂
  have ha12 : 0 < Fintype.card (Fin a₁ × Fin a₂) := by
    simp [Fintype.card_prod, Nat.mul_pos ha₁ ha₂]
  have hbound : ∀ t₁ t₂ : ℝ, ae11_pptValue J < t₁ → ae11_pptValue K < t₂ →
      ae11_pptValue (ae11_tensorChoi J K) ≤ t₁ * t₂ := by
    intro t₁ t₂ ht₁ ht₂
    rcases ae11_strong_duality ha₁ hb₁ hJ hJtr ht₁ with ⟨Y₁, P₁, Q₁, hY₁H, hP₁, hQ₁, heq₁, htr₁⟩
    rcases ae11_strong_duality ha₂ hb₂ hK hKtr ht₂ with ⟨Y₂, P₂, Q₂, hY₂H, hP₂, hQ₂, heq₂, htr₂⟩
    have hY₂_psd : Y₂.PosSemidef := ae11_dual_Y_posSemidef ha₂ hY₂H hK hP₂ hQ₂ heq₂
    have hY₁_psd : Y₁.PosSemidef := ae11_dual_Y_posSemidef ha₁ hY₁H hJ hP₁ hQ₁ heq₁
    let P₁₂ := ae11_tensorChoi P₁ (ae11_idTensor (ι := Fin a₂) Y₂) + ae11_tensorChoi J P₂
    let Q₁₂ := ae11_tensorChoi Q₁ (ae11_idTensor (ι := Fin a₂) Y₂.transpose) +
      ae11_tensorChoi (ae11_transposeOutput J) Q₂
    have hP₁₂ : P₁₂.PosSemidef :=
      ae11_posSemidef_add
        (ae11_posSemidef_tensorChoi hP₁ (ae11_posSemidef_idTensor hY₂_psd))
        (ae11_posSemidef_tensorChoi hJ hP₂)
    have hQ₁₂ : Q₁₂.PosSemidef :=
      ae11_posSemidef_add
        (ae11_posSemidef_tensorChoi hQ₁ (ae11_posSemidef_idTensor hY₂_psd.transpose))
        (ae11_posSemidef_tensorChoi hJT hQ₂)
    have hid : ae11_idTensor (ι := Fin a₁ × Fin a₂) (ae11_kron Y₁ Y₂) - ae11_tensorChoi J K =
        P₁₂ + ae11_transposeOutput Q₁₂ := by
      ext p q
      have h1 := congr_fun (congr_fun heq₁ (p.1.1, p.2.1)) (q.1.1, q.2.1)
      have h2 := congr_fun (congr_fun heq₂ (p.1.2, p.2.2)) (q.1.2, q.2.2)
      simp only [Matrix.sub_apply, Matrix.add_apply, ae11_idTensor, ae11_transposeOutput,
        ae11_kron, ae11_tensorChoi, P₁₂, Q₁₂, Matrix.transpose_apply, Prod.ext_iff] at h1 h2 ⊢
      have h_id : (if p.1.1 = q.1.1 ∧ p.1.2 = q.1.2 then (1 : ℂ) else 0) =
          (if p.1.1 = q.1.1 then (1 : ℂ) else 0) * (if p.1.2 = q.1.2 then (1 : ℂ) else 0) := by
        by_cases ha : p.1.1 = q.1.1 <;> by_cases hb : p.1.2 = q.1.2 <;> simp [ha, hb]
      rw [h_id]
      linear_combination
        (if p.1.2 = q.1.2 then (1 : ℂ) else 0) * Y₂ p.2.2 q.2.2 * h1 +
        J (p.1.1, p.2.1) (q.1.1, q.2.1) * h2
    have htr_kron : (Matrix.trace (ae11_kron Y₁ Y₂)).re ≤ t₁ * t₂ := by
      have htr_eq : Matrix.trace (ae11_kron Y₁ Y₂) = Matrix.trace Y₁ * Matrix.trace Y₂ := by
        simp only [Matrix.trace, Matrix.diag_apply, ae11_kron, Fintype.sum_prod_type]
        rw [Finset.sum_mul_sum]
      have him₁ : (Matrix.trace Y₁).im = 0 := by
        simp only [Matrix.trace, Matrix.diag_apply, Complex.im_sum]
        exact Finset.sum_eq_zero fun i _ => (ae11_posSemidef_diag hY₁_psd i).2
      have him₂ : (Matrix.trace Y₂).im = 0 := by
        simp only [Matrix.trace, Matrix.diag_apply, Complex.im_sum]
        exact Finset.sum_eq_zero fun i _ => (ae11_posSemidef_diag hY₂_psd i).2
      have hre₁ : 0 ≤ (Matrix.trace Y₁).re := by
        simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
        exact Finset.sum_nonneg fun i _ => (ae11_posSemidef_diag hY₁_psd i).1
      have hre₂ : 0 ≤ (Matrix.trace Y₂).re := by
        simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
        exact Finset.sum_nonneg fun i _ => (ae11_posSemidef_diag hY₂_psd i).1
      rw [htr_eq, Complex.mul_re, him₁, him₂, mul_zero, sub_zero]
      exact mul_le_mul htr₁ htr₂ hre₂ (le_trans hre₁ htr₁)
    refine csSup_le ⟨1, ae11_pptValue_nonempty_and_ge_one ha12 (ae11_traceOutput_tensorChoi hJtr hKtr)⟩ ?_
    rintro r ⟨X, hX, hXT, hXtr, rfl⟩
    exact le_trans (ae11_weak_duality hX hXT hXtr hP₁₂ hQ₁₂ hid) htr_kron
  by_contra hgt
  push Not at hgt
  let δ : ℝ := ae11_pptValue (ae11_tensorChoi J K) - ae11_pptValue J * ae11_pptValue K
  have hδ : 0 < δ := sub_pos.mpr hgt
  have hJ_pos : 0 < ae11_pptValue J := lt_of_lt_of_le zero_lt_one (ae11_pptValue_ge_one ha₁' hJtr)
  have hK_pos : 0 < ae11_pptValue K := lt_of_lt_of_le zero_lt_one (ae11_pptValue_ge_one ha₂' hKtr)
  let ε : ℝ := min 1 (δ / (2 * (ae11_pptValue J + ae11_pptValue K + 1)))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hδ (by linarith))
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_le : ε ≤ δ / (2 * (ae11_pptValue J + ae11_pptValue K + 1)) := min_le_right _ _
  have hle := hbound (ae11_pptValue J + ε) (ae11_pptValue K + ε) (by linarith) (by linarith)
  have hprod : (ae11_pptValue J + ε) * (ae11_pptValue K + ε) ≤
      ae11_pptValue J * ae11_pptValue K + ε * (ae11_pptValue J + ae11_pptValue K + 1) := by
    nlinarith
  have hmul : ε * (ae11_pptValue J + ae11_pptValue K + 1) ≤ δ / 2 := by
    have hdenom : 0 < 2 * (ae11_pptValue J + ae11_pptValue K + 1) := by linarith
    have := (le_div_iff₀ hdenom).mp hε_le
    linarith
  linarith

lemma ae11_pptValue_tensor_comm {a₁ b₁ a₂ b₂ : ℕ}
    (J : Matrix (Fin a₁ × Fin b₁) (Fin a₁ × Fin b₁) ℂ)
    (K : Matrix (Fin a₂ × Fin b₂) (Fin a₂ × Fin b₂) ℂ) :
    ae11_pptValue (ae11_tensorChoi J K) = ae11_pptValue (ae11_tensorChoi K J) := by
  let : PartialOrder ℂ := Complex.partialOrder
  let e : ((Fin a₁ × Fin a₂) × (Fin b₁ × Fin b₂)) ≃ ((Fin a₂ × Fin a₁) × (Fin b₂ × Fin b₁)) :=
    { toFun := fun p => ((p.1.2, p.1.1), (p.2.2, p.2.1))
      invFun := fun p => ((p.1.2, p.1.1), (p.2.2, p.2.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold ae11_pptValue
  dsimp only
  congr 1
  ext r
  constructor
  · rintro ⟨X, hX, hXT, hXtr, rfl⟩
    let X' : Matrix ((Fin a₂ × Fin a₁) × (Fin b₂ × Fin b₁)) _ ℂ :=
      Matrix.submatrix X e.symm e.symm
    refine ⟨X', Matrix.PosSemidef.submatrix hX e.symm, ?_, ?_, ?_⟩
    · have : ae11_transposeOutput X' = Matrix.submatrix (ae11_transposeOutput X) e.symm e.symm := by
        ext p q; rfl
      rw [this]
      exact Matrix.PosSemidef.submatrix hXT e.symm
    · ext p q
      simp only [ae11_traceInput, X', Matrix.submatrix_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      have hx := congr_fun (congr_fun hXtr (p.2, p.1)) (q.2, q.1)
      simp only [ae11_traceInput, Fintype.sum_prod_type, Matrix.one_apply, Prod.ext_iff] at hx ⊢
      dsimp [e]
      rw [hx]
      by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2]
    · congr 1
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ae11_tensorChoi, X',
        Matrix.submatrix_apply]
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun q _ => ?_
      rcases p with ⟨⟨p1, p2⟩, ⟨p3, p4⟩⟩
      rcases q with ⟨⟨q1, q2⟩, ⟨q3, q4⟩⟩
      dsimp [e]
      ring
  · rintro ⟨X', hX', hX'T, hX'tr, rfl⟩
    let X : Matrix ((Fin a₁ × Fin a₂) × (Fin b₁ × Fin b₂)) _ ℂ :=
      Matrix.submatrix X' e e
    refine ⟨X, Matrix.PosSemidef.submatrix hX' e, ?_, ?_, ?_⟩
    · have : ae11_transposeOutput X = Matrix.submatrix (ae11_transposeOutput X') e e := by
        ext p q; rfl
      rw [this]
      exact Matrix.PosSemidef.submatrix hX'T e
    · ext p q
      simp only [ae11_traceInput, X, Matrix.submatrix_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      have hx := congr_fun (congr_fun hX'tr (p.2, p.1)) (q.2, q.1)
      simp only [ae11_traceInput, Fintype.sum_prod_type, Matrix.one_apply, Prod.ext_iff] at hx ⊢
      dsimp [e]
      rw [hx]
      by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2]
    · congr 1
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ae11_tensorChoi, X,
        Matrix.submatrix_apply]
      rw [← e.symm.sum_comp]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← e.symm.sum_comp]
      refine Finset.sum_congr rfl fun q _ => ?_
      rcases p with ⟨⟨p1, p2⟩, ⟨p3, p4⟩⟩
      rcases q with ⟨⟨q1, q2⟩, ⟨q3, q4⟩⟩
      dsimp [e]
      ring

theorem wishpool_solution : wishpool_target_prop := by
  intro a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ J K hJ hJtr hK hKtr hPPT
  change ae11_pptValue (ae11_tensorChoi J K) = ae11_pptValue J * ae11_pptValue K
  refine le_antisymm ?_ (ae11_pptValue_tensor_ge ha₁ ha₂ hJ hJtr hK hKtr)
  rcases hPPT with hJT | hKT
  · exact ae11_pptValue_tensor_le_left ha₁ hb₁ ha₂ hb₂ hJ hJtr hK hKtr hJT
  · rw [ae11_pptValue_tensor_comm J K, mul_comm]
    exact ae11_pptValue_tensor_le_left ha₂ hb₂ ha₁ hb₁ hK hKtr hJ hJtr hKT
