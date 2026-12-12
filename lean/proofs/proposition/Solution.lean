import Target

open ContinuousLinearMap

abbrev ElliCoord := Fin 1 → ℝ

abbrev ElliPhase := ElliCoord × ElliCoord

noncomputable def ElliMomentum : ElliPhase →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
    (ContinuousLinearMap.snd ℝ ElliCoord ElliCoord)

theorem ElliMomentum_apply (v : ElliPhase) : ElliMomentum v = v.2 0 := rfl

private theorem ElliQuadratic.fderiv_at (a : ℝ) (y : ElliPhase) :
    fderiv ℝ (fun z : ElliPhase => a * ((1 / 2 : ℝ) * (ElliMomentum z * ElliMomentum z))) y =
      (a * ElliMomentum y) • ElliMomentum := by
  have L := ElliMomentum.hasFDerivAt (x := y)
  have H := ((L.mul L).const_mul (1 / 2 : ℝ)).const_mul a
  change fderiv ℝ (fun z : ElliPhase => a * ((1 / 2 : ℝ) *
    (⇑ElliMomentum * ⇑ElliMomentum) z)) y = _
  rw [H.fderiv]
  apply DFunLike.ext
  intro v
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem ElliQuadratic.second (a : ℝ) (v : ElliPhase) :
    (1 / 2 : ℝ) * (fderiv ℝ (fun y : ElliPhase => fderiv ℝ
      (fun z : ElliPhase => a * ((1 / 2 : ℝ) * (ElliMomentum z * ElliMomentum z))) y) 0 v) v =
        (a / 2) * (ElliMomentum v)^2 := by
  simp only [ElliQuadratic.fderiv_at]
  have heq : (fun y : ElliPhase => (a * ElliMomentum y) • ElliMomentum) =
      ⇑(a • ElliMomentum.smulRight ElliMomentum : ElliPhase →L[ℝ] (ElliPhase →L[ℝ] ℝ)) := by
    funext y
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply, smul_smul]
  rw [heq, ContinuousLinearMap.fderiv]
  simp only [smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

private theorem ElliQuadratic.vector_derivative :
    fderiv ℝ
      (fun y : ElliPhase => fun _ : Fin 1 => (1 / 2 : ℝ) * (ElliMomentum y * ElliMomentum y))
      (0 : ElliPhase) = 0 := by
  apply HasFDerivAt.fderiv
  refine hasFDerivAt_pi'.mpr ?_
  intro i
  have L := ElliMomentum.hasFDerivAt (x := (0 : ElliPhase))
  simpa using (L.mul L).const_mul (1 / 2 : ℝ)

private theorem ElliQuadratic.square_not_elliptic (c a b : ℝ)
    (ha : c * a^2 = 1) (hb : c * b^2 = 1) (hab : c * (a+b)^2 = 2) : False := by
  have hc : c ≠ 0 := by rintro rfl; norm_num at ha
  have ha' : a ≠ 0 := by rintro rfl; norm_num at ha
  have hb' : b ≠ 0 := by rintro rfl; norm_num at hb
  have h : c * a * b = 0 := by linear_combination (hab - ha - hb) / 2
  exact (mul_ne_zero (mul_ne_zero hc ha') hb') h

private theorem ElliQuadratic.square_not_hyperbolic (c a b : ℝ)
    (ha : c * a^2 = 0) (hb : c * b^2 = 0) (hab : c * (a+b)^2 = 1) : False := by
  have hc : c ≠ 0 := by rintro rfl; norm_num at hab
  have ha' : a = 0 := by simpa using ((mul_eq_zero.mp ha).resolve_left hc)
  have hb' : b = 0 := by simpa using ((mul_eq_zero.mp hb).resolve_left hc)
  norm_num [ha', hb'] at hab

private noncomputable def ElliOriginal : ElliPhase → ElliCoord :=
  let companion (w : ElliCoord) : Matrix (Fin 1) (Fin 1) ℝ :=
    fun i j =>
      if j.val = 0 then -w i
      else if j.val = i.val + 1 then 1
      else 0
  let inverseMetric (w : ElliCoord) : Matrix (Fin 1) (Fin 1) ℝ :=
    fun i j =>
      if i.val + j.val + 1 < 1 then 0
      else if i.val + j.val + 1 = 1 then 1
      else if h : i.val + j.val - 1 < 1 then w ⟨i.val + j.val - 1, h⟩
      else 0
  let adjugateCoefficient (w : ElliCoord) (k : Fin 1) :
      Matrix (Fin 1) (Fin 1) ℝ :=
    companion w ^ k.val +
      ∑ j : Fin 1, if j.val < k.val then
        w j • companion w ^ (k.val - (j.val + 1))
      else 0
  let momentum (x : ElliPhase) : ElliCoord :=
    fun k =>
      let quadraticMatrix := adjugateCoefficient x.1 k * inverseMetric x.1
      (1 / 2 : ℝ) * ∑ i : Fin 1, ∑ j : Fin 1,
        x.2 i * quadraticMatrix i j * x.2 j
  momentum

private noncomputable def ElliModel (x : ElliPhase) (_ : Fin 1) : ℝ :=
  (1 / 2 : ℝ) * (ElliMomentum x * ElliMomentum x)

private theorem ElliOriginal_eq : ElliOriginal = ElliModel := by
  funext x k
  have hk : k = 0 := Subsingleton.elim _ _
  subst k
  unfold ElliOriginal ElliModel
  simp only [Fin.sum_univ_one, Fin.val_zero, Nat.not_lt_zero, ite_false, add_zero]
  rw [show ElliMomentum x = x.2 0 from ElliMomentum_apply x]
  let A : Matrix (Fin 1) (Fin 1) ℝ := fun i j =>
    if j.val = 0 then -x.1 i else if j.val = i.val + 1 then 1 else 0
  let B : Matrix (Fin 1) (Fin 1) ℝ := fun i j =>
    if i.val + j.val + 1 < 1 then 0
    else if i.val + j.val + 1 = 1 then 1
    else if h : i.val + j.val - 1 < 1 then x.1 ⟨i.val + j.val - 1, h⟩ else 0
  change (1 / 2 : ℝ) * (x.2 0 * (A ^ (0 : ℕ) * B) 0 0 * x.2 0) =
    (1 / 2 : ℝ) * (x.2 0 * x.2 0)
  have hB : B 0 0 = 1 := rfl
  rw [pow_zero, Matrix.one_mul, hB, mul_one]

private def ElliNormalCondition (momentum : ElliPhase → ElliCoord)
    (x : ElliPhase) (derivative : ElliPhase →L[ℝ] ElliCoord) (rank : ℕ) : Prop :=
  let weightedIntegral (a : ElliCoord) (y : ElliPhase) : ℝ :=
    ∑ i : Fin 1, a i * momentum y i
  rank < 1 →
    let m := 1 - rank
    let Normal := (Fin m → ℝ) × (Fin m → ℝ)
    let coordinate (v : Fin m → ℝ) (i : ℕ) : ℝ :=
      if h : i < m then v ⟨i, h⟩ else 0
    let zeroDifferential (a : ElliCoord) : Prop :=
      ∀ v : ElliPhase, ∑ i : Fin 1, a i * derivative v i = 0
    ∃ elliptic hyperbolic focus : ℕ,
      elliptic + hyperbolic + 2 * focus = m ∧
      ∃ lift : Normal →ₗ[ℝ] ElliPhase,
        (∀ u : Normal, derivative (lift u) = 0) ∧
        (∀ u v : Normal,
          (∑ i : Fin 1,
            ((lift u).1 i * (lift v).2 i - (lift u).2 i * (lift v).1 i)) =
          ∑ i : Fin m, (u.1 i * v.2 i - u.2 i * v.1 i)) ∧
        Set.range (fun (a : {a : ElliCoord // zeroDifferential a}) (u : Normal) =>
          (1 / 2 : ℝ) *
            ((fderiv ℝ (fun y : ElliPhase => fderiv ℝ (weightedIntegral a.val) y) x)
              (lift u)) (lift u)) =
          Set.range (fun (c : Fin m → ℝ) (u : Normal) =>
            let q := coordinate u.1
            let p := coordinate u.2
            let coefficient := coordinate c
            (∑ i : Fin elliptic,
              coefficient i.val * (q i.val ^ 2 + p i.val ^ 2)) +
            (∑ i : Fin hyperbolic,
              let j := elliptic + i.val
              coefficient j * (q j * p j)) +
            ∑ i : Fin focus,
              let j := elliptic + hyperbolic + 2 * i.val
              let k := j + 1
              coefficient j * (q j * p j + q k * p k) +
                coefficient k * (q j * p k - q k * p j))


theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hNorm : ElliNormalCondition ElliOriginal 0 (fderiv ℝ ElliOriginal 0)
      (Module.finrank ℝ (LinearMap.range (fderiv ℝ ElliOriginal 0).toLinearMap)) :=
    h 1 (by decide) 0
  rw [ElliOriginal_eq] at hNorm
  have hZero : fderiv ℝ ElliModel (0 : ElliPhase) = 0 := ElliQuadratic.vector_derivative
  rw [hZero] at hNorm
  have hRank : Module.finrank ℝ (LinearMap.range (0 : ElliPhase →ₗ[ℝ] ElliCoord)) = 0 := by
    rw [LinearMap.range_zero, finrank_bot]
  simp only [toLinearMap_zero] at hNorm
  rw [hRank] at hNorm
  unfold ElliNormalCondition at hNorm
  simp only [Nat.sub_zero] at hNorm
  obtain ⟨ell, hyp, foc, hDim, lift, _, _, hRange⟩ := hNorm (by decide)
  clear h hNorm
  have hFocus : foc = 0 := by omega
  subst foc
  have hCases : (ell = 1 ∧ hyp = 0) ∨ (ell = 0 ∧ hyp = 1) := by omega
  rcases hCases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp only [ElliModel, Fin.sum_univ_one, ElliQuadratic.second] at hRange
    simp at hRange
    have hMem : (fun u : ElliPhase => u.1 0 ^ 2 + u.2 0 ^ 2) ∈
        Set.range (fun c : ElliCoord => fun u : ElliPhase =>
          c 0 * (u.1 0 ^ 2 + u.2 0 ^ 2)) := ⟨fun _ => 1, by funext u; simp⟩
    rw [← hRange] at hMem
    obtain ⟨a, ha⟩ := hMem
    let e₁ : ElliPhase := (1, 0)
    let e₂ : ElliPhase := (0, 1)
    apply ElliQuadratic.square_not_elliptic (a.val 0 / 2)
      (ElliMomentum (lift e₁)) (ElliMomentum (lift e₂))
    · simpa [e₁] using congrFun ha e₁
    · simpa [e₂] using congrFun ha e₂
    · have hSum := congrFun ha (e₁ + e₂)
      change a.val 0 / 2 * ElliMomentum (lift (e₁ + e₂)) ^ 2 = _ at hSum
      rw [map_add, map_add] at hSum
      norm_num [e₁, e₂] at hSum ⊢
      exact hSum
  · simp only [ElliModel, Fin.sum_univ_one, ElliQuadratic.second] at hRange
    simp at hRange
    have hMem : (fun u : ElliPhase => u.1 0 * u.2 0) ∈
        Set.range (fun c : ElliCoord => fun u : ElliPhase => c 0 * (u.1 0 * u.2 0)) :=
      ⟨fun _ => 1, by funext u; simp⟩
    rw [← hRange] at hMem
    obtain ⟨a, ha⟩ := hMem
    let e₁ : ElliPhase := (1, 0)
    let e₂ : ElliPhase := (0, 1)
    apply ElliQuadratic.square_not_hyperbolic (a.val 0 / 2)
      (ElliMomentum (lift e₁)) (ElliMomentum (lift e₂))
    · simpa [e₁] using congrFun ha e₁
    · simpa [e₂] using congrFun ha e₂
    · have hSum := congrFun ha (e₁ + e₂)
      change a.val 0 / 2 * ElliMomentum (lift (e₁ + e₂)) ^ 2 = _ at hSum
      rw [map_add, map_add] at hSum
      simpa [e₁, e₂] using hSum
