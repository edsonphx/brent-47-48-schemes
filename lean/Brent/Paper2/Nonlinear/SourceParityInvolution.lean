import Brent.Paper2.Nonlinear.PhysicalParityInvolution

/-! The physical source parity involution interchanges the original
even and odd donor and receiver blocks through constant left and right
signs. The eight-dimensional formulas include the grade swap. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Brent.Paper2.Nonlinear.PhysicalSource
variable {K : Type*} [Field K] [CharZero K]


/-- The original odd graph entries are the original even entries
at the involuted source; no interpolation or modular check occurs. -/
theorem Eraw_parityInvolution (b : Base K) (u : UnitOpen b)
    (h : Fin 2) (j : Fin 4) :
    Eraw (parityInvolution b) (parityEvenIndex h) j =
      Eraw b (parityOddIndex h) j := by
  let t := parityInvolution b
  fin_cases h <;> fin_cases j
  all_goals first
    | change -t.A*t.w*(t.A-t.T)*f t/(8*t.T*G t) =
        -b.A*b.w*(b.A+b.T)*f b/(8*b.T*(b.z+1)*G b)
    | change -t.w*k t*(t.T+1)/(8*t.T*(t.A+1)) =
        b.w*k b*(b.T-1)/(8*b.T*(b.A+1)*(b.z+1))
    | change t.A*t.z*((t.T+1)^2*t.w*(t.z+2)-4*t.T)/(8*t.T*(t.A+1)*(t.w+t.z)*(t.z+2)) =
        b.A*b.z*((b.T-1)^2*b.w*(b.z+2)-4*b.T*(b.z+1)^2)/(8*b.T*(b.A+1)*(b.w+b.z)*(b.z+1)*(b.z+2))
    | change t.z*(t.A-t.T)*(t.T+1)/(8*k t) =
        b.z*(b.A+b.T)*(b.T-1)/(8*k b*(b.z+1))
    | change (t.T+1)*(t.w+t.z)*W t/(8*t.T*G t) =
        -(b.T-1)*(b.w+b.z)*W b/(8*b.T*(b.z+1)*G b)
    | change (t.A-t.T)*k t*(t.w+t.z)/(8*t.A*t.T*(t.A+1)) =
        (b.A+b.T)*k b*(b.w+b.z)/(8*b.A*b.T*(b.A+1)*(b.z+1))
    | change -t.z*(t.A-t.T)*(t.T+1)/(8*t.T*(t.A+1)) =
        b.z*(b.A+b.T)*(b.T-1)/(8*b.T*(b.A+1)*(b.z+1))
    | change -t.z*L t/(8*t.A*t.w*k t*(t.z+2)) =
        b.z*(L b+4*b.A*b.T*b.w*(b.z+2))/(8*b.A*b.w*k b*(b.z+1)*(b.z+2))
  all_goals
    dsimp only [t]
    try simp only [parityInvolution_f b u.z1, parityInvolution_G b u.z1,
      parityInvolution_W b u.z1, parityInvolution_L b u.z1,
      parityInvolution_k, parityInvolution_z1 b u.z1,
      parityInvolution_z2 b u.z1, parityInvolution_wz]
    dsimp only [parityInvolution]
    field_simp [u.A, u.T, u.A1, u.k, u.z1, u.z2, u.w, u.wz, u.G] <;> ring


theorem paritySign_product (j : Fin 4) :
    parityLeftSign (K := K) j * parityRightSign j = columnSign j := by
  fin_cases j <;> norm_num [parityLeftSign, parityRightSign, columnSign]

theorem Hpoly_parityInvolution (b : Base K) (h : Fin 2) (i j : Fin 4) :
    Hpoly b (parityOddIndex h) i j =
      -(parityLeftSign i * Hpoly (parityInvolution b) (parityEvenIndex h) i j *
        parityRightSign j) := by
  have h0 : H0 (parityInvolution b) = H0 (flipT b) := rfl
  have h1 : H1 (parityInvolution b) = H1 (flipT b) := rfl
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    simp [Hpoly, parityOddIndex, parityEvenIndex, h0, h1, oddSign,
      columnSign, parityLeftSign, parityRightSign, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem H_parityInvolution (b : Base K) (h : Fin 2) (i j : Fin 4) :
    H b (parityOddIndex h) i j =
      parityLeftSign i * H (parityInvolution b) (parityEvenIndex h) i j *
        parityRightSign j := by
  simp only [H, Hpoly_parityInvolution, parityInvolution_sourceDen, div_neg,
    neg_div]
  ring

theorem E_parityInvolution (b : Base K) (u : UnitOpen b)
    (h : Fin 2) (j : Fin 4) :
    E b (parityOddIndex h) j =
      parityLeftSign j * E (parityInvolution b) (parityEvenIndex h) j *
        parityRightSign j := by
  have he := Eraw_parityInvolution b u h j
  fin_cases h <;> fin_cases j <;>
    simpa [E, parityOddIndex, parityEvenIndex, columnSign,
      parityLeftSign, parityRightSign] using he.symm

/-- The reflected graph entries respect exactly the same signs.
This includes the receiver's distinct `Eprime` formula. -/
theorem Eprime_parityInvolution (b : Base K) (u : UnitOpen b)
    (h : Fin 2) (j : Fin 4) :
    Eprime b (parityOddIndex h) j =
      parityLeftSign j * Eprime (parityInvolution b) (parityEvenIndex h) j *
        parityRightSign j := by
  let t := parityInvolution b
  have he0 := Eraw_parityInvolution b u 0
  have he1 := Eraw_parityInvolution b u 1
  change ∀ j, Eraw (parityInvolution b) 0 j = Eraw b 2 j at he0
  change ∀ j, Eraw (parityInvolution b) 1 j = Eraw b 3 j at he1
  have hk : k b ≠ 0 := u.k
  fin_cases h <;> fin_cases j
  all_goals first
    | change ((b.z+2)/b.z)*(-(b.A+1)/k b)*(-b.A*Eraw b 3 1)*(-1) =
        1*(((t.z+2)/t.z)*(-(t.A+1)/k t)*(-t.A*Eraw t 1 1)*1)*1
    | change ((b.z+2)/b.z)*(k b/(b.A*(b.A+1)))*(-b.A*Eraw b 3 0)*(-1) =
        1*(((t.z+2)/t.z)*(k t/(t.A*(t.A+1)))*(-t.A*Eraw t 1 0)*1)*1
    | change ((b.z+2)/b.z)*(k b/(b.T*(b.A+1)))*(-b.A*Eraw b 3 3)*(-1) =
        1*(((t.z+2)/t.z)*(k t/(t.T*(t.A+1)))*(-t.A*Eraw t 1 3)*1)*(-1)
    | change ((b.z+2)/b.z)*(-b.T*(b.A+1)/(b.A*k b))*(-b.A*Eraw b 3 2)*(-1) =
        (-1)*(((t.z+2)/t.z)*(-t.T*(t.A+1)/(t.A*k t))*(-t.A*Eraw t 1 2)*1)*1
    | change ((b.z+2)/b.z)*(-(b.A+1)/k b)*(Eraw b 2 1)*(-1) =
        1*(((t.z+2)/t.z)*(-(t.A+1)/k t)*(Eraw t 0 1)*1)*1
    | change ((b.z+2)/b.z)*(k b/(b.A*(b.A+1)))*(Eraw b 2 0)*(-1) =
        1*(((t.z+2)/t.z)*(k t/(t.A*(t.A+1)))*(Eraw t 0 0)*1)*1
    | change ((b.z+2)/b.z)*(k b/(b.T*(b.A+1)))*(Eraw b 2 3)*(-1) =
        1*(((t.z+2)/t.z)*(k t/(t.T*(t.A+1)))*(Eraw t 0 3)*1)*(-1)
    | change ((b.z+2)/b.z)*(-b.T*(b.A+1)/(b.A*k b))*(Eraw b 2 2)*(-1) =
        (-1)*(((t.z+2)/t.z)*(-t.T*(t.A+1)/(t.A*k t))*(Eraw t 0 2)*1)*1
  all_goals
    dsimp only [t]
    simp only [he0, he1, parityInvolution_k]
    dsimp only [parityInvolution]
    field_simp [u.A, u.T, u.A1, hk, u.z, u.z1] <;> ring

/-- Exact covariance of the original physical donor blocks. -/
theorem donor_parityInvolution (b : Base K) (u : UnitOpen b) (h : Fin 2) :
    donor b (parityOddIndex h) =
      Matrix.diagonal (parityLeftSign (K := K)) *
        donor (parityInvolution b) (parityEvenIndex h) *
          Matrix.diagonal parityRightSign := by
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, donor, Matrix.sub_apply]
  rw [H_parityInvolution]
  by_cases hij : i = j
  · subst j
    simp only [diag, E_parityInvolution b u, ↓reduceIte]
    ring
  · simp [diag, hij]

/-- Exact covariance of the original physical receiver blocks,
with the same two constant gauges as the donor. -/
theorem receiver_parityInvolution (b : Base K) (u : UnitOpen b) (h : Fin 2) :
    receiver b (parityOddIndex h) =
      Matrix.diagonal (parityLeftSign (K := K)) *
        receiver (parityInvolution b) (parityEvenIndex h) *
          Matrix.diagonal parityRightSign := by
  ext i j
  have hH := H_parityInvolution b (1-h) i j
  have hE := Eprime_parityInvolution b u (1-h) j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  fin_cases h
  all_goals first
    | change (1 : K)*(H b 3 i j-diag (Eprime b 3) i j) =
        parityLeftSign i*((1 : K)*(H (parityInvolution b) 1 i j-
          diag (Eprime (parityInvolution b) 1) i j))*parityRightSign j
    | change (-b.A⁻¹)*(H b 2 i j-diag (Eprime b 2) i j) =
        parityLeftSign i*((-b.A⁻¹)*(H (parityInvolution b) 0 i j-
          diag (Eprime (parityInvolution b) 0) i j))*parityRightSign j
  all_goals first
    | change H b 3 i j = parityLeftSign i*H (parityInvolution b) 1 i j*
        parityRightSign j at hH
    | change H b 2 i j = parityLeftSign i*H (parityInvolution b) 0 i j*
        parityRightSign j at hH
  all_goals first
    | change Eprime b 3 j = parityLeftSign j*Eprime (parityInvolution b) 1 j*
        parityRightSign j at hE
    | change Eprime b 2 j = parityLeftSign j*Eprime (parityInvolution b) 0 j*
        parityRightSign j at hE
  all_goals
    rw [hH]
    by_cases hij : i = j
    · subst j
      simp only [diag, hE, ↓reduceIte]
      ring
    · simp [diag, hij] <;> ring

/-- The left and right signs cancel in the determinant. -/
theorem donor_det_parityInvolution (b : Base K) (u : UnitOpen b) (h : Fin 2) :
    (donor b (parityOddIndex h)).det =
      (donor (parityInvolution b) (parityEvenIndex h)).det := by
  rw [donor_parityInvolution b u h, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal, Matrix.det_diagonal]
  norm_num [parityLeftSign, parityRightSign, Fin.prod_univ_succ]

theorem receiver_det_parityInvolution (b : Base K) (u : UnitOpen b) (h : Fin 2) :
    (receiver b (parityOddIndex h)).det =
      (receiver (parityInvolution b) (parityEvenIndex h)).det := by
  rw [receiver_parityInvolution b u h, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal, Matrix.det_diagonal]
  norm_num [parityLeftSign, parityRightSign, Fin.prod_univ_succ]


/-- Full eight-dimensional covariance, including the physical
`(s,r) ↦ (-s,-r)` lower block.  The right gauge swaps the two grades. -/
theorem D_parityInvolution_entry (b : Base K) (u : UnitOpen b)
    (h : Fin 2) (i j : Fin 8) :
    D b (parityOddIndex h) i j =
      parityLeftSign (Fin.ofNat 4 i.val) *
        D (parityInvolution b) (parityEvenIndex h) i (parityColumnSwap j) *
          parityRightSign (Fin.ofNat 4 j.val) := by
  have hp := congrFun (congrFun (donor_parityInvolution b u h)
    (Fin.ofNat 4 i.val)) (Fin.ofNat 4 j.val)
  have hm := congrFun (congrFun (donor_parityInvolution (flip b) u.flip h)
    (Fin.ofNat 4 i.val)) (Fin.ofNat 4 j.val)
  rw [parityInvolution_flip] at hm
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    norm_num [D, graded, parityEvenIndex, parityOddIndex, parityColumnSwap,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Fin.ofNat] at hp hm ⊢ <;>
    first | exact hp | exact hm | rfl

theorem R_parityInvolution_entry (b : Base K) (u : UnitOpen b)
    (h : Fin 2) (i j : Fin 8) :
    R b (parityOddIndex h) i j =
      parityLeftSign (Fin.ofNat 4 i.val) *
        R (parityInvolution b) (parityEvenIndex h) i (parityColumnSwap j) *
          parityRightSign (Fin.ofNat 4 j.val) := by
  have hp := congrFun (congrFun (receiver_parityInvolution b u h)
    (Fin.ofNat 4 i.val)) (Fin.ofNat 4 j.val)
  have hm := congrFun (congrFun (receiver_parityInvolution (flip b) u.flip h)
    (Fin.ofNat 4 i.val)) (Fin.ofNat 4 j.val)
  rw [parityInvolution_flip] at hm
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    norm_num [R, graded, parityEvenIndex, parityOddIndex, parityColumnSwap,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Fin.ofNat] at hp hm ⊢ <;>
    first | exact hp | exact hm | rfl

end Brent.Paper2.Nonlinear.PhysicalSource
