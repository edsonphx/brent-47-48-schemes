import Brent.Paper2.Nonlinear.SourceAlternatingGraphWeights

namespace Brent.Paper2.Nonlinear.SourceAlternating
open PhysicalSource ReducedSourcePairing
variable {K : Type*} [Field K] [CharZero K]
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem graph_fl (b : Base K) :
    f b*L b=(b.T+1)^2*(b.w+b.z)*(b.z+2)*W b+4*b.T*G b := by
  rw [graph_G_L]
  simp [f,W,L]
  ring

theorem graph_dual (b : Base K) :
    (b.A-b.T)^2*b.w*(b.z+2)*f b=
      ((b.T+1)^2*b.w*(b.z+2)-4*b.T)*W b+4*b.T*G b := by
  rw [graph_G_W,graph_k]
  simp [f,W]
  ring

def coreResidual02 (b : Base K) : K :=
  let A := b.A; let T := b.T; let w := b.w
  let D := A-T; let E := T+1; let P := b.z+2; let U := w+b.z
  let H := E^2*w*P-4*T
  let X := f b; let Y := W b; let Z := L b; let J := G b; let c := cgNum b;
  A*H*w+4*A*T*U-D^2*U^2*P+c

def coreResidual03 (b : Base K) : K :=
  let A := b.A; let T := b.T; let w := b.w
  let D := A-T; let E := T+1; let P := b.z+2; let U := w+b.z
  let H := E^2*w*P-4*T
  let X := f b; let Y := W b; let Z := L b; let J := G b; let c := cgNum b;
  A*D^2*E^2*U*P^2*w^2-4*A*D^2*T*U*P*w+4*A*T*c-D^2*Z*U^2*P+Z*c

def coreResidual12 (b : Base K) : K :=
  let A := b.A; let T := b.T; let w := b.w
  let D := A-T; let E := T+1; let P := b.z+2; let U := w+b.z
  let H := E^2*w*P-4*T
  let X := f b; let Y := W b; let Z := L b; let J := G b; let c := cgNum b;
  -A*H*X*w+E^2*U^2*Y*P+4*J*T*U-c*X

def coreResidual13 (b : Base K) : K :=
  let A := b.A; let T := b.T; let w := b.w
  let D := A-T; let E := T+1; let P := b.z+2; let U := w+b.z
  let H := E^2*w*P-4*T
  let X := f b; let Y := W b; let Z := L b; let J := G b; let c := cgNum b;
  A*D^2*E^2*U*X*P^2*w^2-4*A*E^2*J*T*U*P*w-E^2*Z*U^2*Y*P-4*J*T*c+Z*c*X

def coreResidual20 (b : Base K) : K :=
  let A := b.A; let T := b.T; let w := b.w
  let D := A-T; let E := T+1; let P := b.z+2; let U := w+b.z
  let H := E^2*w*P-4*T
  let X := f b; let Y := W b; let Z := L b; let J := G b; let c := cgNum b;
  A*D^2*X*P*w^2-4*A*J*T*w-Z*U*Y+Y*c

def coreResidual21 (b : Base K) : K :=
  let A := b.A; let T := b.T; let w := b.w
  let D := A-T; let E := T+1; let P := b.z+2; let U := w+b.z
  let H := E^2*w*P-4*T
  let X := f b; let Y := W b; let Z := L b; let J := G b; let c := cgNum b;
  A*E^2*P*w^2-4*A*T*w-Z*U+c

def coreResidual30 (b : Base K) : K :=
  let A := b.A; let T := b.T; let w := b.w
  let D := A-T; let E := T+1; let P := b.z+2; let U := w+b.z
  let H := E^2*w*P-4*T
  let X := f b; let Y := W b; let Z := L b; let J := G b; let c := cgNum b;
  -A*D^2*H*X*P*w^2+D^2*E^2*U^2*Y*P^2*w+4*D^2*J*T*U*P*w-4*J*T*c-H*Y*c

def coreResidual31 (b : Base K) : K :=
  let A := b.A; let T := b.T; let w := b.w
  let D := A-T; let E := T+1; let P := b.z+2; let U := w+b.z
  let H := E^2*w*P-4*T
  let X := f b; let Y := W b; let Z := L b; let J := G b; let c := cgNum b;
  -A*E^2*H*P*w^2-4*A*E^2*T*U*P*w+D^2*E^2*U^2*P^2*w-H*c-4*T*c

theorem coreResidual02_zero (b : Base K) : coreResidual02 b=0 := by
  unfold coreResidual02
  rw [graph_cg_L]
  simp only [L]
  ring

theorem coreResidual03_zero (b : Base K) : coreResidual03 b=0 := by
  unfold coreResidual03
  simp only [graph_cg_L,L]
  ring

theorem coreResidual12_zero (b : Base K) : coreResidual12 b=0 := by
  unfold coreResidual12
  linear_combination -(b.w+b.z)*(graph_fl b)-f b*(graph_cg_L b)

theorem coreResidual20_zero (b : Base K) : coreResidual20 b=0 := by
  unfold coreResidual20
  linear_combination (b.A*b.w)*(graph_dual b)+W b*(graph_cg_L b)

theorem coreResidual13_zero (b : Base K) : coreResidual13 b=0 := by
  have h := coreResidual20_zero b
  unfold coreResidual20 at h
  unfold coreResidual13
  linear_combination (b.T+1)^2*(b.w+b.z)*(b.z+2)*h+cgNum b*(graph_fl b)

theorem coreResidual21_zero (b : Base K) : coreResidual21 b=0 := by
  unfold coreResidual21
  linear_combination graph_cg_L b

theorem coreResidual30_zero (b : Base K) : coreResidual30 b=0 := by
  unfold coreResidual30
  linear_combination
    -((b.A-b.T)^2*(b.z+2)*b.w*f b)*(graph_cg_L b)-
      ((b.A-b.T)^2*(b.w+b.z)*(b.z+2)*b.w)*(graph_fl b)+
      cgNum b*(graph_dual b)

theorem coreResidual31_zero (b : Base K) : coreResidual31 b=0 := by
  have h := coreResidual02_zero b
  unfold coreResidual02 at h
  unfold coreResidual31
  linear_combination -((b.T+1)^2*(b.z+2)*b.w)*h

theorem graphCore_entry02 (b : Base K) : graphCore b 0 2=0 := by
  calc
    graphCore b 0 2=((b.A-b.T)*(b.T+1)^2*G b*(b.w+b.z)*(b.z+2)^2*(b.z+1)*b.w^2*b.z)*coreResidual02 b := by
      change (b.w*G b)*
        (cgDen b*((b.T+1)*(b.z+2)*b.w)*(b.A*b.z*(b.z+1)*((b.T+1)^2*b.w*(b.z+2)-4*b.T))-
          cgNum b*((b.T+1)*(b.z+2)*b.w)*(-b.z*(b.A-b.T)*(b.T+1)*(b.w+b.z)*(b.z+1)*(b.z+2))+
          cgDen b*((b.w+b.z)*(b.z+2)*(b.A-b.T))*(-b.z*(b.A-b.T)*(b.T+1)*(b.w+b.z)*(b.z+1)*(b.z+2)))+
        4*b.A*b.T*pairingScalar b*(cgDen b*(b.T+1)-cgNum b*(0))=_
      simp only [cgDen,pairingScalar,coreResidual02]
      generalize hd : b.A-b.T=D
      generalize he : b.T+1=E
      generalize hp : b.z+2=P
      generalize hu : b.w+b.z=U
      generalize hv : b.z+1=V
      ring
    _=0 := by rw [coreResidual02_zero,mul_zero]

theorem graphCore_entry03 (b : Base K) : graphCore b 0 3=0 := by
  calc
    graphCore b 0 3=((b.T+1)*G b*(b.w+b.z)*(b.z+2)*(b.z+1)*b.w*b.z)*coreResidual03 b := by
      change ((b.w+b.z)*G b)*
        (cgDen b*((b.T+1)*(b.z+2)*b.w)*(b.A*b.w*b.z*(b.A-b.T)*(b.T+1)*(b.z+1)*(b.z+2))-
          cgNum b*((b.T+1)*(b.z+2)*b.w)*(-b.z*(b.z+1)*L b)+
          cgDen b*((b.w+b.z)*(b.z+2)*(b.A-b.T))*(-b.z*(b.z+1)*L b))+
        4*b.A*b.T*pairingScalar b*(cgDen b*(-(b.A-b.T))-cgNum b*(-(b.T+1)))=_
      simp only [cgDen,pairingScalar,coreResidual03]
      generalize hd : b.A-b.T=D
      generalize he : b.T+1=E
      generalize hp : b.z+2=P
      generalize hu : b.w+b.z=U
      generalize hv : b.z+1=V
      ring
    _=0 := by rw [coreResidual03_zero,mul_zero]

theorem graphCore_entry12 (b : Base K) : graphCore b 1 2=0 := by
  calc
    graphCore b 1 2=(b.A*(b.A-b.T)^2*(b.T+1)*(b.w+b.z)*(b.z+2)^2*(b.z+1)*b.w^2*b.z)*coreResidual12 b := by
      change (b.w)*
        (cgDen b*(-f b*(b.z+2)*b.w*b.A*(b.A-b.T))*(b.A*b.z*(b.z+1)*((b.T+1)^2*b.w*(b.z+2)-4*b.T))-
          cgNum b*(-f b*(b.z+2)*b.w*b.A*(b.A-b.T))*(-b.z*(b.A-b.T)*(b.T+1)*(b.w+b.z)*(b.z+1)*(b.z+2))+
          cgDen b*(-(b.T+1)*(b.w+b.z)*(b.z+2)*b.A*W b)*(-b.z*(b.A-b.T)*(b.T+1)*(b.w+b.z)*(b.z+1)*(b.z+2)))+
        4*b.A*b.T*pairingScalar b*(cgDen b*(b.A-b.T)-cgNum b*(0))=_
      simp only [cgDen,pairingScalar,coreResidual12]
      generalize hd : b.A-b.T=D
      generalize he : b.T+1=E
      generalize hp : b.z+2=P
      generalize hu : b.w+b.z=U
      generalize hv : b.z+1=V
      ring
    _=0 := by rw [coreResidual12_zero,mul_zero]

theorem graphCore_entry13 (b : Base K) : graphCore b 1 3=0 := by
  calc
    graphCore b 1 3=(-b.A*(b.A-b.T)*(b.w+b.z)*(b.z+2)*(b.z+1)*b.w*b.z)*coreResidual13 b := by
      change (b.w+b.z)*
        (cgDen b*(-f b*(b.z+2)*b.w*b.A*(b.A-b.T))*(b.A*b.w*b.z*(b.A-b.T)*(b.T+1)*(b.z+1)*(b.z+2))-
          cgNum b*(-f b*(b.z+2)*b.w*b.A*(b.A-b.T))*(-b.z*(b.z+1)*L b)+
          cgDen b*(-(b.T+1)*(b.w+b.z)*(b.z+2)*b.A*W b)*(-b.z*(b.z+1)*L b))+
        4*b.A*b.T*pairingScalar b*(cgDen b*(b.A*(b.T+1))-cgNum b*(-(b.A-b.T)))=_
      simp only [cgDen,pairingScalar,coreResidual13]
      generalize hd : b.A-b.T=D
      generalize he : b.T+1=E
      generalize hp : b.z+2=P
      generalize hu : b.w+b.z=U
      generalize hv : b.z+1=V
      ring
    _=0 := by rw [coreResidual13_zero,mul_zero]

theorem graphCore_entry20 (b : Base K) : graphCore b 2 0=0 := by
  calc
    graphCore b 2 0=(-(b.A-b.T)*(b.T+1)^2*(b.w+b.z)^2*(b.z+2)^2*(b.z+1)*b.w*b.z)*coreResidual20 b := by
      change (b.z*(b.z+2)*(b.w+b.z))*
        (cgDen b*((b.T+1)*(b.z+2)*b.w*(b.A-b.T))*(-b.A*b.w*(b.A-b.T)*(b.z+1)*f b)-
          cgNum b*((b.T+1)*(b.z+2)*b.w*(b.A-b.T))*((b.T+1)*(b.w+b.z)*(b.z+1)*W b)+
          cgDen b*(L b)*((b.T+1)*(b.w+b.z)*(b.z+1)*W b))+
        4*b.A*b.T*pairingScalar b*(cgDen b*(b.T+1)-cgNum b*(0))=_
      simp only [cgDen,pairingScalar,coreResidual20]
      generalize hd : b.A-b.T=D
      generalize he : b.T+1=E
      generalize hp : b.z+2=P
      generalize hu : b.w+b.z=U
      generalize hv : b.z+1=V
      ring
    _=0 := by rw [coreResidual20_zero,mul_zero]

theorem graphCore_entry21 (b : Base K) : graphCore b 2 1=0 := by
  calc
    graphCore b 2 1=(-(b.A-b.T)^2*(b.T+1)*G b*(b.w+b.z)^2*(b.z+2)^2*(b.z+1)*b.w*b.z)*coreResidual21 b := by
      change (b.z*(b.z+2)*(b.w+b.z)*G b)*
        (cgDen b*((b.T+1)*(b.z+2)*b.w*(b.A-b.T))*(-b.A*b.w*(b.T+1)*(b.z+1))-
          cgNum b*((b.T+1)*(b.z+2)*b.w*(b.A-b.T))*((b.A-b.T)*(b.w+b.z)*(b.z+1))+
          cgDen b*(L b)*((b.A-b.T)*(b.w+b.z)*(b.z+1)))+
        4*b.A*b.T*pairingScalar b*(cgDen b*(b.A-b.T)-cgNum b*(0))=_
      simp only [cgDen,pairingScalar,coreResidual21]
      generalize hd : b.A-b.T=D
      generalize he : b.T+1=E
      generalize hp : b.z+2=P
      generalize hu : b.w+b.z=U
      generalize hv : b.z+1=V
      ring
    _=0 := by rw [coreResidual21_zero,mul_zero]

theorem graphCore_entry30 (b : Base K) : graphCore b 3 0=0 := by
  calc
    graphCore b 3 0=(-b.A*(b.T+1)*(b.w+b.z)*(b.z+2)*(b.z+1)*b.w*b.z)*coreResidual30 b := by
      change (b.z*(b.z+2)*b.w)*
        (cgDen b*(-b.A*((b.T+1)^2*b.w*(b.z+2)-4*b.T))*(-b.A*b.w*(b.A-b.T)*(b.z+1)*f b)-
          cgNum b*(-b.A*((b.T+1)^2*b.w*(b.z+2)-4*b.T))*((b.T+1)*(b.w+b.z)*(b.z+1)*W b)+
          cgDen b*(-(b.T+1)*(b.w+b.z)*(b.z+2)*b.A*(b.A-b.T))*((b.T+1)*(b.w+b.z)*(b.z+1)*W b))+
        4*b.A*b.T*pairingScalar b*(cgDen b*(-(b.A-b.T))-cgNum b*(-(b.T+1)))=_
      simp only [cgDen,pairingScalar,coreResidual30]
      generalize hd : b.A-b.T=D
      generalize he : b.T+1=E
      generalize hp : b.z+2=P
      generalize hu : b.w+b.z=U
      generalize hv : b.z+1=V
      ring
    _=0 := by rw [coreResidual30_zero,mul_zero]

theorem graphCore_entry31 (b : Base K) : graphCore b 3 1=0 := by
  calc
    graphCore b 3 1=(-b.A*(b.A-b.T)*G b*(b.w+b.z)*(b.z+2)*(b.z+1)*b.w*b.z)*coreResidual31 b := by
      change (b.z*(b.z+2)*b.w*G b)*
        (cgDen b*(-b.A*((b.T+1)^2*b.w*(b.z+2)-4*b.T))*(-b.A*b.w*(b.T+1)*(b.z+1))-
          cgNum b*(-b.A*((b.T+1)^2*b.w*(b.z+2)-4*b.T))*((b.A-b.T)*(b.w+b.z)*(b.z+1))+
          cgDen b*(-(b.T+1)*(b.w+b.z)*(b.z+2)*b.A*(b.A-b.T))*((b.A-b.T)*(b.w+b.z)*(b.z+1)))+
        4*b.A*b.T*pairingScalar b*(cgDen b*(b.A*(b.T+1))-cgNum b*(-(b.A-b.T)))=_
      simp only [cgDen,pairingScalar,coreResidual31]
      generalize hd : b.A-b.T=D
      generalize he : b.T+1=E
      generalize hp : b.z+2=P
      generalize hu : b.w+b.z=U
      generalize hv : b.z+1=V
      ring
    _=0 := by rw [coreResidual31_zero,mul_zero]

theorem graphCore_zero (b : Base K) (i j : Fin 4) : graphCore b i j=0 := by
  fin_cases i <;> fin_cases j
  · simp [graphCore,pairingWeight,crossWeight,squareWeight]
  · simp [graphCore,pairingWeight,crossWeight,squareWeight]
  · exact graphCore_entry02 b
  · exact graphCore_entry03 b
  · simp [graphCore,pairingWeight,crossWeight,squareWeight]
  · simp [graphCore,pairingWeight,crossWeight,squareWeight]
  · exact graphCore_entry12 b
  · exact graphCore_entry13 b
  · exact graphCore_entry20 b
  · exact graphCore_entry21 b
  · simp [graphCore,pairingWeight,crossWeight,squareWeight]
  · simp [graphCore,pairingWeight,crossWeight,squareWeight]
  · exact graphCore_entry30 b
  · exact graphCore_entry31 b
  · simp [graphCore,pairingWeight,crossWeight,squareWeight]
  · simp [graphCore,pairingWeight,crossWeight,squareWeight]

end Brent.Paper2.Nonlinear.SourceAlternating
