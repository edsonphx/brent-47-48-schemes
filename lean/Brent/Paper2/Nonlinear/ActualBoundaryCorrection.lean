import Brent.Paper2.Nonlinear.GraphMatrixIdentities
import Brent.Paper2.Nonlinear.EtaArchive

/-! The actual four-slot correction disappears on the boundary
and has an explicit factor of u on every ruling. No hypothesis
on the numerical value of the correction is used in this identity. -/
namespace Brent.Paper2.Nonlinear.Receiving
open PhysicalSource
open scoped BigOperators
variable {K : Type*} [Field K] [DecidableEq K]

def etaRow (s : Source K) : Fin 4 → K := ![0,s.eta 0,s.eta 1,s.eta 2]
def boundaryMix (s : Source K) (v : Input K) (j : Fin 4) : K :=
  v.a*boundaryRow s.base (gauge s.base) 0 j+
    mn s v*boundaryRow s.base (gauge s.base) 1 j+
    v.b*boundaryRow s.base (gauge s.base) 2 j

theorem correction_factor (s : Source K) (v : Input K) :
    cg s.base.physical*v.a+mn s v+s.base.A*v.b=
      v.u*((ruling s.base (gauge s.base)) 0*v.b-
        (ruling s.base (gauge s.base)) 1*v.a) := by
  unfold mn
  ring

theorem oddMix_exact (s : Source K) (v : Input K) (j : Fin 4) :
    oddMix s v j=boundaryMix s v j+
      v.u*((ruling s.base (gauge s.base)) 0*v.b-
        (ruling s.base (gauge s.base)) 1*v.a)*etaRow s j := by
  have h := correction_factor s v
  have hx0 : xi s.base 0=cg s.base.physical := rfl
  have hx1 : xi s.base 1=1 := rfl
  have hx2 : xi s.base 2=s.base.A := rfl
  unfold oddMix mixing boundaryMix etaRow
  simp only [hx0,hx1,hx2]
  linear_combination (![0,s.eta 0,s.eta 1,s.eta 2] : Fin 4 → K) j*h

theorem boundary_oddMix (b : GraphBase K) (eta eta' : Fin 3 → K)
    (a d : K) (j : Fin 4) :
    oddMix ⟨b,eta⟩ ⟨0,a,d⟩ j=oddMix ⟨b,eta'⟩ ⟨0,a,d⟩ j := by
  rw [oddMix_exact,oddMix_exact]
  simp [boundaryMix,mn]

theorem boundary_L (s : Source K) (a d : K) (hQ : (Q s.base).det≠0) :
    L s ⟨0,a,d⟩=1 := by
  simp only [L,S,cache_eq,zero_smul,add_zero]
  exact inv_right _ hQ

theorem boundary_receiving_independent (b : GraphBase K) (eta eta' : Fin 3 → K)
    (a d : K) (h : Fin 4) :
    receiving ⟨b,eta⟩ ⟨0,a,d⟩ h=receiving ⟨b,eta'⟩ ⟨0,a,d⟩ h := by
  unfold receiving qo
  simp only [boundary_oddMix b eta eta'] <;> rfl

theorem actual_boundary_independent (b : GraphBase K) (a d : K) (h : Fin 4) :
    receiving (EtaArchive.actualSource b) ⟨0,a,d⟩ h=receiving ⟨b,fun _ => 0⟩ ⟨0,a,d⟩ h :=
  boundary_receiving_independent b _ _ a d h

end Brent.Paper2.Nonlinear.Receiving
