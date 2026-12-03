import Brent.Paper2.Archive.SectionBinding.Certified

/-! The explicit rational change between raw five-base parameters
and the normalized t2=1 slice, with its inverse on the marked-unit
open. The inverse is an algebraic identity, not a rank estimate. -/
namespace Brent.Paper2.Archive.NormalizedBaseMap
open SparseRat TransportCheck
open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K]

def H (s : Fin 5 → K) : K :=
  s 0*(s 1+s 2*s 4)-s 1*s 2*s 4

def a (s : Fin 5 → K) : K :=
  s 0*s 1*(s 1+s 2*s 4)/(2*H s)

def b (s : Fin 5 → K) : K :=
  s 0*(2-s 1)*(s 1+s 2*s 4)/(2*H s)

def c (s : Fin 5 → K) : K :=
  s 1*(s 1+s 2*s 4)/(2*s 2^2*s 4)

def d (s : Fin 5 → K) : K := s 1/(s 2*s 4)

def forward (s : Fin 5 → K) : Fin 6 → K :=
  ![a s,b s,1,s 3,c s,d s]

def inverse (t : Fin 6 → K) : Fin 5 → K :=
  let A := t 0
  let S := t 0+t 1
  let C := t 4
  let D := t 5
  ![2*A/((S-1)*(D+1)),2*A/S,A*(D+1)/(C*S),t 3,2*C/(D*(D+1))]

theorem sum_ab (s : Fin 5 → K) (hH : H s≠0) :
    a s+b s=s 0*(s 1+s 2*s 4)/H s := by
  unfold a b
  field_simp [hH]
  ring

theorem sum_ab_sub_one (s : Fin 5 → K) (hH : H s≠0) :
    a s+b s-1=s 1*s 2*s 4/H s := by
  rw [sum_ab s hH]
  unfold H at *
  field_simp [hH]
  ring

theorem d_add_one (s : Fin 5 → K) (h2 : s 2≠0) (h4 : s 4≠0) :
    d s+1=(s 1+s 2*s 4)/(s 2*s 4) := by
  unfold d
  field_simp [h2,h4]

theorem inverse_forward (s : Fin 5 → K)
    (h0 : s 0≠0) (h1 : s 1≠0) (h2 : s 2≠0) (h4 : s 4≠0)
    (hS : s 1+s 2*s 4≠0) (hH : H s≠0) :
    inverse (forward s)=s := by
  funext i
  fin_cases i
  · change 2*a s/((a s+b s-1)*(d s+1))=s 0
    rw [sum_ab_sub_one s hH,d_add_one s h2 h4]
    unfold a
    field_simp [h0,h1,h2,h4,hS,hH]
    ring
  · change 2*a s/(a s+b s)=s 1
    rw [sum_ab s hH]
    unfold a
    field_simp [h0,hS,hH]
    ring
  · change a s*(d s+1)/(c s*(a s+b s))=s 2
    rw [d_add_one s h2 h4,sum_ab s hH]
    unfold a c
    field_simp [h0,h1,h2,h4,hS,hH]
    ring
  · rfl
  · change 2*c s/(d s*(d s+1))=s 4
    rw [d_add_one s h2 h4]
    unfold c d
    field_simp [h1,h2,h4,hS]
    ring

theorem marked_forward :
    forward (fun _ : Fin 5 => (1 : Rat))=(fun _ : Fin 6 => 1) := by
  funext i
  fin_cases i <;> norm_num [forward,a,b,c,d,H]

theorem marked_inverse :
    inverse (fun _ : Fin 6 => (1 : Rat))=(fun _ : Fin 5 => 1) := by
  funext i
  fin_cases i <;> norm_num [inverse]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem archive_coordinate_mark_factored : ∀ i : Fin 6,
    let f := NormalizedSection.coordinate i
    f.scalar * NormalizedSection.factorMarks f.numerator =
      NormalizedSection.factorMarks f.denominator := by decide +kernel

/-- The six source-coordinate fractions at the mark really give
the normalized marked base. -/
theorem archive_coordinate_mark : ∀ i : Fin 6,
    mark (SectionBinding.N i)=mark (SectionBinding.D i) := by
  intro i
  unfold SectionBinding.N SectionBinding.D
  rw [NormalizedSection.num_mark, NormalizedSection.den_mark]
  exact archive_coordinate_mark_factored i

end Brent.Paper2.Archive.NormalizedBaseMap
