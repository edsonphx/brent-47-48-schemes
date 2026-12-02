import Brent.Paper2.Nonlinear.DonorCofactorGridTactic

/-! Exact source sample s=(-2). Each assertion is still a polynomial
identity in the four independent original graph coordinates A,T,z,w. -/
namespace Brent.Paper2.Nonlinear.DonorCofactorGrid
open PhysicalSource DonorCofactorSourceDegree
variable {K : Type*} [Field K] [CharZero K]
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem word02_negative_two_zero (b : Base K) :
    defect b 0 2 (-2) 0=0 := by
  donor_grid_certificate b

theorem word03_negative_two_zero (b : Base K) :
    defect b 0 3 (-2) 0=0 := by
  donor_grid_certificate b

theorem word23_negative_two_zero (b : Base K) :
    defect b 2 3 (-2) 0=0 := by
  donor_grid_certificate b

theorem word02_negative_two_one (b : Base K) :
    defect b 0 2 (-2) 1=0 := by
  donor_grid_certificate b

theorem word03_negative_two_one (b : Base K) :
    defect b 0 3 (-2) 1=0 := by
  donor_grid_certificate b

theorem word23_negative_two_one (b : Base K) :
    defect b 2 3 (-2) 1=0 := by
  donor_grid_certificate b

theorem word02_negative_two_negative_one (b : Base K) :
    defect b 0 2 (-2) (-1)=0 := by
  donor_grid_certificate b

theorem word03_negative_two_negative_one (b : Base K) :
    defect b 0 3 (-2) (-1)=0 := by
  donor_grid_certificate b

theorem word23_negative_two_negative_one (b : Base K) :
    defect b 2 3 (-2) (-1)=0 := by
  donor_grid_certificate b

theorem word02_negative_two_two (b : Base K) :
    defect b 0 2 (-2) 2=0 := by
  donor_grid_certificate b

theorem word03_negative_two_two (b : Base K) :
    defect b 0 3 (-2) 2=0 := by
  donor_grid_certificate b

theorem word23_negative_two_two (b : Base K) :
    defect b 2 3 (-2) 2=0 := by
  donor_grid_certificate b

theorem word02_negative_two_negative_two (b : Base K) :
    defect b 0 2 (-2) (-2)=0 := by
  donor_grid_certificate b

theorem word03_negative_two_negative_two (b : Base K) :
    defect b 0 3 (-2) (-2)=0 := by
  donor_grid_certificate b

theorem word23_negative_two_negative_two (b : Base K) :
    defect b 2 3 (-2) (-2)=0 := by
  donor_grid_certificate b

theorem word02_negative_two_three (b : Base K) :
    defect b 0 2 (-2) 3=0 := by
  donor_grid_certificate b

theorem word03_negative_two_three (b : Base K) :
    defect b 0 3 (-2) 3=0 := by
  donor_grid_certificate b

theorem word23_negative_two_three (b : Base K) :
    defect b 2 3 (-2) 3=0 := by
  donor_grid_certificate b

end Brent.Paper2.Nonlinear.DonorCofactorGrid
