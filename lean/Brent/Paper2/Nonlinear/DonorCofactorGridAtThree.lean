import Brent.Paper2.Nonlinear.DonorCofactorGridTactic

/-! Exact source sample s=3. Each assertion is still a polynomial
identity in the four independent original graph coordinates A,T,z,w. -/
namespace Brent.Paper2.Nonlinear.DonorCofactorGrid
open PhysicalSource DonorCofactorSourceDegree
variable {K : Type*} [Field K] [CharZero K]
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem word02_three_zero (b : Base K) :
    defect b 0 2 3 0=0 := by
  donor_grid_certificate b

theorem word03_three_zero (b : Base K) :
    defect b 0 3 3 0=0 := by
  donor_grid_certificate b

theorem word23_three_zero (b : Base K) :
    defect b 2 3 3 0=0 := by
  donor_grid_certificate b

theorem word02_three_one (b : Base K) :
    defect b 0 2 3 1=0 := by
  donor_grid_certificate b

theorem word03_three_one (b : Base K) :
    defect b 0 3 3 1=0 := by
  donor_grid_certificate b

theorem word23_three_one (b : Base K) :
    defect b 2 3 3 1=0 := by
  donor_grid_certificate b

theorem word02_three_negative_one (b : Base K) :
    defect b 0 2 3 (-1)=0 := by
  donor_grid_certificate b

theorem word03_three_negative_one (b : Base K) :
    defect b 0 3 3 (-1)=0 := by
  donor_grid_certificate b

theorem word23_three_negative_one (b : Base K) :
    defect b 2 3 3 (-1)=0 := by
  donor_grid_certificate b

theorem word02_three_two (b : Base K) :
    defect b 0 2 3 2=0 := by
  donor_grid_certificate b

theorem word03_three_two (b : Base K) :
    defect b 0 3 3 2=0 := by
  donor_grid_certificate b

theorem word23_three_two (b : Base K) :
    defect b 2 3 3 2=0 := by
  donor_grid_certificate b

theorem word02_three_negative_two (b : Base K) :
    defect b 0 2 3 (-2)=0 := by
  donor_grid_certificate b

theorem word03_three_negative_two (b : Base K) :
    defect b 0 3 3 (-2)=0 := by
  donor_grid_certificate b

theorem word23_three_negative_two (b : Base K) :
    defect b 2 3 3 (-2)=0 := by
  donor_grid_certificate b

theorem word02_three_three (b : Base K) :
    defect b 0 2 3 3=0 := by
  donor_grid_certificate b

theorem word03_three_three (b : Base K) :
    defect b 0 3 3 3=0 := by
  donor_grid_certificate b

theorem word23_three_three (b : Base K) :
    defect b 2 3 3 3=0 := by
  donor_grid_certificate b

end Brent.Paper2.Nonlinear.DonorCofactorGrid
