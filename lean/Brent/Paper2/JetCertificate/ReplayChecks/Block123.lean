import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [3936,3968). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node3936 : checkNode (3936 : NodeIndex) = true := by
  decide +kernel

private theorem node3937 : checkNode (3937 : NodeIndex) = true := by
  decide +kernel

private theorem node3938 : checkNode (3938 : NodeIndex) = true := by
  decide +kernel

private theorem node3939 : checkNode (3939 : NodeIndex) = true := by
  decide +kernel

private theorem node3940 : checkNode (3940 : NodeIndex) = true := by
  decide +kernel

private theorem node3941 : checkNode (3941 : NodeIndex) = true := by
  decide +kernel

private theorem node3942 : checkNode (3942 : NodeIndex) = true := by
  decide +kernel

private theorem node3943 : checkNode (3943 : NodeIndex) = true := by
  decide +kernel

private theorem node3944 : checkNode (3944 : NodeIndex) = true := by
  decide +kernel

private theorem node3945 : checkNode (3945 : NodeIndex) = true := by
  decide +kernel

private theorem node3946 : checkNode (3946 : NodeIndex) = true := by
  decide +kernel

private theorem node3947 : checkNode (3947 : NodeIndex) = true := by
  decide +kernel

private theorem node3948 : checkNode (3948 : NodeIndex) = true := by
  decide +kernel

private theorem node3949 : checkNode (3949 : NodeIndex) = true := by
  decide +kernel

private theorem node3950 : checkNode (3950 : NodeIndex) = true := by
  decide +kernel

private theorem node3951 : checkNode (3951 : NodeIndex) = true := by
  decide +kernel

private theorem node3952 : checkNode (3952 : NodeIndex) = true := by
  decide +kernel

private theorem node3953 : checkNode (3953 : NodeIndex) = true := by
  decide +kernel

private theorem node3954 : checkNode (3954 : NodeIndex) = true := by
  decide +kernel

private theorem node3955 : checkNode (3955 : NodeIndex) = true := by
  decide +kernel

private theorem node3956 : checkNode (3956 : NodeIndex) = true := by
  decide +kernel

private theorem node3957 : checkNode (3957 : NodeIndex) = true := by
  decide +kernel

private theorem node3958 : checkNode (3958 : NodeIndex) = true := by
  decide +kernel

private theorem node3959 : checkNode (3959 : NodeIndex) = true := by
  decide +kernel

private theorem node3960 : checkNode (3960 : NodeIndex) = true := by
  decide +kernel

private theorem node3961 : checkNode (3961 : NodeIndex) = true := by
  decide +kernel

private theorem node3962 : checkNode (3962 : NodeIndex) = true := by
  decide +kernel

private theorem node3963 : checkNode (3963 : NodeIndex) = true := by
  decide +kernel

private theorem node3964 : checkNode (3964 : NodeIndex) = true := by
  decide +kernel

private theorem node3965 : checkNode (3965 : NodeIndex) = true := by
  decide +kernel

private theorem node3966 : checkNode (3966 : NodeIndex) = true := by
  decide +kernel

private theorem node3967 : checkNode (3967 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock123 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (3936 + i.val)) = true := by
  fin_cases i
  · exact node3936
  · exact node3937
  · exact node3938
  · exact node3939
  · exact node3940
  · exact node3941
  · exact node3942
  · exact node3943
  · exact node3944
  · exact node3945
  · exact node3946
  · exact node3947
  · exact node3948
  · exact node3949
  · exact node3950
  · exact node3951
  · exact node3952
  · exact node3953
  · exact node3954
  · exact node3955
  · exact node3956
  · exact node3957
  · exact node3958
  · exact node3959
  · exact node3960
  · exact node3961
  · exact node3962
  · exact node3963
  · exact node3964
  · exact node3965
  · exact node3966
  · exact node3967

end Brent.Paper2.JetCertificate
