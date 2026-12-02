import Brent.Paper2.Nonlinear.EtaNumeratorPolynomials
import Brent.Paper2.Nonlinear.DonorDivisionWords

/-! Exact characteristic-zero donor division. The thirty-two scalar
certificates are independent declarations. The common factors have
already been removed by DonorDivisionWords, not by evaluation at
a finite collection of points. -/
namespace Brent.Paper2.Nonlinear.Receiving.DonorDivisionPolynomial
open PhysicalSource SourceAlternating DonorDivisionWords
open DonorDivisionBoundary GraphReflection EtaDivisionData
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def mix (p : Base K) (M : M2 (K:=K)) (h : Fin 2) : M4 (K:=K) :=
  M h 0 • DonorPolynomial.P p 2+M h 1 • DonorPolynomial.P p 3

def scale (p : Base K) : K :=
  4*p.A^2*p.T*p.r*p.z*(p.z+2)*p.w*(p.w+p.z)*G p

def residue (p : Base K) (h : Fin 2) : M4 (K:=K) :=
  (p.A*p.w) • ((JRed p*L0Red p)*mix p (oddAN p) h)+
  (p.w+p.z) • ((JRed p*L1Red p)*mix p (cNumer p) h)+
  scale p • mix p (etaNumer p) h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_000 (p : Base K) : residue p 0 0 0=0 := by
  simp [residue,scale,mix,etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
    JRed,L0Red,L1Red,f10P,f16P,f17P,f18P,f10Terms,f16Terms,f17Terms,
    f18Terms,value,Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    DonorPolynomial.graphPoly,flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_001 (p : Base K) : residue p 0 0 1=0 := by
  simp [residue,scale,mix,etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
    JRed,L0Red,L1Red,f10P,f16P,f17P,f18P,f10Terms,f16Terms,f17Terms,
    f18Terms,value,Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    DonorPolynomial.graphPoly,flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_002 (p : Base K) : residue p 0 0 2=0 := by
  simp [residue,scale,mix,etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
    JRed,L0Red,L1Red,f10P,f16P,f17P,f18P,f10Terms,f16Terms,f17Terms,
    f18Terms,value,Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    DonorPolynomial.graphPoly,flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_003 (p : Base K) : residue p 0 0 3=0 := by
  simp [residue,scale,mix,etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
    JRed,L0Red,L1Red,f10P,f16P,f17P,f18P,f10Terms,f16Terms,f17Terms,
    f18Terms,value,Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    DonorPolynomial.graphPoly,flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_010 (p : Base K) : residue p 0 1 0=0 := by
  simp [residue,scale,mix,etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
    JRed,L0Red,L1Red,f10P,f16P,f17P,f18P,f10Terms,f16Terms,f17Terms,
    f18Terms,value,Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    DonorPolynomial.graphPoly,flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_011 (p : Base K) : residue p 0 1 1=0 := by
  simp [residue,scale,mix,etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
    JRed,L0Red,L1Red,f10P,f16P,f17P,f18P,f10Terms,f16Terms,f17Terms,
    f18Terms,value,Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    DonorPolynomial.graphPoly,flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_012 (p : Base K) : residue p 0 1 2=0 := by
  simp [residue,scale,mix,etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
    JRed,L0Red,L1Red,f10P,f16P,f17P,f18P,f10Terms,f16Terms,f17Terms,
    f18Terms,value,Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    DonorPolynomial.graphPoly,flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_013 (p : Base K) : residue p 0 1 3=0 := by
  simp [residue,scale,mix,etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
    JRed,L0Red,L1Red,f10P,f16P,f17P,f18P,f10Terms,f16Terms,f17Terms,
    f18Terms,value,Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    DonorPolynomial.graphPoly,flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_020 (p : Base K) : residue p 0 2 0=0 := by
  simp [residue,scale,mix,etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
    JRed,L0Red,L1Red,f10P,f16P,f17P,f18P,f10Terms,f16Terms,f17Terms,
    f18Terms,value,Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    DonorPolynomial.graphPoly,flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_021 (p : Base K) : residue p 0 2 1=0 := by
  simp [residue,scale,mix,etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
    JRed,L0Red,L1Red,f10P,f16P,f17P,f18P,f10Terms,f16Terms,f17Terms,
    f18Terms,value,Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    DonorPolynomial.graphPoly,flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_022 (p : Base K) : residue p 0 2 2=0 := by
  simp [residue,scale,mix,etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
    JRed,L0Red,L1Red,f10P,f16P,f17P,f18P,f10Terms,f16Terms,f17Terms,
    f18Terms,value,Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    DonorPolynomial.graphPoly,flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_023 (p : Base K) : residue p 0 2 3=0 := by
  simp [residue,scale,mix,etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
    JRed,L0Red,L1Red,f10P,f16P,f17P,f18P,f10Terms,f16Terms,f17Terms,
    f18Terms,value,Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    DonorPolynomial.graphPoly,flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_030 (p : Base K) : residue p 0 3 0=0 := by
  simp [residue,scale,mix,etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
    JRed,L0Red,L1Red,f10P,f16P,f17P,f18P,f10Terms,f16Terms,f17Terms,
    f18Terms,value,Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    DonorPolynomial.graphPoly,flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_031 (p : Base K) : residue p 0 3 1=0 := by
  simp [residue,scale,mix,etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
    JRed,L0Red,L1Red,f10P,f16P,f17P,f18P,f10Terms,f16Terms,f17Terms,
    f18Terms,value,Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    DonorPolynomial.graphPoly,flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_032 (p : Base K) : residue p 0 3 2=0 := by
  simp [residue,scale,mix,etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
    JRed,L0Red,L1Red,f10P,f16P,f17P,f18P,f10Terms,f16Terms,f17Terms,
    f18Terms,value,Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    DonorPolynomial.graphPoly,flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_033 (p : Base K) : residue p 0 3 3=0 := by
  simp [residue,scale,mix,etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
    JRed,L0Red,L1Red,f10P,f16P,f17P,f18P,f10Terms,f16Terms,f17Terms,
    f18Terms,value,Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    DonorPolynomial.graphPoly,flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_100 (p : Base K) : residue p 1 0 0=0 := by
  simp [residue,scale,mix,etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
    JRed,L0Red,L1Red,f10P,f16P,f17P,f18P,f10Terms,f16Terms,f17Terms,
    f18Terms,value,Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    DonorPolynomial.graphPoly,flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_101 (p : Base K) : residue p 1 0 1=0 := by
  simp [residue,scale,mix,etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
    JRed,L0Red,L1Red,f10P,f16P,f17P,f18P,f10Terms,f16Terms,f17Terms,
    f18Terms,value,Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    DonorPolynomial.graphPoly,flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_102 (p : Base K) : residue p 1 0 2=0 := by
  simp [residue,scale,mix,etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
    JRed,L0Red,L1Red,f10P,f16P,f17P,f18P,f10Terms,f16Terms,f17Terms,
    f18Terms,value,Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    DonorPolynomial.graphPoly,flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_103 (p : Base K) : residue p 1 0 3=0 := by
  simp [residue,scale,mix,etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
    JRed,L0Red,L1Red,f10P,f16P,f17P,f18P,f10Terms,f16Terms,f17Terms,
    f18Terms,value,Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    DonorPolynomial.graphPoly,flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_110 (p : Base K) : residue p 1 1 0=0 := by
  simp [residue,scale,mix,etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
    JRed,L0Red,L1Red,f10P,f16P,f17P,f18P,f10Terms,f16Terms,f17Terms,
    f18Terms,value,Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    DonorPolynomial.graphPoly,flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_111 (p : Base K) : residue p 1 1 1=0 := by
  simp [residue,scale,mix,etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
    JRed,L0Red,L1Red,f10P,f16P,f17P,f18P,f10Terms,f16Terms,f17Terms,
    f18Terms,value,Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    DonorPolynomial.graphPoly,flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_112 (p : Base K) : residue p 1 1 2=0 := by
  simp [residue,scale,mix,etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
    JRed,L0Red,L1Red,f10P,f16P,f17P,f18P,f10Terms,f16Terms,f17Terms,
    f18Terms,value,Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    DonorPolynomial.graphPoly,flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_113 (p : Base K) : residue p 1 1 3=0 := by
  simp [residue,scale,mix,etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
    JRed,L0Red,L1Red,f10P,f16P,f17P,f18P,f10Terms,f16Terms,f17Terms,
    f18Terms,value,Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    DonorPolynomial.graphPoly,flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_120 (p : Base K) : residue p 1 2 0=0 := by
  simp [residue,scale,mix,etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
    JRed,L0Red,L1Red,f10P,f16P,f17P,f18P,f10Terms,f16Terms,f17Terms,
    f18Terms,value,Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    DonorPolynomial.graphPoly,flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_121 (p : Base K) : residue p 1 2 1=0 := by
  simp [residue,scale,mix,etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
    JRed,L0Red,L1Red,f10P,f16P,f17P,f18P,f10Terms,f16Terms,f17Terms,
    f18Terms,value,Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    DonorPolynomial.graphPoly,flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_122 (p : Base K) : residue p 1 2 2=0 := by
  simp [residue,scale,mix,etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
    JRed,L0Red,L1Red,f10P,f16P,f17P,f18P,f10Terms,f16Terms,f17Terms,
    f18Terms,value,Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    DonorPolynomial.graphPoly,flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_123 (p : Base K) : residue p 1 2 3=0 := by
  simp [residue,scale,mix,etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
    JRed,L0Red,L1Red,f10P,f16P,f17P,f18P,f10Terms,f16Terms,f17Terms,
    f18Terms,value,Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    DonorPolynomial.graphPoly,flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_130 (p : Base K) : residue p 1 3 0=0 := by
  simp [residue,scale,mix,etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
    JRed,L0Red,L1Red,f10P,f16P,f17P,f18P,f10Terms,f16Terms,f17Terms,
    f18Terms,value,Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    DonorPolynomial.graphPoly,flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_131 (p : Base K) : residue p 1 3 1=0 := by
  simp [residue,scale,mix,etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
    JRed,L0Red,L1Red,f10P,f16P,f17P,f18P,f10Terms,f16Terms,f17Terms,
    f18Terms,value,Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    DonorPolynomial.graphPoly,flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_132 (p : Base K) : residue p 1 3 2=0 := by
  simp [residue,scale,mix,etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
    JRed,L0Red,L1Red,f10P,f16P,f17P,f18P,f10Terms,f16Terms,f17Terms,
    f18Terms,value,Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    DonorPolynomial.graphPoly,flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_133 (p : Base K) : residue p 1 3 3=0 := by
  simp [residue,scale,mix,etaNumer,cNumer,oddAN,pN0,pN1,xN,BN,ON,
    JRed,L0Red,L1Red,f10P,f16P,f17P,f18P,f10Terms,f16Terms,f17Terms,
    f18Terms,value,Fin.prod_univ_succ,DonorPolynomial.P,DonorPolynomial.rowWeight,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    DonorPolynomial.graphPoly,flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

theorem residue_entry (p : Base K) (h : Fin 2) (i j : Fin 4) :
    residue p h i j=0 := by
  fin_cases h <;> fin_cases i <;> fin_cases j
  · exact cert_000 p
  · exact cert_001 p
  · exact cert_002 p
  · exact cert_003 p
  · exact cert_010 p
  · exact cert_011 p
  · exact cert_012 p
  · exact cert_013 p
  · exact cert_020 p
  · exact cert_021 p
  · exact cert_022 p
  · exact cert_023 p
  · exact cert_030 p
  · exact cert_031 p
  · exact cert_032 p
  · exact cert_033 p
  · exact cert_100 p
  · exact cert_101 p
  · exact cert_102 p
  · exact cert_103 p
  · exact cert_110 p
  · exact cert_111 p
  · exact cert_112 p
  · exact cert_113 p
  · exact cert_120 p
  · exact cert_121 p
  · exact cert_122 p
  · exact cert_123 p
  · exact cert_130 p
  · exact cert_131 p
  · exact cert_132 p
  · exact cert_133 p

theorem residue_zero (p : Base K) (h : Fin 2) : residue p h=0 := by
  ext i j
  exact residue_entry p h i j

def zUnit (p : Base K) : K :=
  p.A*srUnit p*p.z*(p.z+1)*(p.z+2)*p.w*(p.w+p.z)*G p

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem z_unit_factor (p : Base K) :
    zNumer p 2 3=p.r*zUnit p*etaDen p := by
  simp [zNumer,zUnit,srUnit,etaDen,denomDataP,denomDataTerms,value,
    Fin.prod_univ_succ,p0,p1,gram,rd,cgNum,cgDen,DonorPolynomial.P,
    DonorPolynomial.rowWeight,DonorPolynomial.smallH,DonorPolynomial.smallH0,
    DonorPolynomial.smallH1,DonorPolynomial.graphPoly,SourceEvenDet.recvP,
    SourceEvenDet.recvGraph,SourceEvenDet.recvWeight,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,Matrix.add_apply,
    Matrix.sub_apply,Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

theorem scale_relation (p : Base K) :
    zUnit p*pf (tiny p)=(srUnit p*srUnit p*(p.z+1))*scale p := by
  rw [tiny_pf_factor]
  unfold zUnit scale
  ring

theorem cleared_weighted (p : Base K) (h : Fin 2) :
    (DonorPolynomial.P p 1*tinyAdj p)*
      (((p0 p).transpose*rd p)*mix p (oddAN p) h+
       ((p1 p).transpose*rd p)*mix p (cNumer p) h)=
    -(zUnit p*pf (tiny p)) • mix p (etaNumer p) h := by
  rw [J_binding,L0_binding,L1_binding,scale_relation]
  simp only [Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have he := congrArg (fun M : M4 => (srUnit p*srUnit p*(p.z+1)) • M)
    (residue_zero p h)
  simp only [residue,smul_add,smul_smul,smul_zero] at he
  ext i j
  have hh := congrArg (fun M : M4 => M i j) he
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] at hh ⊢
  linear_combination hh

end Brent.Paper2.Nonlinear.Receiving.DonorDivisionPolynomial
