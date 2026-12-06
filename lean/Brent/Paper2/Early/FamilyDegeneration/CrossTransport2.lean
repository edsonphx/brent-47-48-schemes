import Brent.Paper2.Early.FamilyDegeneration.CrossTransport
import Brent.Paper2.Early.FamilyDegeneration.PrimitiveChart2
import Brent.Paper2.Early.RationalFamilies.Surface2Data

namespace Brent.Paper2.Early.FamilyDegeneration.CrossTransport.Chart2
open Brent.Paper2.Early.RationalFamilies
open Brent.Paper2.Early.FamilyDegeneration.PrimitiveChart (core)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
private def inv0_0 : Fin 16 → Coeffs := ![[1],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
private def inv0_1 : Fin 16 → Coeffs := ![[],[1],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
private def inv0_2 : Fin 16 → Coeffs := ![[],[],[1],[],[],[],[],[],[],[],[],[],[],[],[],[]]
private def inv0_3 : Fin 16 → Coeffs := ![[],[],[],[1],[],[],[],[],[],[],[],[],[],[],[],[]]
private def inv0_4 : Fin 16 → Coeffs := ![[],[],[],[],[1],[],[],[],[],[],[],[],[],[],[],[]]
private def inv0_5 : Fin 16 → Coeffs := ![[],[],[],[],[],[1],[],[],[],[],[],[],[],[],[],[]]
private def inv0_6 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[1],[],[],[],[],[],[],[],[],[]]
private def inv0_7 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[1],[],[],[],[],[],[],[],[]]
private def inv0_8 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[],[1],[],[],[],[],[],[],[]]
private def inv0_9 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[],[],[1],[],[],[],[],[],[]]
private def inv0_10 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[],[],[],[1],[],[],[],[],[]]
private def inv0_11 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[],[],[],[],[1],[],[],[],[]]
private def inv0_12 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[],[],[],[],[],[1],[],[],[]]
private def inv0_13 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[],[],[],[],[],[],[1],[],[]]
private def inv0_14 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[],[],[],[],[],[],[],[1],[]]
private def inv0_15 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[1]]
private def inverseData0 : InverseData := ⟨Brent.Paper2.Early.RationalFamilies.Surface2.uMap, ![inv0_0,inv0_1,inv0_2,inv0_3,inv0_4,inv0_5,inv0_6,inv0_7,inv0_8,inv0_9,inv0_10,inv0_11,inv0_12,inv0_13,inv0_14,inv0_15],0,0,0,0⟩
private def cov0_0 : Fin 16 → ℤ := ![(-1),1,1,(-1),0,0,0,0,0,0,0,0,0,0,0,0]
private def cov0_1 : Fin 16 → ℤ := ![(-1),1,0,0,1,(-1),0,0,0,0,0,0,0,0,0,0]
private def cov0_2 : Fin 16 → ℤ := ![1,(-1),0,0,0,0,1,(-1),0,0,0,0,0,0,0,0]
private def cov0_3 : Fin 16 → ℤ := ![1,0,(-1),0,0,0,0,0,1,0,(-1),0,0,0,0,0]
private def cov0_4 : Fin 16 → ℤ := ![(-1),0,1,0,0,0,0,0,0,1,0,(-1),0,0,0,0]
private def cov0_5 : Fin 16 → ℤ := ![0,0,0,0,0,0,0,0,(-1),(-1),0,0,(-1),(-1),0,0]
private def cov0_6 : Fin 16 → ℤ := ![0,0,0,0,(-1),0,(-1),0,0,0,0,0,(-1),0,(-1),0]
private def cov0_7 : Fin 16 → ℤ := ![0,0,0,0,1,0,1,0,1,1,0,0,1,0,0,(-1)]
private def cov0 : Fin 8 → Fin 16 → ℤ := ![cov0_0,cov0_1,cov0_2,cov0_3,cov0_4,cov0_5,cov0_6,cov0_7]
private def inv1_0 : Fin 16 → Coeffs := ![[0,0,128,64],[],[0,0,0,-512,256],[],[0,0,-128,64],[],[],[0,0,0,-512,256],[],[],[],[],[],[],[],[]]
private def inv1_1 : Fin 16 → Coeffs := ![[0,0,16,-8],[0,0,0,128],[0,0,0,64,-32],[],[0,0,16,-8],[],[],[0,0,0,64,-32],[],[],[],[],[],[],[],[]]
private def inv1_2 : Fin 16 → Coeffs := ![[0,0,-16,8],[],[0,0,0,64,32],[],[0,0,16,-8],[],[],[0,0,0,64,-32],[],[],[],[],[],[],[],[]]
private def inv1_3 : Fin 16 → Coeffs := ![[0,0,16,-8],[],[0,0,0,64,-32],[0,0,0,128],[0,0,16,-8],[],[],[0,0,0,64,-32],[],[],[],[],[],[],[],[]]
private def inv1_4 : Fin 16 → Coeffs := ![[0,0,128,-64],[],[0,0,0,512,-256],[],[0,0,128,64],[],[],[0,0,0,-512,256],[],[],[],[],[],[],[],[]]
private def inv1_5 : Fin 16 → Coeffs := ![[0,0,-16,8],[],[0,0,0,-64,32],[],[0,0,-16,8],[0,0,0,128],[],[0,0,0,-64,32],[],[],[],[],[],[],[],[]]
private def inv1_6 : Fin 16 → Coeffs := ![[0,0,-16,8],[],[0,0,0,-64,32],[],[0,0,16,-8],[],[0,0,0,128],[0,0,0,64,-32],[],[],[],[],[],[],[],[]]
private def inv1_7 : Fin 16 → Coeffs := ![[0,0,-16,8],[],[0,0,0,-64,32],[],[0,0,-16,8],[],[],[0,0,0,64,32],[],[],[],[],[],[],[],[]]
private def inv1_8 : Fin 16 → Coeffs := ![[0,0,-128,64],[],[0,0,0,512,-256],[],[0,0,128,-64],[],[],[0,0,0,512,-256],[0,0,0,128],[],[],[],[],[],[],[]]
private def inv1_9 : Fin 16 → Coeffs := ![[0,0,-16,8],[0,0,32,-16],[0,0,32,-208,96],[],[0,8,-20,8],[],[],[0,0,32,-80,32],[0,0,32,-16],[0,0,0,128],[],[],[],[],[],[]]
private def inv1_10 : Fin 16 → Coeffs := ![[0,8,-20,8],[0,-8,36,-16],[0,-8,68,-224,96],[],[-2,9,-20,8],[],[],[0,-8,36,-80,32],[0,-8,36,-16],[0,0,-32,16],[0,0,0,128],[],[],[],[],[]]
private def inv1_11 : Fin 16 → Coeffs := ![[0,0,-16,8],[0,0,32,-16],[0,0,32,-208,96],[],[0,8,-20,8],[],[],[0,0,32,-80,32],[0,0,32,-16],[],[],[0,0,0,128],[],[],[],[]]
private def inv1_12 : Fin 16 → Coeffs := ![[0,0,128,-64],[],[0,0,0,512,-256],[],[0,0,128,-64],[],[],[0,0,0,-512,256],[],[],[],[],[0,0,0,128],[],[],[]]
private def inv1_13 : Fin 16 → Coeffs := ![[0,0,-16,8],[0,0,32,-16],[0,0,32,-208,96],[],[0,8,-20,8],[],[],[0,0,32,-80,32],[0,0,32,-16],[],[],[],[],[0,0,0,128],[],[]]
private def inv1_14 : Fin 16 → Coeffs := ![[0,-8,20,-8],[0,8,-36,16],[0,8,-68,224,-96],[],[2,-9,20,-8],[],[],[0,8,-36,80,-32],[0,8,-36,16],[0,0,32,-16],[],[],[],[],[0,0,0,128],[]]
private def inv1_15 : Fin 16 → Coeffs := ![[0,0,-16,8],[0,0,32,-16],[0,0,32,-208,96],[],[0,8,-20,8],[],[],[0,0,32,-80,32],[0,0,32,-16],[],[],[],[],[],[],[0,0,0,128]]
private def inverseData1 : InverseData := ⟨Brent.Paper2.Early.RationalFamilies.Surface2.vMap, ![inv1_0,inv1_1,inv1_2,inv1_3,inv1_4,inv1_5,inv1_6,inv1_7,inv1_8,inv1_9,inv1_10,inv1_11,inv1_12,inv1_13,inv1_14,inv1_15],9,1,16,4⟩
private def cov1_0 : Fin 16 → ℤ := ![1,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0]
private def cov1_1 : Fin 16 → ℤ := ![0,0,0,0,1,0,8,0,0,0,0,0,0,0,0,0]
private def cov1_2 : Fin 16 → ℤ := ![(-56),56,(-392),0,7,0,0,56,56,(-64),512,0,0,0,0,0]
private def cov1_3 : Fin 16 → ℤ := ![(-8),8,(-56),0,1,0,0,8,8,0,0,64,0,0,0,0]
private def cov1_4 : Fin 16 → ℤ := ![(-48),56,(-840),0,(-49),(-64),0,56,56,(-64),0,0,64,0,0,0]
private def cov1_5 : Fin 16 → ℤ := ![0,8,(-56),0,1,0,0,(-56),8,0,0,0,0,64,0,0]
private def cov1_6 : Fin 16 → ℤ := ![56,(-56),904,0,57,0,0,(-56),(-56),64,0,0,0,0,512,0]
private def cov1_7 : Fin 16 → ℤ := ![0,8,(-56),0,1,0,0,(-56),8,0,0,0,0,0,0,64]
private def cov1 : Fin 8 → Fin 16 → ℤ := ![cov1_0,cov1_1,cov1_2,cov1_3,cov1_4,cov1_5,cov1_6,cov1_7]
private def inv2_0 : Fin 16 → Coeffs := ![[1],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
private def inv2_1 : Fin 16 → Coeffs := ![[],[1],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
private def inv2_2 : Fin 16 → Coeffs := ![[4,-2],[-4,2],[1],[],[],[],[],[],[-4,2],[-4,2],[],[],[],[],[],[]]
private def inv2_3 : Fin 16 → Coeffs := ![[4,-2],[4,-2],[],[1],[],[],[],[],[4,-2],[4,-2],[],[],[],[],[],[]]
private def inv2_4 : Fin 16 → Coeffs := ![[],[],[],[],[1],[],[],[],[],[],[],[],[],[],[],[]]
private def inv2_5 : Fin 16 → Coeffs := ![[],[],[],[],[],[1],[],[],[],[],[],[],[],[],[],[]]
private def inv2_6 : Fin 16 → Coeffs := ![[4,-2],[-4,2],[],[],[8,-4],[],[1],[],[-4,2],[4,-2],[],[],[],[],[],[]]
private def inv2_7 : Fin 16 → Coeffs := ![[-4,2],[4,-2],[],[],[],[],[],[1],[4,-2],[-4,2],[],[],[],[],[],[]]
private def inv2_8 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[],[1],[],[],[],[],[],[],[]]
private def inv2_9 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[],[],[1],[],[],[],[],[],[]]
private def inv2_10 : Fin 16 → Coeffs := ![[-4,2],[-4,2],[],[],[],[],[],[],[4,-2],[-4,2],[1],[],[],[],[],[]]
private def inv2_11 : Fin 16 → Coeffs := ![[4,-2],[4,-2],[],[],[],[],[],[],[4,-2],[4,-2],[],[1],[],[],[],[]]
private def inv2_12 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[],[],[],[],[],[1],[],[],[]]
private def inv2_13 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[],[],[],[],[],[],[1],[],[]]
private def inv2_14 : Fin 16 → Coeffs := ![[-4,2],[-4,2],[],[],[-8,4],[],[],[],[4,-2],[4,-2],[],[],[],[],[1],[]]
private def inv2_15 : Fin 16 → Coeffs := ![[-4,2],[4,-2],[],[],[],[],[],[],[4,-2],[-4,2],[],[],[],[],[],[1]]
private def inverseData2 : InverseData := ⟨Brent.Paper2.Early.RationalFamilies.Surface2.wMap, ![inv2_0,inv2_1,inv2_2,inv2_3,inv2_4,inv2_5,inv2_6,inv2_7,inv2_8,inv2_9,inv2_10,inv2_11,inv2_12,inv2_13,inv2_14,inv2_15],0,0,0,0⟩
private def cov2_0 : Fin 16 → ℤ := ![8,(-8),(-1),0,8,0,(-1),0,(-8),0,0,0,0,0,0,0]
private def cov2_1 : Fin 16 → ℤ := ![(-8),1,0,1,0,(-1),0,(-1),0,(-8),0,0,0,0,0,0]
private def cov2_2 : Fin 16 → ℤ := ![7,(-9),(-1),(-1),7,0,(-1),0,0,0,(-1),0,0,0,0,0]
private def cov2_3 : Fin 16 → ℤ := ![72,7,(-8),(-1),0,(-7),0,1,0,0,0,(-8),0,0,0,0]
private def cov2_4 : Fin 16 → ℤ := ![0,(-8),(-1),0,0,0,(-1),0,0,0,0,0,(-8),0,0,0]
private def cov2_5 : Fin 16 → ℤ := ![8,7,0,(-1),0,(-7),0,1,0,0,0,0,0,(-8),0,0]
private def cov2_6 : Fin 16 → ℤ := ![(-7),(-7),0,1,(-7),0,0,0,0,0,0,0,0,0,(-1),0]
private def cov2_7 : Fin 16 → ℤ := ![56,(-7),(-8),(-7),0,7,0,7,0,0,0,0,0,0,0,(-8)]
private def cov2 : Fin 8 → Fin 16 → ℤ := ![cov2_0,cov2_1,cov2_2,cov2_3,cov2_4,cov2_5,cov2_6,cov2_7]
private def outside0 : Fin 2 → OutsideChoice := ![⟨0,0,16,1⟩,⟨1,3,16384,3⟩]
private def outside1 : Fin 2 → OutsideChoice := ![⟨0,0,8,1⟩,⟨1,0,8192,4⟩]
private def outside2 : Fin 2 → OutsideChoice := ![⟨0,0,(-8),1⟩,⟨1,2,(-32768),2⟩]
private def outside3 : Fin 2 → OutsideChoice := ![⟨0,0,0,0⟩,⟨0,0,0,0⟩]
private def outside4 : Fin 2 → OutsideChoice := ![⟨0,0,16,1⟩,⟨1,3,16384,3⟩]
private def outside5 : Fin 2 → OutsideChoice := ![⟨0,0,(-16),1⟩,⟨1,3,16384,3⟩]
private def outside6 : Fin 2 → OutsideChoice := ![⟨0,0,8,1⟩,⟨1,4,(-65536),4⟩]
private def outside7 : Fin 2 → OutsideChoice := ![⟨0,0,16,1⟩,⟨1,3,(-16384),3⟩]
private def outside8 : Fin 2 → OutsideChoice := ![⟨0,0,0,0⟩,⟨0,0,0,0⟩]
private def outside9 : Fin 2 → OutsideChoice := ![⟨0,0,(-8),1⟩,⟨1,0,2048,3⟩]
private def outside10 : Fin 2 → OutsideChoice := ![⟨0,0,(-16),1⟩,⟨1,3,16384,3⟩]
private def outside11 : Fin 2 → OutsideChoice := ![⟨0,0,0,0⟩,⟨0,0,0,0⟩]
private def outside12 : Fin 2 → OutsideChoice := ![⟨0,0,8,1⟩,⟨1,2,32768,2⟩]
private def outside13 : Fin 2 → OutsideChoice := ![⟨0,0,8,1⟩,⟨1,2,(-131072),3⟩]
private def outside14 : Fin 2 → OutsideChoice := ![⟨0,0,0,0⟩,⟨0,0,0,0⟩]
private def outside15 : Fin 2 → OutsideChoice := ![⟨0,0,(-16),1⟩,⟨1,3,(-16384),3⟩]
private def outside16 : Fin 2 → OutsideChoice := ![⟨0,0,0,0⟩,⟨0,0,0,0⟩]
private def outside17 : Fin 2 → OutsideChoice := ![⟨0,0,16,1⟩,⟨1,3,16384,3⟩]
private def outside18 : Fin 2 → OutsideChoice := ![⟨0,0,0,0⟩,⟨0,0,0,0⟩]
private def outside19 : Fin 2 → OutsideChoice := ![⟨0,0,16,1⟩,⟨1,3,(-16384),3⟩]
private def outside20 : Fin 2 → OutsideChoice := ![⟨0,0,8,1⟩,⟨1,2,(-131072),3⟩]
private def outside21 : Fin 2 → OutsideChoice := ![⟨0,0,0,0⟩,⟨0,0,0,0⟩]
private def outside22 : Fin 2 → OutsideChoice := ![⟨0,0,(-8),1⟩,⟨1,4,(-65536),4⟩]
private def outside23 : Fin 2 → OutsideChoice := ![⟨0,0,(-16),1⟩,⟨1,3,(-16384),3⟩]
private def outside24 : Fin 2 → OutsideChoice := ![⟨0,0,0,0⟩,⟨0,0,0,0⟩]
private def outside25 : Fin 2 → OutsideChoice := ![⟨0,0,(-16),1⟩,⟨1,3,16384,3⟩]
private def outside26 : Fin 2 → OutsideChoice := ![⟨0,0,8,1⟩,⟨1,1,2048,3⟩]
private def outside27 : Fin 2 → OutsideChoice := ![⟨0,0,0,0⟩,⟨0,0,0,0⟩]
private def outside28 : Fin 2 → OutsideChoice := ![⟨0,0,(-16),1⟩,⟨1,3,(-16384),3⟩]
private def outside29 : Fin 2 → OutsideChoice := ![⟨0,0,(-8),1⟩,⟨1,4,65536,4⟩]
private def outside30 : Fin 2 → OutsideChoice := ![⟨0,0,8,1⟩,⟨1,1,(-2048),3⟩]
private def outside31 : Fin 2 → OutsideChoice := ![⟨0,0,0,0⟩,⟨0,0,0,0⟩]
private def outside32 : Fin 2 → OutsideChoice := ![⟨0,0,16,1⟩,⟨1,3,(-16384),3⟩]
private def outside33 : Fin 2 → OutsideChoice := ![⟨0,0,0,0⟩,⟨0,0,0,0⟩]
private def outside34 : Fin 2 → OutsideChoice := ![⟨0,0,0,0⟩,⟨0,0,0,0⟩]
private def outside35 : Fin 2 → OutsideChoice := ![⟨0,0,(-16),1⟩,⟨1,3,16384,3⟩]
private def outside36 : Fin 2 → OutsideChoice := ![⟨0,0,8,1⟩,⟨1,1,2048,3⟩]
private def outside37 : Fin 2 → OutsideChoice := ![⟨0,0,0,0⟩,⟨0,0,0,0⟩]
private def outside38 : Fin 2 → OutsideChoice := ![⟨0,0,8,1⟩,⟨1,1,(-2048),3⟩]
private def outside39 : Fin 2 → OutsideChoice := ![⟨0,0,0,0⟩,⟨0,0,0,0⟩]
private def outside40 : Fin 2 → OutsideChoice := ![⟨0,0,16,1⟩,⟨1,3,16384,3⟩]
private def outside41 : Fin 2 → OutsideChoice := ![⟨0,0,(-8),1⟩,⟨1,4,65536,4⟩]
private def outside42 : Fin 2 → OutsideChoice := ![⟨0,0,(-8),1⟩,⟨1,0,2048,3⟩]
private def outside43 : Fin 2 → OutsideChoice := ![⟨0,0,0,0⟩,⟨0,0,0,0⟩]
private def outside44 : Fin 2 → OutsideChoice := ![⟨0,0,(-16),1⟩,⟨1,3,(-16384),3⟩]
private def outside45 : Fin 2 → OutsideChoice := ![⟨0,0,16,1⟩,⟨1,3,16384,3⟩]
private def outside46 : Fin 2 → OutsideChoice := ![⟨0,0,8,1⟩,⟨1,0,2048,3⟩]
private def outside47 : Fin 2 → OutsideChoice := ![⟨0,0,0,0⟩,⟨0,0,0,0⟩]
private def omitted0 : Fin 3 → OmittedChoice := ![⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
private def omitted1 : Fin 3 → OmittedChoice := ![⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
private def omitted2 : Fin 3 → OmittedChoice := ![⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
private def omitted3 : Fin 3 → OmittedChoice := ![⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
private def omitted4 : Fin 3 → OmittedChoice := ![⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
private def omitted5 : Fin 3 → OmittedChoice := ![⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
private def omitted6 : Fin 3 → OmittedChoice := ![⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
private def omitted7 : Fin 3 → OmittedChoice := ![⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
private def omitted8 : Fin 3 → OmittedChoice := ![⟨32,8,1⟩,⟨(-256),(-4096),5⟩,⟨8,2,1⟩]
private def omitted9 : Fin 3 → OmittedChoice := ![⟨32,8,1⟩,⟨256,4096,5⟩,⟨(-4),(-1),1⟩]
private def omitted10 : Fin 3 → OmittedChoice := ![⟨32,8,1⟩,⟨256,4096,5⟩,⟨4,1,1⟩]
private def omitted11 : Fin 3 → OmittedChoice := ![⟨32,8,1⟩,⟨256,4096,5⟩,⟨(-4),(-1),1⟩]
private def omitted12 : Fin 3 → OmittedChoice := ![⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
private def omitted13 : Fin 3 → OmittedChoice := ![⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
private def omitted14 : Fin 3 → OmittedChoice := ![⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
private def omitted15 : Fin 3 → OmittedChoice := ![⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]

def data : CrossData where
  chart := PrimitiveChart.Chart2.data
  support := Brent.Paper2.Early.RationalFamilies.Surface2.support
  maps := ![inverseData0,inverseData1,inverseData2]
  covector := ![cov0,cov1,cov2]
  outside := ![outside0,outside1,outside2,outside3,outside4,outside5,outside6,outside7,outside8,outside9,outside10,outside11,outside12,outside13,outside14,outside15,outside16,outside17,outside18,outside19,outside20,outside21,outside22,outside23,outside24,outside25,outside26,outside27,outside28,outside29,outside30,outside31,outside32,outside33,outside34,outside35,outside36,outside37,outside38,outside39,outside40,outside41,outside42,outside43,outside44,outside45,outside46,outside47]
  omitted := ![omitted0,omitted1,omitted2,omitted3,omitted4,omitted5,omitted6,omitted7,omitted8,omitted9,omitted10,omitted11,omitted12,omitted13,omitted14,omitted15]
private theorem inverse0_0 (left : Bool) (j : Fin 16) : invCheck (data.maps 0) left 0 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse0_1 (left : Bool) (j : Fin 16) : invCheck (data.maps 0) left 1 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse0_2 (left : Bool) (j : Fin 16) : invCheck (data.maps 0) left 2 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse0_3 (left : Bool) (j : Fin 16) : invCheck (data.maps 0) left 3 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse0_4 (left : Bool) (j : Fin 16) : invCheck (data.maps 0) left 4 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse0_5 (left : Bool) (j : Fin 16) : invCheck (data.maps 0) left 5 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse0_6 (left : Bool) (j : Fin 16) : invCheck (data.maps 0) left 6 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse0_7 (left : Bool) (j : Fin 16) : invCheck (data.maps 0) left 7 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse0_8 (left : Bool) (j : Fin 16) : invCheck (data.maps 0) left 8 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse0_9 (left : Bool) (j : Fin 16) : invCheck (data.maps 0) left 9 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse0_10 (left : Bool) (j : Fin 16) : invCheck (data.maps 0) left 10 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse0_11 (left : Bool) (j : Fin 16) : invCheck (data.maps 0) left 11 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse0_12 (left : Bool) (j : Fin 16) : invCheck (data.maps 0) left 12 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse0_13 (left : Bool) (j : Fin 16) : invCheck (data.maps 0) left 13 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse0_14 (left : Bool) (j : Fin 16) : invCheck (data.maps 0) left 14 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse0_15 (left : Bool) (j : Fin 16) : invCheck (data.maps 0) left 15 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem mapCert0 : InverseCertified (data.maps 0) where
  inverseChecks left i j := by
    revert left j
    fin_cases i
    · exact inverse0_0
    · exact inverse0_1
    · exact inverse0_2
    · exact inverse0_3
    · exact inverse0_4
    · exact inverse0_5
    · exact inverse0_6
    · exact inverse0_7
    · exact inverse0_8
    · exact inverse0_9
    · exact inverse0_10
    · exact inverse0_11
    · exact inverse0_12
    · exact inverse0_13
    · exact inverse0_14
    · exact inverse0_15
  denominator := by decide +kernel
private theorem inverse1_0 (left : Bool) (j : Fin 16) : invCheck (data.maps 1) left 0 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse1_1 (left : Bool) (j : Fin 16) : invCheck (data.maps 1) left 1 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse1_2 (left : Bool) (j : Fin 16) : invCheck (data.maps 1) left 2 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse1_3 (left : Bool) (j : Fin 16) : invCheck (data.maps 1) left 3 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse1_4 (left : Bool) (j : Fin 16) : invCheck (data.maps 1) left 4 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse1_5 (left : Bool) (j : Fin 16) : invCheck (data.maps 1) left 5 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse1_6 (left : Bool) (j : Fin 16) : invCheck (data.maps 1) left 6 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse1_7 (left : Bool) (j : Fin 16) : invCheck (data.maps 1) left 7 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse1_8 (left : Bool) (j : Fin 16) : invCheck (data.maps 1) left 8 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse1_9 (left : Bool) (j : Fin 16) : invCheck (data.maps 1) left 9 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse1_10 (left : Bool) (j : Fin 16) : invCheck (data.maps 1) left 10 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse1_11 (left : Bool) (j : Fin 16) : invCheck (data.maps 1) left 11 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse1_12 (left : Bool) (j : Fin 16) : invCheck (data.maps 1) left 12 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse1_13 (left : Bool) (j : Fin 16) : invCheck (data.maps 1) left 13 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse1_14 (left : Bool) (j : Fin 16) : invCheck (data.maps 1) left 14 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse1_15 (left : Bool) (j : Fin 16) : invCheck (data.maps 1) left 15 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem mapCert1 : InverseCertified (data.maps 1) where
  inverseChecks left i j := by
    revert left j
    fin_cases i
    · exact inverse1_0
    · exact inverse1_1
    · exact inverse1_2
    · exact inverse1_3
    · exact inverse1_4
    · exact inverse1_5
    · exact inverse1_6
    · exact inverse1_7
    · exact inverse1_8
    · exact inverse1_9
    · exact inverse1_10
    · exact inverse1_11
    · exact inverse1_12
    · exact inverse1_13
    · exact inverse1_14
    · exact inverse1_15
  denominator := by decide +kernel
private theorem inverse2_0 (left : Bool) (j : Fin 16) : invCheck (data.maps 2) left 0 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse2_1 (left : Bool) (j : Fin 16) : invCheck (data.maps 2) left 1 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse2_2 (left : Bool) (j : Fin 16) : invCheck (data.maps 2) left 2 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse2_3 (left : Bool) (j : Fin 16) : invCheck (data.maps 2) left 3 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse2_4 (left : Bool) (j : Fin 16) : invCheck (data.maps 2) left 4 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse2_5 (left : Bool) (j : Fin 16) : invCheck (data.maps 2) left 5 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse2_6 (left : Bool) (j : Fin 16) : invCheck (data.maps 2) left 6 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse2_7 (left : Bool) (j : Fin 16) : invCheck (data.maps 2) left 7 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse2_8 (left : Bool) (j : Fin 16) : invCheck (data.maps 2) left 8 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse2_9 (left : Bool) (j : Fin 16) : invCheck (data.maps 2) left 9 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse2_10 (left : Bool) (j : Fin 16) : invCheck (data.maps 2) left 10 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse2_11 (left : Bool) (j : Fin 16) : invCheck (data.maps 2) left 11 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse2_12 (left : Bool) (j : Fin 16) : invCheck (data.maps 2) left 12 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse2_13 (left : Bool) (j : Fin 16) : invCheck (data.maps 2) left 13 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse2_14 (left : Bool) (j : Fin 16) : invCheck (data.maps 2) left 14 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem inverse2_15 (left : Bool) (j : Fin 16) : invCheck (data.maps 2) left 15 j := by
  cases left <;> fin_cases j <;> decide +kernel
private theorem mapCert2 : InverseCertified (data.maps 2) where
  inverseChecks left i j := by
    revert left j
    fin_cases i
    · exact inverse2_0
    · exact inverse2_1
    · exact inverse2_2
    · exact inverse2_3
    · exact inverse2_4
    · exact inverse2_5
    · exact inverse2_6
    · exact inverse2_7
    · exact inverse2_8
    · exact inverse2_9
    · exact inverse2_10
    · exact inverse2_11
    · exact inverse2_12
    · exact inverse2_13
    · exact inverse2_14
    · exact inverse2_15
  denominator := by decide +kernel
private theorem ann0 : core 0 ∈ data.support → ∀ (m : Fin 3) (k : Fin 8), annCheck data 0 m k := by
  decide +kernel
private theorem omittedCheck0 (m : Fin 3) (a : Fin 16) : core 0 ∉ data.support → omittedCheck data 0 m a := by
  fin_cases m <;> fin_cases a <;> decide +kernel
private theorem ann1 : core 1 ∈ data.support → ∀ (m : Fin 3) (k : Fin 8), annCheck data 1 m k := by
  decide +kernel
private theorem omittedCheck1 (m : Fin 3) (a : Fin 16) : core 1 ∉ data.support → omittedCheck data 1 m a := by
  fin_cases m <;> fin_cases a <;> decide +kernel
private theorem ann2 : core 2 ∈ data.support → ∀ (m : Fin 3) (k : Fin 8), annCheck data 2 m k := by
  decide +kernel
private theorem omittedCheck2 (m : Fin 3) (a : Fin 16) : core 2 ∉ data.support → omittedCheck data 2 m a := by
  fin_cases m <;> fin_cases a <;> decide +kernel
private theorem ann3 : core 3 ∈ data.support → ∀ (m : Fin 3) (k : Fin 8), annCheck data 3 m k := by
  decide +kernel
private theorem omittedCheck3 (m : Fin 3) (a : Fin 16) : core 3 ∉ data.support → omittedCheck data 3 m a := by
  fin_cases m <;> fin_cases a <;> decide +kernel
private theorem ann4 : core 4 ∈ data.support → ∀ (m : Fin 3) (k : Fin 8), annCheck data 4 m k := by
  decide +kernel
private theorem omittedCheck4 (m : Fin 3) (a : Fin 16) : core 4 ∉ data.support → omittedCheck data 4 m a := by
  fin_cases m <;> fin_cases a <;> decide +kernel
private theorem ann5 : core 5 ∈ data.support → ∀ (m : Fin 3) (k : Fin 8), annCheck data 5 m k := by
  decide +kernel
private theorem omittedCheck5 (m : Fin 3) (a : Fin 16) : core 5 ∉ data.support → omittedCheck data 5 m a := by
  fin_cases m <;> fin_cases a <;> decide +kernel
private theorem ann6 : core 6 ∈ data.support → ∀ (m : Fin 3) (k : Fin 8), annCheck data 6 m k := by
  decide +kernel
private theorem omittedCheck6 (m : Fin 3) (a : Fin 16) : core 6 ∉ data.support → omittedCheck data 6 m a := by
  fin_cases m <;> fin_cases a <;> decide +kernel
private theorem ann7 : core 7 ∈ data.support → ∀ (m : Fin 3) (k : Fin 8), annCheck data 7 m k := by
  decide +kernel
private theorem omittedCheck7 (m : Fin 3) (a : Fin 16) : core 7 ∉ data.support → omittedCheck data 7 m a := by
  fin_cases m <;> fin_cases a <;> decide +kernel
private theorem ann8 : core 8 ∈ data.support → ∀ (m : Fin 3) (k : Fin 8), annCheck data 8 m k := by
  decide +kernel
private theorem omittedCheck8 (m : Fin 3) (a : Fin 16) : core 8 ∉ data.support → omittedCheck data 8 m a := by
  fin_cases m <;> fin_cases a <;> decide +kernel
private theorem ann9 : core 9 ∈ data.support → ∀ (m : Fin 3) (k : Fin 8), annCheck data 9 m k := by
  decide +kernel
private theorem omittedCheck9 (m : Fin 3) (a : Fin 16) : core 9 ∉ data.support → omittedCheck data 9 m a := by
  fin_cases m <;> fin_cases a <;> decide +kernel
private theorem ann10 : core 10 ∈ data.support → ∀ (m : Fin 3) (k : Fin 8), annCheck data 10 m k := by
  decide +kernel
private theorem omittedCheck10 (m : Fin 3) (a : Fin 16) : core 10 ∉ data.support → omittedCheck data 10 m a := by
  fin_cases m <;> fin_cases a <;> decide +kernel
private theorem ann11 : core 11 ∈ data.support → ∀ (m : Fin 3) (k : Fin 8), annCheck data 11 m k := by
  decide +kernel
private theorem omittedCheck11 (m : Fin 3) (a : Fin 16) : core 11 ∉ data.support → omittedCheck data 11 m a := by
  fin_cases m <;> fin_cases a <;> decide +kernel
private theorem ann12 : core 12 ∈ data.support → ∀ (m : Fin 3) (k : Fin 8), annCheck data 12 m k := by
  decide +kernel
private theorem omittedCheck12 (m : Fin 3) (a : Fin 16) : core 12 ∉ data.support → omittedCheck data 12 m a := by
  fin_cases m <;> fin_cases a <;> decide +kernel
private theorem ann13 : core 13 ∈ data.support → ∀ (m : Fin 3) (k : Fin 8), annCheck data 13 m k := by
  decide +kernel
private theorem omittedCheck13 (m : Fin 3) (a : Fin 16) : core 13 ∉ data.support → omittedCheck data 13 m a := by
  fin_cases m <;> fin_cases a <;> decide +kernel
private theorem ann14 : core 14 ∈ data.support → ∀ (m : Fin 3) (k : Fin 8), annCheck data 14 m k := by
  decide +kernel
private theorem omittedCheck14 (m : Fin 3) (a : Fin 16) : core 14 ∉ data.support → omittedCheck data 14 m a := by
  fin_cases m <;> fin_cases a <;> decide +kernel
private theorem ann15 : core 15 ∈ data.support → ∀ (m : Fin 3) (k : Fin 8), annCheck data 15 m k := by
  decide +kernel
private theorem omittedCheck15 (m : Fin 3) (a : Fin 16) : core 15 ∉ data.support → omittedCheck data 15 m a := by
  fin_cases m <;> fin_cases a <;> decide +kernel

theorem certified : CrossCertified data where
  chart := PrimitiveChart.Chart2.certified
  maps m := by
    fin_cases m
    · exact mapCert0
    · exact mapCert1
    · exact mapCert2
  annihilates s hs m i := by
    revert hs m i
    fin_cases s
    · exact ann0
    · exact ann1
    · exact ann2
    · exact ann3
    · exact ann4
    · exact ann5
    · exact ann6
    · exact ann7
    · exact ann8
    · exact ann9
    · exact ann10
    · exact ann11
    · exact ann12
    · exact ann13
    · exact ann14
    · exact ann15
  outside s hs j := by
    revert hs
    fin_cases s <;> fin_cases j <;> decide +kernel
  outsideModes s hs := by
    revert hs
    fin_cases s <;> decide +kernel
  omitted s hs m a := by
    revert m a hs
    fin_cases s
    · exact omittedCheck0
    · exact omittedCheck1
    · exact omittedCheck2
    · exact omittedCheck3
    · exact omittedCheck4
    · exact omittedCheck5
    · exact omittedCheck6
    · exact omittedCheck7
    · exact omittedCheck8
    · exact omittedCheck9
    · exact omittedCheck10
    · exact omittedCheck11
    · exact omittedCheck12
    · exact omittedCheck13
    · exact omittedCheck14
    · exact omittedCheck15

end Brent.Paper2.Early.FamilyDegeneration.CrossTransport.Chart2
