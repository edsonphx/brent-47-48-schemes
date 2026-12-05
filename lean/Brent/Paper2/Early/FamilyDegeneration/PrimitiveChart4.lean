import Brent.Paper2.Early.FamilyDegeneration.PrimitiveChart
import Brent.Paper2.Early.RationalFamilies.Chart4Data

namespace Brent.Paper2.Early.FamilyDegeneration.PrimitiveChart.Chart4
open Brent.Paper2.Early.RationalFamilies
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

private def divisor0 : Fin 3 → Coeffs := ![[65536,0,-512,0,1],[65536,0,-512,0,1],[65536,0,-512,0,1]]
private def primitive0_0 : Fin 16 → Coeffs := ![[],[],[-16],[-16],[],[],[-16],[-16],[],[],[16],[-16],[],[],[16],[-16]]
private def primitive0_1 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[],[],[32],[4],[],[32],[],[-4],[]]
private def primitive0_2 : Fin 16 → Coeffs := ![[],[-4],[16],[-12],[],[-4],[16],[-12],[],[],[16],[-16],[],[],[16],[-16]]
private def primitive0 : Fin 3 → Fin 16 → Coeffs := ![primitive0_0,primitive0_1,primitive0_2]
private def primWitness0 : Fin 3 → PrimitiveWitness := ![⟨2,0,[1],[],(-16)⟩,⟨9,0,[1],[],32⟩,⟨1,0,[1],[],(-4)⟩]
private def pairRow0 : List PairWitness := [⟨⟨false,0,2⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,1,9⟩,⟨false,0,0⟩,[1],[],4096,0⟩,⟨⟨false,2,6⟩,⟨false,0,0⟩,[1],[],(-512),0⟩,⟨⟨false,2,6⟩,⟨false,0,0⟩,[1],[],(-512),0⟩,⟨⟨false,8,9⟩,⟨false,0,0⟩,[1],[],4096,0⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,9⟩,⟨false,0,0⟩,[1],[],(-4096),0⟩,⟨⟨false,2,6⟩,⟨false,0,0⟩,[1],[],8192,0⟩,⟨⟨false,2,6⟩,⟨false,0,0⟩,[1],[],8192,0⟩,⟨⟨false,0,9⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-4096),1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],256,1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],256,1⟩,⟨⟨false,0,9⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-4096),1⟩,⟨⟨false,2,8⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-256),1⟩,⟨⟨false,2,8⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-256),1⟩,⟨⟨false,0,9⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-4096),1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],256,1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],256,1⟩,⟨⟨false,0,9⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],4096,1⟩,⟨⟨false,1,2⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,1,2⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,9⟩,⟨false,0,0⟩,[256,32,1],[],4096,1⟩,⟨⟨false,1,2⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,1,2⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,9⟩,⟨false,0,0⟩,[256,32,1],[],(-4096),1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,9⟩,⟨false,0,0⟩,[256,-32,1],[],(-4096),1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,9⟩,⟨false,0,0⟩,[256,32,1],[],(-4096),1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,1,9⟩,⟨false,0,0⟩,[1],[],(-512),0⟩,⟨⟨false,1,2⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,1,2⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,4,9⟩,⟨false,0,0⟩,[1],[],4096,0⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,9⟩,⟨false,0,0⟩,[1],[],(-4096),0⟩,⟨⟨false,1,2⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,1,2⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,5,9⟩,⟨false,0,0⟩,[1],[],(-512),0⟩]
private def infinityRow0 : List WedgeChoice := [⟨false,0,2⟩,⟨false,0,2⟩,⟨false,1,9⟩,⟨false,2,6⟩,⟨false,2,6⟩,⟨false,8,9⟩,⟨false,0,2⟩,⟨false,0,2⟩,⟨false,0,9⟩,⟨false,0,2⟩,⟨false,0,2⟩,⟨false,0,9⟩,⟨false,2,8⟩,⟨false,2,8⟩,⟨false,0,9⟩,⟨false,0,2⟩,⟨false,0,2⟩,⟨false,0,9⟩,⟨false,2,6⟩,⟨false,2,6⟩,⟨false,0,9⟩,⟨false,1,2⟩,⟨false,1,2⟩,⟨false,0,9⟩,⟨false,1,2⟩,⟨false,1,2⟩,⟨false,0,9⟩,⟨false,0,2⟩,⟨false,0,2⟩,⟨false,0,9⟩,⟨false,0,2⟩,⟨false,0,2⟩,⟨false,0,9⟩,⟨false,0,2⟩,⟨false,0,2⟩,⟨false,1,9⟩,⟨false,1,2⟩,⟨false,1,2⟩,⟨false,4,9⟩,⟨false,0,2⟩,⟨false,0,2⟩,⟨false,0,9⟩,⟨false,1,2⟩,⟨false,1,2⟩,⟨false,5,9⟩]
private def divisor1 : Fin 3 → Coeffs := ![[65536,0,-512,0,1],[65536,0,-512,0,1],[65536,0,-512,0,1]]
private def primitive1_0 : Fin 16 → Coeffs := ![[16],[16],[],[],[16],[16],[],[],[-16],[16],[],[],[-16],[16],[],[]]
private def primitive1_1 : Fin 16 → Coeffs := ![[],[-128],[-16],[],[128],[],[-16],[],[],[],[],[],[],[],[],[]]
private def primitive1_2 : Fin 16 → Coeffs := ![[],[],[-4],[4],[],[],[-4],[4],[1],[],[4],[4],[1],[],[4],[4]]
private def primitive1 : Fin 3 → Fin 16 → Coeffs := ![primitive1_0,primitive1_1,primitive1_2]
private def primWitness1 : Fin 3 → PrimitiveWitness := ![⟨0,0,[1],[],16⟩,⟨1,0,[1],[],(-128)⟩,⟨2,0,[1],[],(-4)⟩]
private def pairRow1 : List PairWitness := [⟨⟨false,0,2⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,1,8⟩,⟨false,0,0⟩,[1],[],16384,0⟩,⟨⟨false,0,4⟩,⟨false,0,0⟩,[1],[],512,0⟩,⟨⟨false,0,4⟩,⟨false,0,0⟩,[1],[],512,0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],16384,0⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-256),1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-256),1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],16384,1⟩,⟨⟨false,0,4⟩,⟨false,0,0⟩,[1],[],8192,0⟩,⟨⟨false,0,4⟩,⟨false,0,0⟩,[1],[],8192,0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],16384,1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],256,1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],256,1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],16384,1⟩,⟨⟨false,0,8⟩,⟨false,0,0⟩,[256,32,1],[],(-16),1⟩,⟨⟨false,0,8⟩,⟨false,0,0⟩,[256,32,1],[],(-16),1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-16384),1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[256,32,1],[],(-16384),1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[256,32,1],[],16384,1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[256,-32,1],[],16384,1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[256,32,1],[],16384,1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,1,2⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,1,4⟩,⟨false,0,0⟩,[1],[],16384,0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],16384,0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,1,5⟩,⟨false,0,0⟩,[1],[],(-2048),0⟩]
private def infinityRow1 : List WedgeChoice := [⟨false,0,2⟩,⟨false,0,2⟩,⟨false,1,8⟩,⟨false,0,4⟩,⟨false,0,4⟩,⟨false,0,1⟩,⟨false,0,8⟩,⟨false,0,8⟩,⟨false,0,1⟩,⟨false,0,2⟩,⟨false,0,2⟩,⟨false,0,1⟩,⟨false,0,4⟩,⟨false,0,4⟩,⟨false,0,1⟩,⟨false,0,2⟩,⟨false,0,2⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,1,2⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,1,4⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,1,5⟩]
private def divisor2 : Fin 3 → Coeffs := ![[65536,0,-512,0,1],[65536,0,-512,0,1],[65536,0,-512,0,1]]
private def primitive2_0 : Fin 16 → Coeffs := ![[],[],[-16],[-16],[],[],[16],[16],[],[],[16],[-16],[],[],[-16],[16]]
private def primitive2_1 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[],[-128],[-112],[],[16],[],[16],[],[16]]
private def primitive2_2 : Fin 16 → Coeffs := ![[],[],[4],[-4],[],[],[-4],[4],[],[-1],[4],[-3],[],[1],[-4],[3]]
private def primitive2 : Fin 3 → Fin 16 → Coeffs := ![primitive2_0,primitive2_1,primitive2_2]
private def primWitness2 : Fin 3 → PrimitiveWitness := ![⟨2,0,[1],[],(-16)⟩,⟨8,0,[1],[],(-128)⟩,⟨2,0,[1],[],4⟩]
private def pairRow2 : List PairWitness := [⟨⟨false,0,2⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,8⟩,⟨false,0,0⟩,[1],[],16384,0⟩,⟨⟨false,2,8⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],256,1⟩,⟨⟨false,2,8⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],256,1⟩,⟨⟨false,0,8⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],16384,1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],256,1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],256,1⟩,⟨⟨false,0,8⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],16384,1⟩,⟨⟨false,2,6⟩,⟨false,0,0⟩,[1],[],8192,0⟩,⟨⟨false,2,6⟩,⟨false,0,0⟩,[1],[],8192,0⟩,⟨⟨false,0,8⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],16384,1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],256,1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],256,1⟩,⟨⟨false,0,8⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-16384),1⟩,⟨⟨false,1,2⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,1,2⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,8⟩,⟨false,0,0⟩,[256,32,1],[],(-16384),1⟩,⟨⟨false,1,2⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,1,2⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,8⟩,⟨false,0,0⟩,[256,32,1],[],16384,1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,8⟩,⟨false,0,0⟩,[256,-32,1],[],16384,1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,8⟩,⟨false,0,0⟩,[256,32,1],[],16384,1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,1,8⟩,⟨false,0,0⟩,[1],[],2048,0⟩,⟨⟨false,1,2⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,1,2⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,4,8⟩,⟨false,0,0⟩,[1],[],(-16384),0⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,8⟩,⟨false,0,0⟩,[1],[],16384,0⟩,⟨⟨false,1,2⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,1,2⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,5,8⟩,⟨false,0,0⟩,[1],[],2048,0⟩]
private def infinityRow2 : List WedgeChoice := [⟨false,0,2⟩,⟨false,0,2⟩,⟨false,0,8⟩,⟨false,0,2⟩,⟨false,0,2⟩,⟨false,0,8⟩,⟨false,2,6⟩,⟨false,2,6⟩,⟨false,0,8⟩,⟨false,0,2⟩,⟨false,0,2⟩,⟨false,0,8⟩,⟨false,2,8⟩,⟨false,2,8⟩,⟨false,0,8⟩,⟨false,1,2⟩,⟨false,1,2⟩,⟨false,0,8⟩,⟨false,1,2⟩,⟨false,1,2⟩,⟨false,0,8⟩,⟨false,0,2⟩,⟨false,0,2⟩,⟨false,0,8⟩,⟨false,0,2⟩,⟨false,0,2⟩,⟨false,0,8⟩,⟨false,0,2⟩,⟨false,0,2⟩,⟨false,1,8⟩,⟨false,1,2⟩,⟨false,1,2⟩,⟨false,4,8⟩,⟨false,0,2⟩,⟨false,0,2⟩,⟨false,0,8⟩,⟨false,1,2⟩,⟨false,1,2⟩,⟨false,5,8⟩]
private def divisor3 : Fin 3 → Coeffs := ![[65536,0,-512,0,1],[65536,0,-512,0,1],[65536,0,-512,0,1]]
private def primitive3_0 : Fin 16 → Coeffs := ![[-16],[-16],[],[],[16],[16],[],[],[16],[-16],[],[],[-16],[16],[],[]]
private def primitive3_1 : Fin 16 → Coeffs := ![[128],[112],[],[-16],[],[16],[],[16],[],[],[],[],[],[],[],[]]
private def primitive3_2 : Fin 16 → Coeffs := ![[-1],[],[-4],[-4],[1],[],[4],[4],[],[],[4],[-4],[],[],[-4],[4]]
private def primitive3 : Fin 3 → Fin 16 → Coeffs := ![primitive3_0,primitive3_1,primitive3_2]
private def primWitness3 : Fin 3 → PrimitiveWitness := ![⟨0,0,[1],[],(-16)⟩,⟨0,0,[1],[],128⟩,⟨0,0,[1],[],(-1)⟩]
private def pairRow3 : List PairWitness := [⟨⟨false,0,2⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],256,1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],256,1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-2048),1⟩,⟨⟨false,0,8⟩,⟨false,0,0⟩,[256,32,1],[],16,1⟩,⟨⟨false,0,8⟩,⟨false,0,0⟩,[256,32,1],[],16,1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-2048),1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-256),1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-256),1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-2048),1⟩,⟨⟨false,0,4⟩,⟨false,0,0⟩,[1],[],8192,0⟩,⟨⟨false,0,4⟩,⟨false,0,0⟩,[1],[],8192,0⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],2048,1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[256,32,1],[],(-16384),1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[256,32,1],[],(-2048),1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[256,-32,1],[],16384,1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[256,32,1],[],(-2048),1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],2048,0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,4⟩,⟨false,0,0⟩,[1],[],(-16384),0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-14336),0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,5⟩,⟨false,0,0⟩,[1],[],2048,0⟩]
private def infinityRow3 : List WedgeChoice := [⟨false,0,4⟩,⟨false,0,4⟩,⟨false,0,1⟩,⟨false,0,2⟩,⟨false,0,2⟩,⟨false,0,1⟩,⟨false,0,8⟩,⟨false,0,8⟩,⟨false,0,1⟩,⟨false,0,2⟩,⟨false,0,2⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,4⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,5⟩]
private def divisor4 : Fin 3 → Coeffs := ![[-4096,-256,16,1],[-4096,-256,16,1],[256,-32,1]]
private def primitive4_0 : Fin 16 → Coeffs := ![[0,-16,1],[0,-16,1],[256,-16],[256,-16],[0,16,1],[0,16,1],[-256,-16],[-256,-16],[256,-16],[-256,16],[0,-16,1],[0,16,-1],[256,16],[-256,-16],[0,-16,-1],[0,16,1]]
private def primitive4_1 : Fin 16 → Coeffs := ![[-2048,128],[-256,-16],[256,-16],[256,-16],[2048,128],[256,-16],[-256,-16],[-256,-16],[2048,-96],[-256,16],[-256,16],[-256,16],[2048,96],[-256,-16],[-256,-16],[-256,-16]]
private def primitive4_2 : Fin 16 → Coeffs := ![[512,32],[-512,-32],[3072,256],[512,-32],[-512,32],[512,-32],[-3072,256],[-512,-32],[512,32],[-512,-32],[4096,256],[512,32],[512,-32],[-512,32],[4096,-256],[512,-32]]
private def primitive4 : Fin 3 → Fin 16 → Coeffs := ![primitive4_0,primitive4_1,primitive4_2]
private def primWitness4 : Fin 3 → PrimitiveWitness := ![⟨0,6,[16],[-32,1],8192⟩,⟨0,1,[-1],[-8],4096⟩,⟨0,2,[8],[-1],1024⟩]
private def pairRow4 : List PairWitness := [⟨⟨false,0,2⟩,⟨false,0,0⟩,[-65536,-8192,0,32,1],[],(-1),2⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-65536,-8192,0,32,1],[],(-1),2⟩,⟨⟨false,0,4⟩,⟨false,0,0⟩,[-256,0,1],[],(-32768),1⟩,⟨⟨false,2,6⟩,⟨false,0,0⟩,[-256,0,1],[],512,1⟩,⟨⟨false,2,6⟩,⟨false,0,0⟩,[-256,0,1],[],512,1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-256,0,1],[],4096,1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-65536,-8192,0,32,1],[],(-1),2⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-65536,-8192,0,32,1],[],(-1),2⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-256,0,1],[],(-4096),1⟩,⟨⟨false,1,2⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],256,1⟩,⟨⟨false,1,2⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],256,1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-1048576,-196608,-8192,512,48,1],[],(-4096),2⟩,⟨⟨false,1,2⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],256,1⟩,⟨⟨false,1,2⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],256,1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-256,0,1],[],(-65536),1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-256,0,1],[],16,1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-256,0,1],[],16,1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-16,1],[],4096,1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-256,0,1],[],16,1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-256,0,1],[],16,1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-256,0,1],[],(-65536),1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-256,0,1],[],16,1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-256,0,1],[],16,1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],2048,1⟩,⟨⟨false,1,2⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],256,1⟩,⟨⟨false,1,2⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],256,1⟩,⟨⟨false,0,4⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-16384),1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-256,0,1],[],16,1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-256,0,1],[],16,1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[4096,-256,-16,1],[],2048,1⟩,⟨⟨false,1,2⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-256),1⟩,⟨⟨false,1,2⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-256),1⟩,⟨⟨false,0,5⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],2048,1⟩]
private def infinityRow4 : List WedgeChoice := [⟨false,0,2⟩,⟨false,0,2⟩,⟨false,0,4⟩,⟨false,0,4⟩,⟨false,0,4⟩,⟨false,0,1⟩,⟨false,0,2⟩,⟨false,0,2⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,5⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,5⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,4⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,5⟩]
private def divisor5 : Fin 3 → Coeffs := ![[-4096,-256,16,1],[-4096,-256,16,1],[256,-32,1]]
private def primitive5_0 : Fin 16 → Coeffs := ![[-256,16],[-256,16],[0,16,-1],[0,16,-1],[256,16],[256,16],[0,-16,-1],[0,-16,-1],[0,16,-1],[0,-16,1],[-256,16],[256,-16],[0,16,1],[0,-16,-1],[-256,-16],[256,16]]
private def primitive5_1 : Fin 16 → Coeffs := ![[-2048,128],[-256,-16],[256,-16],[256,-16],[-2048,-128],[-256,16],[256,16],[256,16],[2048,-96],[-256,16],[-256,16],[-256,16],[-2048,-96],[256,16],[256,16],[256,16]]
private def primitive5_2 : Fin 16 → Coeffs := ![[-512,-32],[512,32],[-4096,-256],[-512,-32],[512,-32],[-512,32],[4096,-256],[512,-32],[-512,-32],[512,32],[-4096,-192],[512,-32],[-512,32],[512,-32],[-4096,192],[512,32]]
private def primitive5 : Fin 3 → Fin 16 → Coeffs := ![primitive5_0,primitive5_1,primitive5_2]
private def primWitness5 : Fin 3 → PrimitiveWitness := ![⟨0,4,[1],[-1],(-512)⟩,⟨0,1,[-1],[-8],4096⟩,⟨0,4,[-1],[1],1024⟩]
private def pairRow5 : List PairWitness := [⟨⟨false,0,2⟩,⟨false,0,0⟩,[-65536,-8192,0,32,1],[],(-1),2⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-65536,-8192,0,32,1],[],(-1),2⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-256,0,1],[],4096,1⟩,⟨⟨false,0,4⟩,⟨false,0,0⟩,[-256,0,1],[],(-512),1⟩,⟨⟨false,0,4⟩,⟨false,0,0⟩,[-256,0,1],[],(-512),1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-256,0,1],[],(-4096),1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],256,1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],256,1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-1048576,-196608,-8192,512,48,1],[],(-4096),2⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],256,1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],256,1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-256,0,1],[],(-65536),1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-256),1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-256),1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-16,1],[],4096,1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-256),1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-256),1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-256,0,1],[],(-65536),1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-256),1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-256),1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],2048,1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],256,1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],256,1⟩,⟨⟨false,0,4⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-16384),1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-256),1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-256),1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[4096,-256,-16,1],[],2048,1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-256),1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-256),1⟩,⟨⟨false,0,5⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],2048,1⟩]
private def infinityRow5 : List WedgeChoice := [⟨false,0,2⟩,⟨false,0,2⟩,⟨false,0,1⟩,⟨false,2,6⟩,⟨false,2,6⟩,⟨false,0,1⟩,⟨false,1,2⟩,⟨false,1,2⟩,⟨false,0,1⟩,⟨false,1,2⟩,⟨false,1,2⟩,⟨false,0,4⟩,⟨false,0,2⟩,⟨false,0,2⟩,⟨false,0,1⟩,⟨false,0,2⟩,⟨false,0,2⟩,⟨false,0,4⟩,⟨false,0,2⟩,⟨false,0,2⟩,⟨false,0,1⟩,⟨false,1,2⟩,⟨false,1,2⟩,⟨false,0,4⟩,⟨false,0,2⟩,⟨false,0,2⟩,⟨false,0,1⟩,⟨false,1,2⟩,⟨false,1,2⟩,⟨false,0,5⟩]
private def divisor6 : Fin 3 → Coeffs := ![[-4096,-256,16,1],[-4096,-256,16,1],[256,-32,1]]
private def primitive6_0 : Fin 16 → Coeffs := ![[0,16,-1],[0,16,-1],[-256,16],[-256,16],[0,16,1],[0,16,1],[-256,-16],[-256,-16],[-256,16],[256,-16],[0,16,-1],[0,-16,1],[256,16],[-256,-16],[0,-16,-1],[0,16,1]]
private def primitive6_1 : Fin 16 → Coeffs := ![[-2048,128],[256,16],[256,-16],[256,-16],[2048,128],[-256,16],[-256,-16],[-256,-16],[1536,-128],[-256,16],[-256,16],[-256,16],[1536,128],[-256,-16],[-256,-16],[-256,-16]]
private def primitive6_2 : Fin 16 → Coeffs := ![[512,32],[-512,-32],[4096,256],[512,32],[512,-32],[-512,32],[4096,-256],[512,-32],[512,32],[-512,-32],[3072,256],[512,-32],[-512,32],[512,-32],[-3072,256],[-512,-32]]
private def primitive6 : Fin 3 → Fin 16 → Coeffs := ![primitive6_0,primitive6_1,primitive6_2]
private def primWitness6 : Fin 3 → PrimitiveWitness := ![⟨0,6,[16],[32,-1],(-8192)⟩,⟨0,1,[1],[-8],(-4096)⟩,⟨0,4,[-1],[-1],(-1024)⟩]
private def pairRow6 : List PairWitness := [⟨⟨false,0,2⟩,⟨false,0,0⟩,[-65536,-8192,0,32,1],[],1,2⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-65536,-8192,0,32,1],[],1,2⟩,⟨⟨false,0,4⟩,⟨false,0,0⟩,[-256,0,1],[],32768,1⟩,⟨⟨false,1,2⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-256),1⟩,⟨⟨false,1,2⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-256),1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-1048576,-196608,-8192,512,48,1],[],(-4096),2⟩,⟨⟨false,1,2⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-256),1⟩,⟨⟨false,1,2⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-256),1⟩,⟨⟨false,0,4⟩,⟨false,0,0⟩,[-256,0,1],[],524288,1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-256,0,1],[],(-16),1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-256,0,1],[],(-16),1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-16,1],[],4096,1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-256,0,1],[],(-16),1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-256,0,1],[],(-16),1⟩,⟨⟨false,0,4⟩,⟨false,0,0⟩,[256,32,1],[],(-524288),1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-256,0,1],[],(-16),1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-256,0,1],[],(-16),1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],2048,1⟩,⟨⟨false,1,2⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-256),1⟩,⟨⟨false,1,2⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-256),1⟩,⟨⟨false,0,4⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-16384),1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-256,0,1],[],(-16),1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-256,0,1],[],(-16),1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[4096,-256,-16,1],[],(-2048),1⟩,⟨⟨false,1,2⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],256,1⟩,⟨⟨false,1,2⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],256,1⟩,⟨⟨false,0,5⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],2048,1⟩]
private def infinityRow6 : List WedgeChoice := [⟨false,0,2⟩,⟨false,0,2⟩,⟨false,0,4⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,4⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,5⟩]
private def divisor7 : Fin 3 → Coeffs := ![[-4096,-256,16,1],[-4096,-256,16,1],[256,-32,1]]
private def primitive7_0 : Fin 16 → Coeffs := ![[-256,16],[-256,16],[0,16,-1],[0,16,-1],[-256,-16],[-256,-16],[0,16,1],[0,16,1],[0,16,-1],[0,-16,1],[-256,16],[256,-16],[0,-16,-1],[0,16,1],[256,16],[-256,-16]]
private def primitive7_1 : Fin 16 → Coeffs := ![[2048,-128],[-256,-16],[-256,16],[-256,16],[2048,128],[-256,16],[-256,-16],[-256,-16],[-1536,128],[256,-16],[256,-16],[256,-16],[1536,128],[-256,-16],[-256,-16],[-256,-16]]
private def primitive7_2 : Fin 16 → Coeffs := ![[-512,-32],[512,32],[-4096,-192],[512,-32],[-512,32],[512,-32],[-4096,192],[512,32],[-512,-32],[512,32],[-4096,-256],[-512,-32],[512,-32],[-512,32],[4096,-256],[512,-32]]
private def primitive7 : Fin 3 → Fin 16 → Coeffs := ![primitive7_0,primitive7_1,primitive7_2]
private def primWitness7 : Fin 3 → PrimitiveWitness := ![⟨0,4,[-1],[-1],512⟩,⟨0,1,[-1],[8],(-4096)⟩,⟨0,2,[-6],[1],(-1024)⟩]
private def pairRow7 : List PairWitness := [⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],256,1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],256,1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-1048576,-196608,-8192,512,48,1],[],4096,2⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],256,1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],256,1⟩,⟨⟨false,0,7⟩,⟨false,0,0⟩,[-256,0,1],[],(-65536),1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-256),1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-256),1⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[-16,1],[],(-4096),1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-256),1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-256),1⟩,⟨⟨false,0,5⟩,⟨false,0,0⟩,[-1048576,-196608,-8192,512,48,1],[],(-4096),2⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-256),1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-256),1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-2048),1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],256,1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],256,1⟩,⟨⟨false,0,4⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],16384,1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-256),1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-256),1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[4096,-256,-16,1],[],2048,1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-256),1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-256),1⟩,⟨⟨false,0,5⟩,⟨false,0,0⟩,[-4096,-256,16,1],[],(-2048),1⟩]
private def infinityRow7 : List WedgeChoice := [⟨false,1,2⟩,⟨false,1,2⟩,⟨false,0,1⟩,⟨false,1,2⟩,⟨false,1,2⟩,⟨false,0,1⟩,⟨false,0,2⟩,⟨false,0,2⟩,⟨false,0,1⟩,⟨false,0,2⟩,⟨false,0,2⟩,⟨false,0,1⟩,⟨false,0,2⟩,⟨false,0,2⟩,⟨false,0,1⟩,⟨false,1,2⟩,⟨false,1,2⟩,⟨false,0,4⟩,⟨false,0,2⟩,⟨false,0,2⟩,⟨false,0,1⟩,⟨false,1,2⟩,⟨false,1,2⟩,⟨false,0,5⟩]
private def divisor8 : Fin 3 → Coeffs := ![[65536,0,-512,0,1],[256,32,1],[65536,0,-512,0,1]]
private def primitive8_0 : Fin 16 → Coeffs := ![[],[16],[],[16],[-16],[],[16],[],[],[16],[],[16],[-16],[],[16],[]]
private def primitive8_1 : Fin 16 → Coeffs := ![[-32768,4096,-128],[-61440,7680,-240],[-4096,512,-16],[4096,-512,16],[32768,4096,128],[-4096,512,-16],[-4096,-512,-16],[-4096,-512,-16],[32768,-4096,128],[61440,-7680,240],[4096,-512,16],[-4096,512,-16],[32768,3072,128],[-4096,-512,-16],[-4096,-512,-16],[-4096,-512,-16]]
private def primitive8_2 : Fin 16 → Coeffs := ![[4],[-4],[30],[2],[],[],[2],[-2],[4],[-4],[30],[2],[],[],[2],[-2]]
private def primitive8 : Fin 3 → Fin 16 → Coeffs := ![primitive8_0,primitive8_1,primitive8_2]
private def primWitness8 : Fin 3 → PrimitiveWitness := ![⟨1,0,[1],[],16⟩,⟨0,4,[-32,-1],[32,-1],2097152⟩,⟨0,0,[1],[],4⟩]
private def pairRow8 : List PairWitness := [⟨⟨false,1,9⟩,⟨false,0,0⟩,[1],[],(-512),0⟩,⟨⟨false,1,9⟩,⟨false,0,0⟩,[1],[],(-512),0⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[65536,16384,1536,64,1],[],4096,2⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,8⟩,⟨false,0,0⟩,[1],[],(-32768),1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[65536,16384,1536,64,1],[],4096,2⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[256,32,1],[],(-2048),1⟩,⟨⟨false,1,4⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,1,4⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,4⟩,⟨false,0,0⟩,[256,32,1],[],16384,1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[256,32,1],[],30720,1⟩,⟨⟨false,1,4⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,1,4⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,5⟩,⟨false,0,0⟩,[256,32,1],[],(-2048),1⟩]
private def infinityRow8 : List WedgeChoice := [⟨false,1,9⟩,⟨false,1,9⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,8⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,1,4⟩,⟨false,1,4⟩,⟨false,0,4⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,1,4⟩,⟨false,1,4⟩,⟨false,0,5⟩]
private def divisor9 : Fin 3 → Coeffs := ![[65536,0,-512,0,1],[256,32,1],[65536,-16384,1536,-64,1]]
private def primitive9_0 : Fin 16 → Coeffs := ![[],[16],[],[16],[-16],[],[16],[],[],[-16],[],[-16],[16],[],[-16],[]]
private def primitive9_1 : Fin 16 → Coeffs := ![[32768,-4096,128],[-4096,-512,-16],[-4096,512,-16],[-4096,512,-16],[32768,4096,128],[4096,512,16],[-4096,-512,-16],[4096,512,16],[-32768,3072,-128],[4096,-512,16],[4096,-512,16],[4096,-512,16],[32768,4096,128],[4096,512,16],[-4096,-512,-16],[4096,512,16]]
private def primitive9_2 : Fin 16 → Coeffs := ![[],[],[-2],[2],[-4],[4],[-30],[-2],[],[],[2],[-2],[4],[-4],[30],[2]]
private def primitive9 : Fin 3 → Fin 16 → Coeffs := ![primitive9_0,primitive9_1,primitive9_2]
private def primWitness9 : Fin 3 → PrimitiveWitness := ![⟨1,0,[1],[],16⟩,⟨0,1,[-32,-1],[256,-8],(-2097152)⟩,⟨2,0,[1],[],(-2)⟩]
private def pairRow9 : List PairWitness := [⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[1],[],4096,1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,9⟩,⟨false,0,0⟩,[65536,16384,1536,64,1],[],(-4096),2⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[256,32,1],[],2048,1⟩,⟨⟨false,1,4⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,1,4⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,4⟩,⟨false,0,0⟩,[256,32,1],[],(-16384),1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[256,-32,1],[],2048,1⟩,⟨⟨false,1,4⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,1,4⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,5⟩,⟨false,0,0⟩,[256,32,1],[],2048,1⟩]
private def infinityRow9 : List WedgeChoice := [⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,8⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,1,4⟩,⟨false,1,4⟩,⟨false,0,4⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,1,4⟩,⟨false,1,4⟩,⟨false,0,5⟩]
private def divisor10 : Fin 3 → Coeffs := ![[65536,0,-512,0,1],[256,-32,1],[65536,0,-512,0,1]]
private def primitive10_0 : Fin 16 → Coeffs := ![[16],[],[16],[],[],[-16],[],[16],[16],[],[16],[],[],[-16],[],[16]]
private def primitive10_1 : Fin 16 → Coeffs := ![[32768,4096,128],[61440,7680,240],[4096,512,16],[-4096,-512,-16],[-32768,-4096,-128],[4096,-512,16],[4096,512,16],[4096,512,16],[32768,4096,128],[61440,7680,240],[4096,512,16],[-4096,-512,-16],[32768,3072,128],[-4096,-512,-16],[-4096,-512,-16],[-4096,-512,-16]]
private def primitive10_2 : Fin 16 → Coeffs := ![[],[],[2],[-2],[],[],[-2],[-2],[],[],[2],[-2],[],[],[-2],[-2]]
private def primitive10 : Fin 3 → Fin 16 → Coeffs := ![primitive10_0,primitive10_1,primitive10_2]
private def primWitness10 : Fin 3 → PrimitiveWitness := ![⟨0,0,[1],[],16⟩,⟨0,5,[32,-1],[256,8],2097152⟩,⟨2,0,[1],[],2⟩]
private def pairRow10 : List PairWitness := [⟨⟨false,0,8⟩,⟨false,0,0⟩,[1],[],(-512),0⟩,⟨⟨false,0,8⟩,⟨false,0,0⟩,[1],[],(-512),0⟩,⟨⟨false,0,2⟩,⟨false,0,0⟩,[1],[],(-4096),1⟩,⟨⟨false,0,4⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,4⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[256,-32,1],[],2048,1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,4⟩,⟨false,0,0⟩,[256,-32,1],[],(-16384),1⟩,⟨⟨false,0,4⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,4⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[256,-32,1],[],(-30720),1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,5⟩,⟨false,0,0⟩,[256,-32,1],[],2048,1⟩]
private def infinityRow10 : List WedgeChoice := [⟨false,0,8⟩,⟨false,0,8⟩,⟨false,0,1⟩,⟨false,0,4⟩,⟨false,0,4⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,4⟩,⟨false,0,4⟩,⟨false,0,4⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,5⟩]
private def divisor11 : Fin 3 → Coeffs := ![[65536,0,-512,0,1],[256,32,1],[65536,0,-512,0,1]]
private def primitive11_0 : Fin 16 → Coeffs := ![[16],[],[16],[],[],[-16],[],[16],[-16],[],[-16],[],[],[16],[],[-16]]
private def primitive11_1 : Fin 16 → Coeffs := ![[32768,-4096,128],[-4096,-512,-16],[-4096,512,-16],[-4096,512,-16],[32768,-4096,128],[4096,-512,16],[-4096,512,-16],[4096,-512,16],[32768,-3072,128],[-4096,512,-16],[-4096,512,-16],[-4096,512,-16],[-32768,4096,-128],[-4096,512,-16],[4096,-512,16],[-4096,512,-16]]
private def primitive11_2 : Fin 16 → Coeffs := ![[],[],[-2],[-2],[],[],[2],[-2],[],[],[2],[2],[],[],[-2],[2]]
private def primitive11 : Fin 3 → Fin 16 → Coeffs := ![primitive11_0,primitive11_1,primitive11_2]
private def primWitness11 : Fin 3 → PrimitiveWitness := ![⟨0,0,[1],[],16⟩,⟨0,1,[-32,-1],[256,-8],(-2097152)⟩,⟨2,0,[1],[],(-2)⟩]
private def pairRow11 : List PairWitness := [⟨⟨false,0,4⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,4⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[256,32,1],[],2048,1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,4⟩,⟨false,0,0⟩,[256,32,1],[],(-16384),1⟩,⟨⟨false,0,4⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,4⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[256,-32,1],[],2048,1⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,5⟩,⟨false,0,0⟩,[256,32,1],[],2048,1⟩]
private def infinityRow11 : List WedgeChoice := [⟨false,0,4⟩,⟨false,0,4⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,4⟩,⟨false,0,4⟩,⟨false,0,4⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,5⟩]
private def divisor12 : Fin 3 → Coeffs := ![[65536,0,-512,0,1],[65536,0,-512,0,1],[256,32,1]]
private def primitive12_0 : Fin 16 → Coeffs := ![[16],[],[16],[],[16],[],[-16],[],[-16],[],[-16],[],[16],[],[-16],[]]
private def primitive12_1 : Fin 16 → Coeffs := ![[],[16],[],[],[],[],[],[],[-16],[],[],[],[],[],[],[]]
private def primitive12_2 : Fin 16 → Coeffs := ![[-1024,128,-4],[1024,-128,4],[-8192,896,-32],[-1024,0,-4],[1024,-128,4],[1024,-128,4],[-8192,1152,-32],[15360,-2048,60],[1024,-128,4],[-1024,128,-4],[8192,-896,32],[1024,0,4],[1024,-128,4],[1024,-128,4],[-8192,896,-32],[15360,-1792,60]]
private def primitive12 : Fin 3 → Fin 16 → Coeffs := ![primitive12_0,primitive12_1,primitive12_2]
private def primWitness12 : Fin 3 → PrimitiveWitness := ![⟨0,0,[1],[],16⟩,⟨1,0,[1],[],16⟩,⟨0,2,[-224,8],[32,-1],(-32768)⟩]
private def pairRow12 : List PairWitness := [⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],256,0⟩,⟨⟨false,1,4⟩,⟨false,0,0⟩,[1],[],(-2048),0⟩,⟨⟨false,0,8⟩,⟨false,0,0⟩,[1],[],512,0⟩,⟨⟨false,0,8⟩,⟨false,0,0⟩,[1],[],512,0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-2048),0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,1,5⟩,⟨false,0,0⟩,[1],[],256,0⟩]
private def infinityRow12 : List WedgeChoice := [⟨false,0,1⟩,⟨false,0,1⟩,⟨false,1,4⟩,⟨false,0,8⟩,⟨false,0,8⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,1⟩,⟨false,1,5⟩]
private def divisor13 : Fin 3 → Coeffs := ![[65536,0,-512,0,1],[65536,0,-512,0,1],[256,32,1]]
private def primitive13_0 : Fin 16 → Coeffs := ![[],[16],[],[16],[],[16],[],[-16],[],[16],[],[16],[],[-16],[],[16]]
private def primitive13_1 : Fin 16 → Coeffs := ![[],[],[],[],[-128],[],[16],[16],[],[],[],[],[-112],[16],[16],[16]]
private def primitive13_2 : Fin 16 → Coeffs := ![[1024,128,4],[-1024,-128,-4],[8192,896,32],[1024,0,4],[-1024,128,-4],[-1024,128,-4],[-8192,1152,-32],[1024,-256,4],[1024,128,4],[-1024,-128,-4],[8192,896,32],[1024,0,4],[1024,-128,4],[1024,-128,4],[8192,-896,32],[-1024,0,-4]]
private def primitive13 : Fin 3 → Fin 16 → Coeffs := ![primitive13_0,primitive13_1,primitive13_2]
private def primWitness13 : Fin 3 → PrimitiveWitness := ![⟨1,0,[1],[],16⟩,⟨4,0,[1],[],(-128)⟩,⟨0,2,[-224,-8],[32,1],32768⟩]
private def pairRow13 : List PairWitness := [⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,4⟩,⟨false,0,0⟩,[1],[],16384,0⟩,⟨⟨false,1,9⟩,⟨false,0,0⟩,[1],[],512,0⟩,⟨⟨false,1,9⟩,⟨false,0,0⟩,[1],[],512,0⟩,⟨⟨false,4,5⟩,⟨false,0,0⟩,[1],[],(-2048),0⟩]
private def infinityRow13 : List WedgeChoice := [⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,4⟩,⟨false,1,9⟩,⟨false,1,9⟩,⟨false,4,5⟩]
private def divisor14 : Fin 3 → Coeffs := ![[65536,0,-512,0,1],[65536,0,-512,0,1],[256,-32,1]]
private def primitive14_0 : Fin 16 → Coeffs := ![[16],[],[16],[],[16],[],[-16],[],[16],[],[16],[],[-16],[],[16],[]]
private def primitive14_1 : Fin 16 → Coeffs := ![[128],[],[-16],[-16],[],[],[],[],[-112],[16],[16],[16],[],[],[],[]]
private def primitive14_2 : Fin 16 → Coeffs := ![[1024,128,4],[1024,128,4],[-8192,-896,-32],[15360,1792,60],[-1024,128,-4],[1024,-128,4],[-8192,896,-32],[-1024,0,-4],[1024,128,4],[1024,128,4],[-8192,-1152,-32],[15360,2048,60],[1024,-128,4],[-1024,128,-4],[8192,-896,32],[1024,0,4]]
private def primitive14 : Fin 3 → Fin 16 → Coeffs := ![primitive14_0,primitive14_1,primitive14_2]
private def primWitness14 : Fin 3 → PrimitiveWitness := ![⟨0,0,[1],[],16⟩,⟨0,0,[1],[],128⟩,⟨0,2,[224,8],[32,1],(-32768)⟩]
private def pairRow14 : List PairWitness := [⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,1⟩,⟨false,0,0⟩,[1],[],(-256),0⟩,⟨⟨false,0,5⟩,⟨false,0,0⟩,[1],[],2048,0⟩]
private def infinityRow14 : List WedgeChoice := [⟨false,0,1⟩,⟨false,0,1⟩,⟨false,0,5⟩]
private def divisor15 : Fin 3 → Coeffs := ![[65536,0,-512,0,1],[65536,0,-512,0,1],[256,-32,1]]
private def primitive15_0 : Fin 16 → Coeffs := ![[],[-16],[],[-16],[],[-16],[],[16],[],[16],[],[16],[],[-16],[],[16]]
private def primitive15_1 : Fin 16 → Coeffs := ![[],[],[],[],[],[16],[],[],[],[],[],[],[16],[],[],[]]
private def primitive15_2 : Fin 16 → Coeffs := ![[-1024,-128,-4],[-1024,-128,-4],[-8192,-896,-32],[1024,0,4],[1024,128,4],[-1024,-128,-4],[8192,896,32],[1024,0,4],[1024,128,4],[1024,128,4],[8192,1152,32],[-1024,-256,-4],[1024,128,4],[-1024,-128,-4],[8192,896,32],[1024,0,4]]
private def primitive15 : Fin 3 → Fin 16 → Coeffs := ![primitive15_0,primitive15_1,primitive15_2]
private def primWitness15 : Fin 3 → PrimitiveWitness := ![⟨1,0,[1],[],(-16)⟩,⟨5,0,[1],[],16⟩,⟨0,2,[-224,-8],[32,1],(-32768)⟩]
private def pairRow15 : List PairWitness := []
private def infinityRow15 : List WedgeChoice := []

private def pairRows : Fin 16 → List PairWitness := ![pairRow0,pairRow1,pairRow2,pairRow3,pairRow4,pairRow5,pairRow6,pairRow7,pairRow8,pairRow9,pairRow10,pairRow11,pairRow12,pairRow13,pairRow14,pairRow15]
private def infinityRows : Fin 16 → List WedgeChoice := ![infinityRow0,infinityRow1,infinityRow2,infinityRow3,infinityRow4,infinityRow5,infinityRow6,infinityRow7,infinityRow8,infinityRow9,infinityRow10,infinityRow11,infinityRow12,infinityRow13,infinityRow14,infinityRow15]
def data : Data where
  family := Brent.Paper2.Early.RationalFamilies.Chart4.family
  divisor := ![divisor0,divisor1,divisor2,divisor3,divisor4,divisor5,divisor6,divisor7,divisor8,divisor9,divisor10,divisor11,divisor12,divisor13,divisor14,divisor15]
  primitive := ![primitive0,primitive1,primitive2,primitive3,primitive4,primitive5,primitive6,primitive7,primitive8,primitive9,primitive10,primitive11,primitive12,primitive13,primitive14,primitive15]
  q := ![[4096],[4096],[4096],[4096],[268435456,0,-2097152,0,4096],[268435456,0,-2097152,0,4096],[268435456,0,-2097152,0,4096],[268435456,0,-2097152,0,4096],[1048576,-131072,4096],[1048576,131072,4096],[1048576,131072,4096],[1048576,-131072,4096],[1048576,-131072,4096],[1048576,-131072,4096],[1048576,131072,4096],[1048576,131072,4096]]
  degree := ![![0,0,0],![0,0,0],![0,0,0],![0,0,0],![2,1,1],![2,1,1],![2,1,1],![2,1,1],![0,2,0],![0,2,0],![0,2,0],![0,2,0],![0,0,2],![0,0,2],![0,0,2],![0,0,2]]
  qDegree := ![0,0,0,0,4,4,4,4,2,2,2,2,2,2,2,2]
  bad := [65536,0,-512,0,1]
  badTerm := 4
  badScale := 4096
  primitiveWitness := ![primWitness0,primWitness1,primWitness2,primWitness3,primWitness4,primWitness5,primWitness6,primWitness7,primWitness8,primWitness9,primWitness10,primWitness11,primWitness12,primWitness13,primWitness14,primWitness15]
  pairWitness s r p := (pairRows s).getD ((r.val-s.val-1)*3+p.val) defaultPair
  leadWitness := ![![2,9,1],![0,1,2],![2,8,2],![0,0,0],![0,0,0],![2,0,0],![0,0,0],![2,0,0],![1,0,0],![1,0,2],![0,0,2],![0,0,2],![0,1,0],![1,4,0],![0,0,0],![1,5,0]]
  infinityWitness s r p := (infinityRows s).getD ((r.val-s.val-1)*3+p.val) defaultChoice
  finiteInfinity := true
  infinityPole := 0

private theorem factor0_0 (a : Fin 16) : factorCheck data 0 0 a := by
  fin_cases a <;> decide +kernel
private theorem factor0_1 (a : Fin 16) : factorCheck data 0 1 a := by
  fin_cases a <;> decide +kernel
private theorem factor0_2 (a : Fin 16) : factorCheck data 0 2 a := by
  fin_cases a <;> decide +kernel
private theorem factors0 (m : Fin 3) (a : Fin 16) : factorCheck data 0 m a := by
  fin_cases m
  · exact factor0_0 a
  · exact factor0_1 a
  · exact factor0_2 a
private theorem pairs0 : ∀ r : Fin 16, (0 : Fin 16) < r → ∀ p : Fin 3, pairCheck data 0 r p := by
  intro r
  fin_cases r <;> decide +kernel
private theorem infinities0 : ∀ r : Fin 16, (0 : Fin 16) < r → ∀ p : Fin 3, infinityCheck data 0 r p := by
  intro r
  fin_cases r <;> decide +kernel
private theorem degrees0 (m : Fin 3) (a : Fin 16) : degreeCheck data 0 m a := by
  fin_cases m <;> fin_cases a <;> decide +kernel
private theorem factor1_0 (a : Fin 16) : factorCheck data 1 0 a := by
  fin_cases a <;> decide +kernel
private theorem factor1_1 (a : Fin 16) : factorCheck data 1 1 a := by
  fin_cases a <;> decide +kernel
private theorem factor1_2 (a : Fin 16) : factorCheck data 1 2 a := by
  fin_cases a <;> decide +kernel
private theorem factors1 (m : Fin 3) (a : Fin 16) : factorCheck data 1 m a := by
  fin_cases m
  · exact factor1_0 a
  · exact factor1_1 a
  · exact factor1_2 a
private theorem pairs1 : ∀ r : Fin 16, (1 : Fin 16) < r → ∀ p : Fin 3, pairCheck data 1 r p := by
  intro r
  fin_cases r <;> decide +kernel
private theorem infinities1 : ∀ r : Fin 16, (1 : Fin 16) < r → ∀ p : Fin 3, infinityCheck data 1 r p := by
  intro r
  fin_cases r <;> decide +kernel
private theorem degrees1 (m : Fin 3) (a : Fin 16) : degreeCheck data 1 m a := by
  fin_cases m <;> fin_cases a <;> decide +kernel
private theorem factor2_0 (a : Fin 16) : factorCheck data 2 0 a := by
  fin_cases a <;> decide +kernel
private theorem factor2_1 (a : Fin 16) : factorCheck data 2 1 a := by
  fin_cases a <;> decide +kernel
private theorem factor2_2 (a : Fin 16) : factorCheck data 2 2 a := by
  fin_cases a <;> decide +kernel
private theorem factors2 (m : Fin 3) (a : Fin 16) : factorCheck data 2 m a := by
  fin_cases m
  · exact factor2_0 a
  · exact factor2_1 a
  · exact factor2_2 a
private theorem pairs2 : ∀ r : Fin 16, (2 : Fin 16) < r → ∀ p : Fin 3, pairCheck data 2 r p := by
  intro r
  fin_cases r <;> decide +kernel
private theorem infinities2 : ∀ r : Fin 16, (2 : Fin 16) < r → ∀ p : Fin 3, infinityCheck data 2 r p := by
  intro r
  fin_cases r <;> decide +kernel
private theorem degrees2 (m : Fin 3) (a : Fin 16) : degreeCheck data 2 m a := by
  fin_cases m <;> fin_cases a <;> decide +kernel
private theorem factor3_0 (a : Fin 16) : factorCheck data 3 0 a := by
  fin_cases a <;> decide +kernel
private theorem factor3_1 (a : Fin 16) : factorCheck data 3 1 a := by
  fin_cases a <;> decide +kernel
private theorem factor3_2 (a : Fin 16) : factorCheck data 3 2 a := by
  fin_cases a <;> decide +kernel
private theorem factors3 (m : Fin 3) (a : Fin 16) : factorCheck data 3 m a := by
  fin_cases m
  · exact factor3_0 a
  · exact factor3_1 a
  · exact factor3_2 a
private theorem pairs3 : ∀ r : Fin 16, (3 : Fin 16) < r → ∀ p : Fin 3, pairCheck data 3 r p := by
  intro r
  fin_cases r <;> decide +kernel
private theorem infinities3 : ∀ r : Fin 16, (3 : Fin 16) < r → ∀ p : Fin 3, infinityCheck data 3 r p := by
  intro r
  fin_cases r <;> decide +kernel
private theorem degrees3 (m : Fin 3) (a : Fin 16) : degreeCheck data 3 m a := by
  fin_cases m <;> fin_cases a <;> decide +kernel
private theorem factor4_0 (a : Fin 16) : factorCheck data 4 0 a := by
  fin_cases a <;> decide +kernel
private theorem factor4_1 (a : Fin 16) : factorCheck data 4 1 a := by
  fin_cases a <;> decide +kernel
private theorem factor4_2 (a : Fin 16) : factorCheck data 4 2 a := by
  fin_cases a <;> decide +kernel
private theorem factors4 (m : Fin 3) (a : Fin 16) : factorCheck data 4 m a := by
  fin_cases m
  · exact factor4_0 a
  · exact factor4_1 a
  · exact factor4_2 a
private theorem pairs4 : ∀ r : Fin 16, (4 : Fin 16) < r → ∀ p : Fin 3, pairCheck data 4 r p := by
  intro r
  fin_cases r <;> decide +kernel
private theorem infinities4 : ∀ r : Fin 16, (4 : Fin 16) < r → ∀ p : Fin 3, infinityCheck data 4 r p := by
  intro r
  fin_cases r <;> decide +kernel
private theorem degrees4 (m : Fin 3) (a : Fin 16) : degreeCheck data 4 m a := by
  fin_cases m <;> fin_cases a <;> decide +kernel
private theorem factor5_0 (a : Fin 16) : factorCheck data 5 0 a := by
  fin_cases a <;> decide +kernel
private theorem factor5_1 (a : Fin 16) : factorCheck data 5 1 a := by
  fin_cases a <;> decide +kernel
private theorem factor5_2 (a : Fin 16) : factorCheck data 5 2 a := by
  fin_cases a <;> decide +kernel
private theorem factors5 (m : Fin 3) (a : Fin 16) : factorCheck data 5 m a := by
  fin_cases m
  · exact factor5_0 a
  · exact factor5_1 a
  · exact factor5_2 a
private theorem pairs5 : ∀ r : Fin 16, (5 : Fin 16) < r → ∀ p : Fin 3, pairCheck data 5 r p := by
  intro r
  fin_cases r <;> decide +kernel
private theorem infinities5 : ∀ r : Fin 16, (5 : Fin 16) < r → ∀ p : Fin 3, infinityCheck data 5 r p := by
  intro r
  fin_cases r <;> decide +kernel
private theorem degrees5 (m : Fin 3) (a : Fin 16) : degreeCheck data 5 m a := by
  fin_cases m <;> fin_cases a <;> decide +kernel
private theorem factor6_0 (a : Fin 16) : factorCheck data 6 0 a := by
  fin_cases a <;> decide +kernel
private theorem factor6_1 (a : Fin 16) : factorCheck data 6 1 a := by
  fin_cases a <;> decide +kernel
private theorem factor6_2 (a : Fin 16) : factorCheck data 6 2 a := by
  fin_cases a <;> decide +kernel
private theorem factors6 (m : Fin 3) (a : Fin 16) : factorCheck data 6 m a := by
  fin_cases m
  · exact factor6_0 a
  · exact factor6_1 a
  · exact factor6_2 a
private theorem pairs6 : ∀ r : Fin 16, (6 : Fin 16) < r → ∀ p : Fin 3, pairCheck data 6 r p := by
  intro r
  fin_cases r <;> decide +kernel
private theorem infinities6 : ∀ r : Fin 16, (6 : Fin 16) < r → ∀ p : Fin 3, infinityCheck data 6 r p := by
  intro r
  fin_cases r <;> decide +kernel
private theorem degrees6 (m : Fin 3) (a : Fin 16) : degreeCheck data 6 m a := by
  fin_cases m <;> fin_cases a <;> decide +kernel
private theorem factor7_0 (a : Fin 16) : factorCheck data 7 0 a := by
  fin_cases a <;> decide +kernel
private theorem factor7_1 (a : Fin 16) : factorCheck data 7 1 a := by
  fin_cases a <;> decide +kernel
private theorem factor7_2 (a : Fin 16) : factorCheck data 7 2 a := by
  fin_cases a <;> decide +kernel
private theorem factors7 (m : Fin 3) (a : Fin 16) : factorCheck data 7 m a := by
  fin_cases m
  · exact factor7_0 a
  · exact factor7_1 a
  · exact factor7_2 a
private theorem pairs7 : ∀ r : Fin 16, (7 : Fin 16) < r → ∀ p : Fin 3, pairCheck data 7 r p := by
  intro r
  fin_cases r <;> decide +kernel
private theorem infinities7 : ∀ r : Fin 16, (7 : Fin 16) < r → ∀ p : Fin 3, infinityCheck data 7 r p := by
  intro r
  fin_cases r <;> decide +kernel
private theorem degrees7 (m : Fin 3) (a : Fin 16) : degreeCheck data 7 m a := by
  fin_cases m <;> fin_cases a <;> decide +kernel
private theorem factor8_0 (a : Fin 16) : factorCheck data 8 0 a := by
  fin_cases a <;> decide +kernel
private theorem factor8_1 (a : Fin 16) : factorCheck data 8 1 a := by
  fin_cases a <;> decide +kernel
private theorem factor8_2 (a : Fin 16) : factorCheck data 8 2 a := by
  fin_cases a <;> decide +kernel
private theorem factors8 (m : Fin 3) (a : Fin 16) : factorCheck data 8 m a := by
  fin_cases m
  · exact factor8_0 a
  · exact factor8_1 a
  · exact factor8_2 a
private theorem pairs8 : ∀ r : Fin 16, (8 : Fin 16) < r → ∀ p : Fin 3, pairCheck data 8 r p := by
  intro r
  fin_cases r <;> decide +kernel
private theorem infinities8 : ∀ r : Fin 16, (8 : Fin 16) < r → ∀ p : Fin 3, infinityCheck data 8 r p := by
  intro r
  fin_cases r <;> decide +kernel
private theorem degrees8 (m : Fin 3) (a : Fin 16) : degreeCheck data 8 m a := by
  fin_cases m <;> fin_cases a <;> decide +kernel
private theorem factor9_0 (a : Fin 16) : factorCheck data 9 0 a := by
  fin_cases a <;> decide +kernel
private theorem factor9_1 (a : Fin 16) : factorCheck data 9 1 a := by
  fin_cases a <;> decide +kernel
private theorem factor9_2 (a : Fin 16) : factorCheck data 9 2 a := by
  fin_cases a <;> decide +kernel
private theorem factors9 (m : Fin 3) (a : Fin 16) : factorCheck data 9 m a := by
  fin_cases m
  · exact factor9_0 a
  · exact factor9_1 a
  · exact factor9_2 a
private theorem pairs9 : ∀ r : Fin 16, (9 : Fin 16) < r → ∀ p : Fin 3, pairCheck data 9 r p := by
  intro r
  fin_cases r <;> decide +kernel
private theorem infinities9 : ∀ r : Fin 16, (9 : Fin 16) < r → ∀ p : Fin 3, infinityCheck data 9 r p := by
  intro r
  fin_cases r <;> decide +kernel
private theorem degrees9 (m : Fin 3) (a : Fin 16) : degreeCheck data 9 m a := by
  fin_cases m <;> fin_cases a <;> decide +kernel
private theorem factor10_0 (a : Fin 16) : factorCheck data 10 0 a := by
  fin_cases a <;> decide +kernel
private theorem factor10_1 (a : Fin 16) : factorCheck data 10 1 a := by
  fin_cases a <;> decide +kernel
private theorem factor10_2 (a : Fin 16) : factorCheck data 10 2 a := by
  fin_cases a <;> decide +kernel
private theorem factors10 (m : Fin 3) (a : Fin 16) : factorCheck data 10 m a := by
  fin_cases m
  · exact factor10_0 a
  · exact factor10_1 a
  · exact factor10_2 a
private theorem pairs10 : ∀ r : Fin 16, (10 : Fin 16) < r → ∀ p : Fin 3, pairCheck data 10 r p := by
  intro r
  fin_cases r <;> decide +kernel
private theorem infinities10 : ∀ r : Fin 16, (10 : Fin 16) < r → ∀ p : Fin 3, infinityCheck data 10 r p := by
  intro r
  fin_cases r <;> decide +kernel
private theorem degrees10 (m : Fin 3) (a : Fin 16) : degreeCheck data 10 m a := by
  fin_cases m <;> fin_cases a <;> decide +kernel
private theorem factor11_0 (a : Fin 16) : factorCheck data 11 0 a := by
  fin_cases a <;> decide +kernel
private theorem factor11_1 (a : Fin 16) : factorCheck data 11 1 a := by
  fin_cases a <;> decide +kernel
private theorem factor11_2 (a : Fin 16) : factorCheck data 11 2 a := by
  fin_cases a <;> decide +kernel
private theorem factors11 (m : Fin 3) (a : Fin 16) : factorCheck data 11 m a := by
  fin_cases m
  · exact factor11_0 a
  · exact factor11_1 a
  · exact factor11_2 a
private theorem pairs11 : ∀ r : Fin 16, (11 : Fin 16) < r → ∀ p : Fin 3, pairCheck data 11 r p := by
  intro r
  fin_cases r <;> decide +kernel
private theorem infinities11 : ∀ r : Fin 16, (11 : Fin 16) < r → ∀ p : Fin 3, infinityCheck data 11 r p := by
  intro r
  fin_cases r <;> decide +kernel
private theorem degrees11 (m : Fin 3) (a : Fin 16) : degreeCheck data 11 m a := by
  fin_cases m <;> fin_cases a <;> decide +kernel
private theorem factor12_0 (a : Fin 16) : factorCheck data 12 0 a := by
  fin_cases a <;> decide +kernel
private theorem factor12_1 (a : Fin 16) : factorCheck data 12 1 a := by
  fin_cases a <;> decide +kernel
private theorem factor12_2 (a : Fin 16) : factorCheck data 12 2 a := by
  fin_cases a <;> decide +kernel
private theorem factors12 (m : Fin 3) (a : Fin 16) : factorCheck data 12 m a := by
  fin_cases m
  · exact factor12_0 a
  · exact factor12_1 a
  · exact factor12_2 a
private theorem pairs12 : ∀ r : Fin 16, (12 : Fin 16) < r → ∀ p : Fin 3, pairCheck data 12 r p := by
  intro r
  fin_cases r <;> decide +kernel
private theorem infinities12 : ∀ r : Fin 16, (12 : Fin 16) < r → ∀ p : Fin 3, infinityCheck data 12 r p := by
  intro r
  fin_cases r <;> decide +kernel
private theorem degrees12 (m : Fin 3) (a : Fin 16) : degreeCheck data 12 m a := by
  fin_cases m <;> fin_cases a <;> decide +kernel
private theorem factor13_0 (a : Fin 16) : factorCheck data 13 0 a := by
  fin_cases a <;> decide +kernel
private theorem factor13_1 (a : Fin 16) : factorCheck data 13 1 a := by
  fin_cases a <;> decide +kernel
private theorem factor13_2 (a : Fin 16) : factorCheck data 13 2 a := by
  fin_cases a <;> decide +kernel
private theorem factors13 (m : Fin 3) (a : Fin 16) : factorCheck data 13 m a := by
  fin_cases m
  · exact factor13_0 a
  · exact factor13_1 a
  · exact factor13_2 a
private theorem pairs13 : ∀ r : Fin 16, (13 : Fin 16) < r → ∀ p : Fin 3, pairCheck data 13 r p := by
  intro r
  fin_cases r <;> decide +kernel
private theorem infinities13 : ∀ r : Fin 16, (13 : Fin 16) < r → ∀ p : Fin 3, infinityCheck data 13 r p := by
  intro r
  fin_cases r <;> decide +kernel
private theorem degrees13 (m : Fin 3) (a : Fin 16) : degreeCheck data 13 m a := by
  fin_cases m <;> fin_cases a <;> decide +kernel
private theorem factor14_0 (a : Fin 16) : factorCheck data 14 0 a := by
  fin_cases a <;> decide +kernel
private theorem factor14_1 (a : Fin 16) : factorCheck data 14 1 a := by
  fin_cases a <;> decide +kernel
private theorem factor14_2 (a : Fin 16) : factorCheck data 14 2 a := by
  fin_cases a <;> decide +kernel
private theorem factors14 (m : Fin 3) (a : Fin 16) : factorCheck data 14 m a := by
  fin_cases m
  · exact factor14_0 a
  · exact factor14_1 a
  · exact factor14_2 a
private theorem pairs14 : ∀ r : Fin 16, (14 : Fin 16) < r → ∀ p : Fin 3, pairCheck data 14 r p := by
  intro r
  fin_cases r <;> decide +kernel
private theorem infinities14 : ∀ r : Fin 16, (14 : Fin 16) < r → ∀ p : Fin 3, infinityCheck data 14 r p := by
  intro r
  fin_cases r <;> decide +kernel
private theorem degrees14 (m : Fin 3) (a : Fin 16) : degreeCheck data 14 m a := by
  fin_cases m <;> fin_cases a <;> decide +kernel
private theorem factor15_0 (a : Fin 16) : factorCheck data 15 0 a := by
  fin_cases a <;> decide +kernel
private theorem factor15_1 (a : Fin 16) : factorCheck data 15 1 a := by
  fin_cases a <;> decide +kernel
private theorem factor15_2 (a : Fin 16) : factorCheck data 15 2 a := by
  fin_cases a <;> decide +kernel
private theorem factors15 (m : Fin 3) (a : Fin 16) : factorCheck data 15 m a := by
  fin_cases m
  · exact factor15_0 a
  · exact factor15_1 a
  · exact factor15_2 a
private theorem pairs15 : ∀ r : Fin 16, (15 : Fin 16) < r → ∀ p : Fin 3, pairCheck data 15 r p := by
  intro r
  fin_cases r <;> decide +kernel
private theorem infinities15 : ∀ r : Fin 16, (15 : Fin 16) < r → ∀ p : Fin 3, infinityCheck data 15 r p := by
  intro r
  fin_cases r <;> decide +kernel
private theorem degrees15 (m : Fin 3) (a : Fin 16) : degreeCheck data 15 m a := by
  fin_cases m <;> fin_cases a <;> decide +kernel

theorem certified : Certified data where
  factors s m a := by
    revert m a
    fin_cases s
    · exact factors0
    · exact factors1
    · exact factors2
    · exact factors3
    · exact factors4
    · exact factors5
    · exact factors6
    · exact factors7
    · exact factors8
    · exact factors9
    · exact factors10
    · exact factors11
    · exact factors12
    · exact factors13
    · exact factors14
    · exact factors15
  weights s := by fin_cases s <;> decide +kernel
  primitive s m := by fin_cases s <;> fin_cases m <;> decide +kernel
  pairs s r h p := by
    revert r h p
    fin_cases s
    · exact pairs0
    · exact pairs1
    · exact pairs2
    · exact pairs3
    · exact pairs4
    · exact pairs5
    · exact pairs6
    · exact pairs7
    · exact pairs8
    · exact pairs9
    · exact pairs10
    · exact pairs11
    · exact pairs12
    · exact pairs13
    · exact pairs14
    · exact pairs15
  bad := by decide +kernel
  degrees s m a := by
    revert m a
    fin_cases s
    · exact degrees0
    · exact degrees1
    · exact degrees2
    · exact degrees3
    · exact degrees4
    · exact degrees5
    · exact degrees6
    · exact degrees7
    · exact degrees8
    · exact degrees9
    · exact degrees10
    · exact degrees11
    · exact degrees12
    · exact degrees13
    · exact degrees14
    · exact degrees15
  qDegrees s := by fin_cases s <;> decide +kernel
  leading s m := by fin_cases s <;> fin_cases m <;> decide +kernel
  finiteDegree h s := by fin_cases s <;> decide +kernel
  infinitePole h := by
    have e : data.finiteInfinity = true := by decide +kernel
    rw [e] at h
    contradiction
  infinityPairs h s r hsr p := by
    revert r hsr p
    fin_cases s
    · exact infinities0
    · exact infinities1
    · exact infinities2
    · exact infinities3
    · exact infinities4
    · exact infinities5
    · exact infinities6
    · exact infinities7
    · exact infinities8
    · exact infinities9
    · exact infinities10
    · exact infinities11
    · exact infinities12
    · exact infinities13
    · exact infinities14
    · exact infinities15

end Brent.Paper2.Early.FamilyDegeneration.PrimitiveChart.Chart4
