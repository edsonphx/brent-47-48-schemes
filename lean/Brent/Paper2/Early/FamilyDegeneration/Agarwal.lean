import Brent.Paper2.Early.FamilyDegeneration.Coefficient
import Brent.Paper2.Early.RationalFamilies.LwhData
import Brent.Paper2.Early.RationalFamilies.Chart1Data

/-! Literal archived Agarwal original/replacement tables, extracted
from verification/scan-inputs.npz (blob 9544b6952936710bf113afbd3f52f2d3d64c10fb).
The metadata record states the original Zenodo archive and hash;
this file certifies the archived integer arrays, not independently
the authentication of the external archive. Input/input/output order
and each mode's recorded denominator are retained. -/
namespace Brent.Paper2.Early.FamilyDegeneration.Agarwal
open Brent.Paper2.Early.RationalFamilies
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

abbrev Table := Fin 48 → Fin 3 → Fin 16 → ℤ

private def table0Row0 : Fin 3 → Fin 16 → ℤ := ![![(-1),1,1,1,(-1),1,1,1,1,(-1),(-1),(-1),(-1),1,1,1],![0,0,0,0,0,0,0,0,8,0,0,0,8,0,0,0],![0,0,0,0,0,0,0,0,(-4),4,(-28),(-4),4,(-4),28,4]]
private def table0Row1 : Fin 3 → Fin 16 → ℤ := ![![(-1),0,0,0,1,0,0,0,1,0,0,0,(-1),0,0,0],![0,8,0,8,0,(-8),0,(-8),0,0,0,0,0,0,0,0],![(-1),0,0,(-8),1,0,0,8,0,0,0,0,0,0,0,0]]
private def table0Row2 : Fin 3 → Fin 16 → ℤ := ![![0,0,(-1),0,0,0,1,0,0,0,1,0,0,0,1,0],![0,8,0,0,0,0,0,0,0,8,0,0,0,0,0,0],![0,0,0,0,0,8,(-64),56,0,0,0,0,0,8,(-64),56]]
private def table0Row3 : Fin 3 → Fin 16 → ℤ := ![![0,0,(-1),(-1),0,0,(-1),(-1),0,0,1,(-1),0,0,1,(-1)],![0,0,0,0,0,0,0,0,0,16,2,0,16,0,(-2),0],![0,(-4),16,(-12),0,(-4),16,(-12),0,0,16,(-16),0,0,16,(-16)]]
private def table0Row4 : Fin 3 → Fin 16 → ℤ := ![![1,1,1,(-1),(-1),(-1),(-1),1,1,1,1,(-1),1,1,1,(-1)],![(-64),0,8,8,(-64),0,8,8,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,4]]
private def table0Row5 : Fin 3 → Fin 16 → ℤ := ![![1,1,(-1),1,(-1),(-1),1,(-1),(-1),(-1),1,(-1),1,1,(-1),1],![0,0,0,0,0,8,0,8,0,0,0,0,0,8,0,8],![0,0,0,0,4,(-4),32,0,0,0,0,0,(-4),4,(-32),0]]
private def table0Row6 : Fin 3 → Fin 16 → ℤ := ![![0,0,0,(-1),0,0,0,1,0,0,0,1,0,0,0,1],![0,0,0,0,0,8,0,0,0,0,0,0,0,(-8),0,0],![0,8,0,(-8),0,0,0,0,0,(-8),0,8,0,0,0,0]]
private def table0Row7 : Fin 3 → Fin 16 → ℤ := ![![1,1,1,(-1),(-1),(-1),(-1),1,1,1,1,(-1),(-1),(-1),(-1),1],![64,56,0,(-8),0,0,0,0,64,56,0,(-8),0,0,0,0],![0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,4]]
private def table0Row8 : Fin 3 → Fin 16 → ℤ := ![![0,0,(-1),(-1),0,0,1,1,(-1),1,0,0,(-1),1,0,0],![64,8,(-8),(-8),(-64),(-8),8,8,(-64),8,8,8,(-64),8,8,8],![2,(-2),12,2,(-2),2,(-12),(-2),2,(-2),16,2,2,(-2),16,2]]
private def table0Row9 : Fin 3 → Fin 16 → ℤ := ![![1,0,0,0,1,0,0,0,1,0,0,0,(-1),0,0,0],![(-56),8,8,8,0,0,0,0,56,(-8),(-8),(-8),0,0,0,0],![8,0,0,64,0,0,0,0,8,0,0,64,0,0,0,0]]
private def table0Row10 : Fin 3 → Fin 16 → ℤ := ![![(-1),(-1),(-1),1,1,1,1,(-1),1,1,1,(-1),(-1),(-1),(-1),1],![0,0,0,0,0,8,0,8,0,0,0,0,0,(-8),0,(-8)],![0,0,0,(-4),0,0,0,0,0,0,0,4,0,0,0,0]]
private def table0Row11 : Fin 3 → Fin 16 → ℤ := ![![0,1,0,1,(-1),0,1,0,0,1,0,1,(-1),0,1,0],![(-64),(-120),(-8),8,64,(-8),(-8),(-8),64,120,8,(-8),64,(-8),(-8),(-8)],![4,(-4),30,2,0,0,2,(-2),4,(-4),30,2,0,0,2,(-2)]]
private def table0Row12 : Fin 3 → Fin 16 → ℤ := ![![0,0,1,0,0,0,(-1),0,0,0,1,0,0,0,1,0],![64,0,(-8),(-8),0,0,0,0,(-64),0,8,8,0,0,0,0],![0,(-8),64,(-56),0,0,0,0,0,(-8),64,(-56),0,0,0,0]]
private def table0Row13 : Fin 3 → Fin 16 → ℤ := ![![0,0,1,0,0,0,1,0,0,0,(-1),0,0,0,(-1),0],![0,0,0,0,0,0,0,0,64,0,(-8),0,(-64),0,8,0],![0,1,(-8),7,0,1,(-8),7,0,0,0,0,0,0,0,0]]
private def table0Row14 : Fin 3 → Fin 16 → ℤ := ![![1,0,1,0,1,0,(-1),0,(-1),0,(-1),0,1,0,(-1),0],![0,8,0,0,0,0,0,0,(-8),0,0,0,0,0,0,0],![(-4),4,(-32),(-4),4,4,(-32),60,4,(-4),32,4,4,4,(-32),60]]
private def table0Row15 : Fin 3 → Fin 16 → ℤ := ![![1,1,(-1),1,(-1),(-1),1,(-1),1,1,(-1),1,(-1),(-1),1,(-1)],![64,56,0,(-8),0,0,0,0,(-64),(-56),0,8,0,0,0,0],![4,(-4),32,0,0,0,0,0,4,(-4),32,0,0,0,0,0]]
private def table0Row16 : Fin 3 → Fin 16 → ℤ := ![![1,1,0,0,1,1,0,0,(-1),1,0,0,(-1),1,0,0],![0,(-64),(-8),0,64,0,(-8),0,0,0,0,0,0,0,0,0],![0,0,(-4),4,0,0,(-4),4,1,0,4,4,1,0,4,4]]
private def table0Row17 : Fin 3 → Fin 16 → ℤ := ![![(-1),1,1,1,(-1),1,1,1,1,(-1),(-1),(-1),1,(-1),(-1),(-1)],![0,0,0,0,64,0,(-8),0,0,0,0,0,64,0,(-8),0],![0,0,0,0,4,(-4),28,4,0,0,0,0,(-4),4,(-28),(-4)]]
private def table0Row18 : Fin 3 → Fin 16 → ℤ := ![![0,1,0,1,(-1),0,1,0,0,(-1),0,(-1),1,0,(-1),0],![64,(-8),(-8),(-8),64,8,(-8),8,(-64),8,8,8,64,8,(-8),8],![0,0,(-2),2,(-4),4,(-30),(-2),0,0,2,(-2),4,(-4),30,2]]
private def table0Row19 : Fin 3 → Fin 16 → ℤ := ![![(-1),1,(-1),(-1),(-1),1,(-1),(-1),1,(-1),1,1,1,(-1),1,1],![0,0,0,0,(-64),0,8,0,0,0,0,0,64,0,(-8),0],![0,0,4,0,0,0,0,0,0,0,(-4),0,0,0,0,0]]
private def table0Row20 : Fin 3 → Fin 16 → ℤ := ![![0,0,1,0,0,0,(-1),0,0,0,(-1),0,0,0,1,0],![0,0,0,0,0,0,0,0,0,8,0,8,0,8,0,8],![0,0,0,0,0,0,0,0,0,(-1),8,(-7),0,1,(-8),7]]
private def table0Row21 : Fin 3 → Fin 16 → ℤ := ![![1,0,1,0,0,(-1),0,1,1,0,1,0,0,(-1),0,1],![64,120,8,(-8),(-64),8,8,8,64,120,8,(-8),64,(-8),(-8),(-8)],![0,0,2,(-2),0,0,(-2),(-2),0,0,2,(-2),0,0,(-2),(-2)]]
private def table0Row22 : Fin 3 → Fin 16 → ℤ := ![![0,0,0,1,0,0,0,(-1),0,0,0,1,0,0,0,1],![0,0,0,0,(-64),0,8,8,0,0,0,0,(-64),0,8,8],![0,0,0,0,0,8,0,(-8),0,0,0,0,0,(-8),0,8]]
private def table0Row23 : Fin 3 → Fin 16 → ℤ := ![![1,(-1),1,1,(-1),1,(-1),(-1),1,(-1),1,1,1,(-1),1,1],![64,0,(-8),(-8),(-64),0,8,8,0,0,0,0,0,0,0,0],![0,0,(-4),0,0,0,4,0,0,0,0,0,0,0,0,0]]
private def table0Row24 : Fin 3 → Fin 16 → ℤ := ![![1,1,0,0,(-1),(-1),0,0,0,0,1,(-1),0,0,1,(-1)],![64,8,(-8),(-8),64,8,(-8),(-8),(-64),8,8,8,64,(-8),(-8),(-8)],![(-2),2,(-16),(-2),2,(-2),16,2,(-2),2,(-16),2,(-2),2,(-16),2]]
private def table0Row25 : Fin 3 → Fin 16 → ℤ := ![![1,(-1),1,1,1,(-1),1,1,1,(-1),1,1,(-1),1,(-1),(-1)],![0,0,0,0,0,0,0,0,(-56),8,8,8,(-56),8,8,8],![0,0,0,0,0,0,0,0,0,0,4,0,0,0,(-4),0]]
private def table0Row26 : Fin 3 → Fin 16 → ℤ := ![![0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0],![0,8,1,0,0,8,1,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,8,0,64,0,8,0,64,0]]
private def table0Row27 : Fin 3 → Fin 16 → ℤ := ![![0,0,1,1,0,0,1,1,1,(-1),0,0,(-1),1,0,0],![64,(-8),(-8),(-8),(-64),8,8,8,(-48),8,8,8,(-48),8,8,8],![2,(-2),16,2,2,(-2),16,2,2,(-2),12,2,(-2),2,(-12),(-2)]]
private def table0Row28 : Fin 3 → Fin 16 → ℤ := ![![1,(-1),(-1),(-1),(-1),1,1,1,(-1),1,1,1,(-1),1,1,1],![0,(-8),0,0,0,8,0,0,0,0,0,0,0,0,0,0],![4,(-4),28,4,(-4),4,(-28),(-4),0,0,0,0,0,0,0,0]]
private def table0Row29 : Fin 3 → Fin 16 → ℤ := ![![0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1],![0,0,0,0,0,0,0,0,0,(-8),(-1),0,0,8,1,0],![0,8,0,(-8),0,8,0,(-8),0,0,0,0,0,0,0,0]]
private def table0Row30 : Fin 3 → Fin 16 → ℤ := ![![0,1,0,0,0,(-1),0,0,0,1,0,0,0,(-1),0,0],![8,7,0,(-1),(-8),(-7),0,1,0,0,0,0,0,0,0,0],![(-8),0,(-64),0,8,0,64,0,0,0,0,0,0,0,0,0]]
private def table0Row31 : Fin 3 → Fin 16 → ℤ := ![![1,0,1,0,0,(-1),0,1,(-1),0,(-1),0,0,1,0,(-1)],![64,(-8),(-8),(-8),64,8,(-8),8,64,(-8),(-8),(-8),(-64),(-8),8,(-8)],![0,0,(-2),(-2),0,0,2,(-2),0,0,2,2,0,0,(-2),2]]
private def table0Row32 : Fin 3 → Fin 16 → ℤ := ![![(-1),(-1),1,(-1),1,1,(-1),1,1,1,(-1),1,1,1,(-1),1],![0,(-8),0,0,0,(-8),0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,4,(-4),32,0,4,(-4),32,0]]
private def table0Row33 : Fin 3 → Fin 16 → ℤ := ![![0,0,(-1),(-1),0,0,1,1,0,0,1,(-1),0,0,(-1),1],![0,0,0,0,0,0,0,0,(-64),(-56),0,8,0,8,0,8],![0,0,4,(-4),0,0,(-4),4,0,(-1),4,(-3),0,1,(-4),3]]
private def table0Row34 : Fin 3 → Fin 16 → ℤ := ![![1,1,0,0,1,1,0,0,0,0,1,(-1),0,0,(-1),1],![(-64),8,8,8,(-64),8,8,8,48,(-8),(-8),(-8),(-48),8,8,8],![(-2),2,(-16),2,(-2),2,(-16),2,(-2),2,(-16),(-2),2,(-2),16,2]]
private def table0Row35 : Fin 3 → Fin 16 → ℤ := ![![1,(-1),1,1,1,(-1),1,1,1,(-1),1,1,1,(-1),1,1],![0,64,8,0,0,0,0,0,0,64,8,0,0,0,0,0],![0,0,0,0,0,0,4,0,0,0,0,0,0,0,4,0]]
private def table0Row36 : Fin 3 → Fin 16 → ℤ := ![![0,1,0,0,0,1,0,0,0,1,0,0,0,(-1),0,0],![0,0,0,0,(-56),8,8,8,0,0,0,0,(-56),8,8,8],![0,0,0,0,8,0,64,0,0,0,0,0,(-8),0,(-64),0]]
private def table0Row37 : Fin 3 → Fin 16 → ℤ := ![![0,1,0,1,0,1,0,(-1),0,1,0,1,0,(-1),0,1],![0,0,0,0,(-64),0,8,8,0,0,0,0,(-56),8,8,8],![4,(-4),32,4,(-4),(-4),(-32),4,4,(-4),32,4,4,4,32,(-4)]]
private def table0Row38 : Fin 3 → Fin 16 → ℤ := ![![0,1,0,0,0,1,0,0,0,(-1),0,0,0,1,0,0],![0,0,0,0,(-8),0,0,0,0,0,0,0,8,0,0,0],![(-8),0,(-64),0,0,0,0,0,8,0,64,0,0,0,0,0]]
private def table0Row39 : Fin 3 → Fin 16 → ℤ := ![![(-1),(-1),0,0,1,1,0,0,1,(-1),0,0,(-1),1,0,0],![64,56,0,(-8),0,8,0,8,0,0,0,0,0,0,0,0],![(-1),0,(-4),(-4),1,0,4,4,0,0,4,(-4),0,0,(-4),4]]
private def table0Row40 : Fin 3 → Fin 16 → ℤ := ![![(-1),1,1,1,(-1),1,1,1,(-1),1,1,1,(-1),1,1,1],![0,64,8,0,0,0,0,0,0,(-64),(-8),0,0,0,0,0],![4,(-4),28,4,0,0,0,0,4,(-4),28,4,0,0,0,0]]
private def table0Row41 : Fin 3 → Fin 16 → ℤ := ![![0,0,0,1,0,0,0,(-1),0,0,0,1,0,0,0,(-1)],![0,0,0,0,0,0,0,0,8,7,0,(-1),8,7,0,(-1)],![0,0,0,0,0,0,0,0,0,8,0,(-8),0,(-8),0,8]]
private def table0Row42 : Fin 3 → Fin 16 → ℤ := ![![1,0,0,0,1,0,0,0,(-1),0,0,0,1,0,0,0],![8,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0],![0,0,0,0,8,0,0,64,0,0,0,0,8,0,0,64]]
private def table0Row43 : Fin 3 → Fin 16 → ℤ := ![![1,0,1,0,1,0,(-1),0,1,0,1,0,(-1),0,1,0],![64,0,(-8),(-8),0,0,0,0,(-56),8,8,8,0,0,0,0],![4,4,(-32),60,(-4),4,(-32),(-4),4,4,(-32),60,4,(-4),32,4]]
private def table0Row44 : Fin 3 → Fin 16 → ℤ := ![![1,1,(-1),1,1,1,(-1),1,(-1),(-1),1,(-1),1,1,(-1),1],![0,0,0,0,0,0,0,0,(-8),0,0,0,8,0,0,0],![4,(-4),32,0,4,(-4),32,0,0,0,0,0,0,0,0,0]]
private def table0Row45 : Fin 3 → Fin 16 → ℤ := ![![1,1,1,(-1),1,1,1,(-1),1,1,1,(-1),(-1),(-1),(-1),1],![0,0,0,0,0,0,0,0,(-56),8,8,8,56,(-8),(-8),(-8)],![0,0,0,4,0,0,0,4,0,0,0,0,0,0,0,0]]
private def table0Row46 : Fin 3 → Fin 16 → ℤ := ![![(-1),0,0,0,(-1),0,0,0,1,0,0,0,1,0,0,0],![8,0,(-1),0,8,0,(-1),0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,8,0,0,64,8,0,0,64]]
private def table0Row47 : Fin 3 → Fin 16 → ℤ := ![![0,(-1),0,(-1),0,(-1),0,1,0,1,0,1,0,(-1),0,1],![0,0,0,0,0,8,0,0,0,0,0,0,8,0,0,0],![(-4),(-4),(-32),4,4,(-4),32,4,4,4,32,(-4),4,(-4),32,4]]
def table0 : Table := ![table0Row0,table0Row1,table0Row2,table0Row3,table0Row4,table0Row5,table0Row6,table0Row7,table0Row8,table0Row9,table0Row10,table0Row11,table0Row12,table0Row13,table0Row14,table0Row15,table0Row16,table0Row17,table0Row18,table0Row19,table0Row20,table0Row21,table0Row22,table0Row23,table0Row24,table0Row25,table0Row26,table0Row27,table0Row28,table0Row29,table0Row30,table0Row31,table0Row32,table0Row33,table0Row34,table0Row35,table0Row36,table0Row37,table0Row38,table0Row39,table0Row40,table0Row41,table0Row42,table0Row43,table0Row44,table0Row45,table0Row46,table0Row47]

private def table1Row0 : Fin 3 → Fin 16 → ℤ := ![![(-4),4,4,4,(-4),4,4,4,4,(-4),(-4),(-4),(-4),4,4,4],![0,0,0,0,0,0,0,0,8,0,0,0,8,0,0,0],![0,0,0,0,0,0,0,0,(-8),8,(-56),(-8),8,(-8),56,8]]
private def table1Row1 : Fin 3 → Fin 16 → ℤ := ![![(-4),0,0,0,4,0,0,0,4,0,0,0,(-4),0,0,0],![0,8,0,8,0,(-8),0,(-8),0,0,0,0,0,0,0,0],![(-2),0,0,(-16),2,0,0,16,0,0,0,0,0,0,0,0]]
private def table1Row2 : Fin 3 → Fin 16 → ℤ := ![![0,0,(-4),0,0,0,4,0,0,0,4,0,0,0,4,0],![0,8,0,0,0,0,0,0,0,8,0,0,0,0,0,0],![0,0,0,0,0,16,(-128),112,0,0,0,0,0,16,(-128),112]]
private def table1Row3 : Fin 3 → Fin 16 → ℤ := ![![4,4,4,(-4),(-4),(-4),(-4),4,4,4,4,(-4),4,4,4,(-4)],![(-64),0,8,8,(-64),0,8,8,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,8]]
private def table1Row4 : Fin 3 → Fin 16 → ℤ := ![![4,4,(-4),4,(-4),(-4),4,(-4),(-4),(-4),4,(-4),4,4,(-4),4],![0,0,0,0,0,8,0,8,0,0,0,0,0,8,0,8],![0,0,0,0,8,(-8),64,0,0,0,0,0,(-8),8,(-64),0]]
private def table1Row5 : Fin 3 → Fin 16 → ℤ := ![![0,0,0,(-4),0,0,0,4,0,0,0,4,0,0,0,4],![0,0,0,0,0,8,0,0,0,0,0,0,0,(-8),0,0],![0,16,0,(-16),0,0,0,0,0,(-16),0,16,0,0,0,0]]
private def table1Row6 : Fin 3 → Fin 16 → ℤ := ![![4,4,4,(-4),(-4),(-4),(-4),4,4,4,4,(-4),(-4),(-4),(-4),4],![64,56,0,(-8),0,0,0,0,64,56,0,(-8),0,0,0,0],![0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,8]]
private def table1Row7 : Fin 3 → Fin 16 → ℤ := ![![4,0,0,0,4,0,0,0,4,0,0,0,(-4),0,0,0],![(-56),8,8,8,0,0,0,0,56,(-8),(-8),(-8),0,0,0,0],![16,0,0,128,0,0,0,0,16,0,0,128,0,0,0,0]]
private def table1Row8 : Fin 3 → Fin 16 → ℤ := ![![(-4),(-4),(-4),4,4,4,4,(-4),4,4,4,(-4),(-4),(-4),(-4),4],![0,0,0,0,0,8,0,8,0,0,0,0,0,(-8),0,(-8)],![0,0,0,(-8),0,0,0,0,0,0,0,8,0,0,0,0]]
private def table1Row9 : Fin 3 → Fin 16 → ℤ := ![![0,0,4,0,0,0,(-4),0,0,0,4,0,0,0,4,0],![64,0,(-8),(-8),0,0,0,0,(-64),0,8,8,0,0,0,0],![0,(-16),128,(-112),0,0,0,0,0,(-16),128,(-112),0,0,0,0]]
private def table1Row10 : Fin 3 → Fin 16 → ℤ := ![![0,0,4,0,0,0,4,0,0,0,(-4),0,0,0,(-4),0],![0,0,0,0,0,0,0,0,64,0,(-8),0,(-64),0,8,0],![0,2,(-16),14,0,2,(-16),14,0,0,0,0,0,0,0,0]]
private def table1Row11 : Fin 3 → Fin 16 → ℤ := ![![4,0,4,0,4,0,(-4),0,(-4),0,(-4),0,4,0,(-4),0],![0,8,0,0,0,0,0,0,(-8),0,0,0,0,0,0,0],![(-8),8,(-64),(-8),8,8,(-64),120,8,(-8),64,8,8,8,(-64),120]]
private def table1Row12 : Fin 3 → Fin 16 → ℤ := ![![4,4,(-4),4,(-4),(-4),4,(-4),4,4,(-4),4,(-4),(-4),4,(-4)],![64,56,0,(-8),0,0,0,0,(-64),(-56),0,8,0,0,0,0],![8,(-8),64,0,0,0,0,0,8,(-8),64,0,0,0,0,0]]
private def table1Row13 : Fin 3 → Fin 16 → ℤ := ![![(-4),4,4,4,(-4),4,4,4,4,(-4),(-4),(-4),4,(-4),(-4),(-4)],![0,0,0,0,64,0,(-8),0,0,0,0,0,64,0,(-8),0],![0,0,0,0,8,(-8),56,8,0,0,0,0,(-8),8,(-56),(-8)]]
private def table1Row14 : Fin 3 → Fin 16 → ℤ := ![![(-4),4,(-4),(-4),(-4),4,(-4),(-4),4,(-4),4,4,4,(-4),4,4],![0,0,0,0,(-64),0,8,0,0,0,0,0,64,0,(-8),0],![0,0,8,0,0,0,0,0,0,0,(-8),0,0,0,0,0]]
private def table1Row15 : Fin 3 → Fin 16 → ℤ := ![![0,0,4,0,0,0,(-4),0,0,0,(-4),0,0,0,4,0],![0,0,0,0,0,0,0,0,0,8,0,8,0,8,0,8],![0,0,0,0,0,0,0,0,0,(-2),16,(-14),0,2,(-16),14]]
private def table1Row16 : Fin 3 → Fin 16 → ℤ := ![![0,0,0,4,0,0,0,(-4),0,0,0,4,0,0,0,4],![0,0,0,0,(-64),0,8,8,0,0,0,0,(-64),0,8,8],![0,0,0,0,0,16,0,(-16),0,0,0,0,0,(-16),0,16]]
private def table1Row17 : Fin 3 → Fin 16 → ℤ := ![![4,(-4),4,4,(-4),4,(-4),(-4),4,(-4),4,4,4,(-4),4,4],![64,0,(-8),(-8),(-64),0,8,8,0,0,0,0,0,0,0,0],![0,0,(-8),0,0,0,8,0,0,0,0,0,0,0,0,0]]
private def table1Row18 : Fin 3 → Fin 16 → ℤ := ![![4,(-4),4,4,4,(-4),4,4,4,(-4),4,4,(-4),4,(-4),(-4)],![0,0,0,0,0,0,0,0,(-56),8,8,8,(-56),8,8,8],![0,0,0,0,0,0,0,0,0,0,8,0,0,0,(-8),0]]
private def table1Row19 : Fin 3 → Fin 16 → ℤ := ![![0,4,0,0,0,4,0,0,0,4,0,0,0,4,0,0],![0,8,1,0,0,8,1,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,16,0,128,0,16,0,128,0]]
private def table1Row20 : Fin 3 → Fin 16 → ℤ := ![![4,(-4),(-4),(-4),(-4),4,4,4,(-4),4,4,4,(-4),4,4,4],![0,(-8),0,0,0,8,0,0,0,0,0,0,0,0,0,0],![8,(-8),56,8,(-8),8,(-56),(-8),0,0,0,0,0,0,0,0]]
private def table1Row21 : Fin 3 → Fin 16 → ℤ := ![![0,0,0,4,0,0,0,4,0,0,0,4,0,0,0,4],![0,0,0,0,0,0,0,0,0,(-8),(-1),0,0,8,1,0],![0,16,0,(-16),0,16,0,(-16),0,0,0,0,0,0,0,0]]
private def table1Row22 : Fin 3 → Fin 16 → ℤ := ![![0,4,0,0,0,(-4),0,0,0,4,0,0,0,(-4),0,0],![8,7,0,(-1),(-8),(-7),0,1,0,0,0,0,0,0,0,0],![(-16),0,(-128),0,16,0,128,0,0,0,0,0,0,0,0,0]]
private def table1Row23 : Fin 3 → Fin 16 → ℤ := ![![(-4),(-4),4,(-4),4,4,(-4),4,4,4,(-4),4,4,4,(-4),4],![0,(-8),0,0,0,(-8),0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,8,(-8),64,0,8,(-8),64,0]]
private def table1Row24 : Fin 3 → Fin 16 → ℤ := ![![4,(-4),4,4,4,(-4),4,4,4,(-4),4,4,4,(-4),4,4],![0,64,8,0,0,0,0,0,0,64,8,0,0,0,0,0],![0,0,0,0,0,0,8,0,0,0,0,0,0,0,8,0]]
private def table1Row25 : Fin 3 → Fin 16 → ℤ := ![![0,4,0,0,0,4,0,0,0,4,0,0,0,(-4),0,0],![0,0,0,0,(-56),8,8,8,0,0,0,0,(-56),8,8,8],![0,0,0,0,16,0,128,0,0,0,0,0,(-16),0,(-128),0]]
private def table1Row26 : Fin 3 → Fin 16 → ℤ := ![![0,4,0,4,0,4,0,(-4),0,4,0,4,0,(-4),0,4],![0,0,0,0,(-64),0,8,8,0,0,0,0,(-56),8,8,8],![8,(-8),64,8,(-8),(-8),(-64),8,8,(-8),64,8,8,8,64,(-8)]]
private def table1Row27 : Fin 3 → Fin 16 → ℤ := ![![0,4,0,0,0,4,0,0,0,(-4),0,0,0,4,0,0],![0,0,0,0,(-8),0,0,0,0,0,0,0,8,0,0,0],![(-16),0,(-128),0,0,0,0,0,16,0,128,0,0,0,0,0]]
private def table1Row28 : Fin 3 → Fin 16 → ℤ := ![![(-4),4,4,4,(-4),4,4,4,(-4),4,4,4,(-4),4,4,4],![0,64,8,0,0,0,0,0,0,(-64),(-8),0,0,0,0,0],![8,(-8),56,8,0,0,0,0,8,(-8),56,8,0,0,0,0]]
private def table1Row29 : Fin 3 → Fin 16 → ℤ := ![![0,0,0,4,0,0,0,(-4),0,0,0,4,0,0,0,(-4)],![0,0,0,0,0,0,0,0,8,7,0,(-1),8,7,0,(-1)],![0,0,0,0,0,0,0,0,0,16,0,(-16),0,(-16),0,16]]
private def table1Row30 : Fin 3 → Fin 16 → ℤ := ![![4,0,0,0,4,0,0,0,(-4),0,0,0,4,0,0,0],![8,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0],![0,0,0,0,16,0,0,128,0,0,0,0,16,0,0,128]]
private def table1Row31 : Fin 3 → Fin 16 → ℤ := ![![4,0,4,0,4,0,(-4),0,4,0,4,0,(-4),0,4,0],![64,0,(-8),(-8),0,0,0,0,(-56),8,8,8,0,0,0,0],![8,8,(-64),120,(-8),8,(-64),(-8),8,8,(-64),120,8,(-8),64,8]]
private def table1Row32 : Fin 3 → Fin 16 → ℤ := ![![4,4,(-4),4,4,4,(-4),4,(-4),(-4),4,(-4),4,4,(-4),4],![0,0,0,0,0,0,0,0,(-8),0,0,0,8,0,0,0],![8,(-8),64,0,8,(-8),64,0,0,0,0,0,0,0,0,0]]
private def table1Row33 : Fin 3 → Fin 16 → ℤ := ![![4,4,4,(-4),4,4,4,(-4),4,4,4,(-4),(-4),(-4),(-4),4],![0,0,0,0,0,0,0,0,(-56),8,8,8,56,(-8),(-8),(-8)],![0,0,0,8,0,0,0,8,0,0,0,0,0,0,0,0]]
private def table1Row34 : Fin 3 → Fin 16 → ℤ := ![![(-4),0,0,0,(-4),0,0,0,4,0,0,0,4,0,0,0],![8,0,(-1),0,8,0,(-1),0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,16,0,0,128,16,0,0,128]]
private def table1Row35 : Fin 3 → Fin 16 → ℤ := ![![0,(-4),0,(-4),0,(-4),0,4,0,4,0,4,0,(-4),0,4],![0,0,0,0,0,8,0,0,0,0,0,0,8,0,0,0],![(-8),(-8),(-64),8,8,(-8),64,8,8,8,64,(-8),8,(-8),64,8]]
private def table1Row36 : Fin 3 → Fin 16 → ℤ := ![![0,0,(-4),(-4),0,0,4,4,(-4),4,0,0,(-4),4,0,0],![64,8,(-8),(-8),(-64),(-8),8,8,(-256),(-160),8,32,(-64),32,8,32],![4,(-4),24,4,(-4),4,(-24),(-4),4,(-4),32,4,4,(-4),32,4]]
private def table1Row37 : Fin 3 → Fin 16 → ℤ := ![![4,4,0,0,(-4),(-4),0,0,0,0,4,(-4),0,0,4,(-4)],![64,8,(-8),(-8),64,8,(-8),(-8),(-64),(-40),2,8,16,(-8),(-2),(-8)],![(-4),4,(-32),(-4),4,(-4),32,4,(-4),4,(-32),4,(-4),4,(-32),4]]
private def table1Row38 : Fin 3 → Fin 16 → ℤ := ![![0,0,4,4,0,0,4,4,4,(-4),0,0,(-4),4,0,0],![16,(-50),(-8),(-2),(-64),2,8,2,(-48),8,8,8,(-48),8,8,8],![4,(-4),32,4,4,(-4),32,4,4,(-4),24,4,(-4),4,(-24),(-4)]]
private def table1Row39 : Fin 3 → Fin 16 → ℤ := ![![4,4,0,0,4,4,0,0,0,0,4,(-4),0,0,(-4),4],![(-64),200,32,8,(-256),8,32,8,48,(-8),(-8),(-8),(-48),8,8,8],![(-4),4,(-32),4,(-4),4,(-32),4,(-4),4,(-32),(-4),4,(-4),32,4]]
private def table1Row40 : Fin 3 → Fin 16 → ℤ := ![![(-1),3,(-1),3,(-3),1,3,(-1),(-2),6,(-2),6,(-6),2,6,(-2)],![(-64),(-184),(-16),8,128,(-8),(-16),(-8),128,176,8,(-16),64,(-16),(-8),(-16)],![6,(-6),44,2,0,0,4,(-4),6,(-6),46,4,0,0,2,(-2)]]
private def table1Row41 : Fin 3 → Fin 16 → ℤ := ![![(-1),3,(-1),3,(-3),1,3,(-1),2,(-6),2,(-6),6,(-2),(-6),2],![64,(-72),(-16),(-8),128,8,(-16),8,(-128),(-48),8,16,64,16,(-8),16],![0,0,(-4),4,(-6),6,(-44),(-2),0,0,2,(-2),6,(-6),46,4]]
private def table1Row42 : Fin 3 → Fin 16 → ℤ := ![![3,(-1),3,(-1),1,(-3),(-1),3,6,(-2),6,(-2),2,(-6),(-2),6],![64,184,16,(-8),(-128),8,16,8,128,176,8,(-16),64,(-16),(-8),(-16)],![0,0,4,(-4),2,(-2),12,(-2),0,0,2,(-2),(-2),2,(-18),(-4)]]
private def table1Row43 : Fin 3 → Fin 16 → ℤ := ![![3,(-1),3,(-1),1,(-3),(-1),3,(-6),2,(-6),2,(-2),6,2,(-6)],![64,(-72),(-16),(-8),128,8,(-16),8,128,48,(-8),(-16),(-64),(-16),8,(-16)],![2,(-2),12,(-2),0,0,4,(-4),2,(-2),18,4,0,0,(-2),2]]
private def table1Row44 : Fin 3 → Fin 16 → ℤ := ![![0,0,(-4),(-4),0,0,(-4),(-4),0,0,4,(-4),0,0,4,(-4)],![0,0,0,0,0,0,0,0,0,16,2,0,16,0,(-2),0],![(-12),4,(-64),(-36),12,(-20),128,(-12),(-12),12,(-64),(-20),(-12),12,(-64),(-20)]]
private def table1Row45 : Fin 3 → Fin 16 → ℤ := ![![4,4,0,0,4,4,0,0,(-4),4,0,0,(-4),4,0,0],![0,(-64),(-8),0,64,0,(-8),0,0,0,0,0,0,0,0,0],![(-12),12,(-104),20,(-12),12,(-104),20,(-10),12,(-88),(-4),14,(-12),104,20]]
private def table1Row46 : Fin 3 → Fin 16 → ℤ := ![![0,0,(-4),(-4),0,0,4,4,0,0,4,(-4),0,0,(-4),4],![0,0,0,0,0,0,0,0,(-64),(-56),0,8,0,8,0,8],![(-12),12,(-64),(-20),12,(-12),64,20,(-12),10,(-88),(-18),(-12),14,(-104),(-6)]]
private def table1Row47 : Fin 3 → Fin 16 → ℤ := ![![(-4),(-4),0,0,4,4,0,0,4,(-4),0,0,(-4),4,0,0],![64,56,0,(-8),0,8,0,8,0,0,0,0,0,0,0,0],![1,(-3),16,(-5),5,(-3),32,11,3,(-3),26,(-5),(-3),3,(-26),5]]
def table1 : Table := ![table1Row0,table1Row1,table1Row2,table1Row3,table1Row4,table1Row5,table1Row6,table1Row7,table1Row8,table1Row9,table1Row10,table1Row11,table1Row12,table1Row13,table1Row14,table1Row15,table1Row16,table1Row17,table1Row18,table1Row19,table1Row20,table1Row21,table1Row22,table1Row23,table1Row24,table1Row25,table1Row26,table1Row27,table1Row28,table1Row29,table1Row30,table1Row31,table1Row32,table1Row33,table1Row34,table1Row35,table1Row36,table1Row37,table1Row38,table1Row39,table1Row40,table1Row41,table1Row42,table1Row43,table1Row44,table1Row45,table1Row46,table1Row47]


def table (c : Fin 3) : Table := if c = 0 then table0 else table1

def den (c : Fin 3) (m : Fin 3) : ℚ :=
  if c = 0 then (![1,8,16] : Fin 3 → ℚ) m else (![4,8,32] : Fin 3 → ℚ) m

def tableCoord (c : Fin 3) (s : Fin 48) (m : Fin 3) (a : Entry) : ℚ :=
  (table c s m ⟨a.1.val*4+a.2.val, by omega⟩ : ℚ) / den c m

def family (c : Fin 3) : Family :=
  if c = 0 then Brent.Paper2.Early.RationalFamilies.Lwh.family else Brent.Paper2.Early.RationalFamilies.Chart1.family

def parameter (c : Fin 3) : ℚ :=
  if c = 0 then 2 else if c = 1 then -1/2 else -3/2

def chartCoord (c : Fin 3) (s : Fin 48) (m : Fin 3) (a : Entry) : ℚ :=
  eval (parameter c) (factor (family c) m a s) / eval (parameter c) (family c).den

private def perm0 : Fin 48 → Fin 48 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47]
private def inv0 : Fin 48 → Fin 48 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47]
private def weight0Row0 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row1 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row2 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row3 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row4 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row5 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row6 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row7 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row8 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row9 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row10 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row11 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row12 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row13 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row14 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row15 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row16 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row17 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row18 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row19 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row20 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row21 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row22 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row23 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row24 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row25 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row26 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row27 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row28 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row29 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row30 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row31 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row32 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row33 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row34 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row35 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row36 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row37 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row38 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row39 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row40 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row41 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row42 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row43 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row44 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row45 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row46 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight0Row47 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weights0 : Fin 48 → Fin 3 → ℚ := ![weight0Row0,weight0Row1,weight0Row2,weight0Row3,weight0Row4,weight0Row5,weight0Row6,weight0Row7,weight0Row8,weight0Row9,weight0Row10,weight0Row11,weight0Row12,weight0Row13,weight0Row14,weight0Row15,weight0Row16,weight0Row17,weight0Row18,weight0Row19,weight0Row20,weight0Row21,weight0Row22,weight0Row23,weight0Row24,weight0Row25,weight0Row26,weight0Row27,weight0Row28,weight0Row29,weight0Row30,weight0Row31,weight0Row32,weight0Row33,weight0Row34,weight0Row35,weight0Row36,weight0Row37,weight0Row38,weight0Row39,weight0Row40,weight0Row41,weight0Row42,weight0Row43,weight0Row44,weight0Row45,weight0Row46,weight0Row47]

private def perm1 : Fin 48 → Fin 48 := ![0,1,2,44,3,4,5,6,36,7,8,40,9,10,11,12,45,13,41,14,15,42,16,17,37,18,19,38,20,21,22,43,23,46,39,24,25,26,27,47,28,29,30,31,32,33,34,35]
private def inv1 : Fin 48 → Fin 48 := ![0,1,2,4,5,6,7,9,10,12,13,14,15,17,19,20,22,23,25,26,28,29,30,32,35,36,37,38,40,41,42,43,44,45,46,47,8,24,27,34,11,18,21,31,3,16,33,39]
private def weight1Row0 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row1 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row2 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row3 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row4 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row5 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row6 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row7 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row8 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row9 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row10 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row11 : Fin 3 → ℚ := ![(4 / 3 : ℚ),(1 / 1 : ℚ),(3 / 4 : ℚ)]
private def weight1Row12 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row13 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row14 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row15 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row16 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row17 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row18 : Fin 3 → ℚ := ![(4 / 3 : ℚ),(1 / 1 : ℚ),(3 / 4 : ℚ)]
private def weight1Row19 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row20 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row21 : Fin 3 → ℚ := ![(4 / 3 : ℚ),(1 / 1 : ℚ),(3 / 4 : ℚ)]
private def weight1Row22 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row23 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row24 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row25 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row26 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row27 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(4 / 1 : ℚ),(1 / 4 : ℚ)]
private def weight1Row28 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row29 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row30 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row31 : Fin 3 → ℚ := ![(4 / 3 : ℚ),(1 / 1 : ℚ),(3 / 4 : ℚ)]
private def weight1Row32 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row33 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row34 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row35 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row36 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row37 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row38 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row39 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row40 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row41 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row42 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row43 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row44 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row45 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row46 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight1Row47 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weights1 : Fin 48 → Fin 3 → ℚ := ![weight1Row0,weight1Row1,weight1Row2,weight1Row3,weight1Row4,weight1Row5,weight1Row6,weight1Row7,weight1Row8,weight1Row9,weight1Row10,weight1Row11,weight1Row12,weight1Row13,weight1Row14,weight1Row15,weight1Row16,weight1Row17,weight1Row18,weight1Row19,weight1Row20,weight1Row21,weight1Row22,weight1Row23,weight1Row24,weight1Row25,weight1Row26,weight1Row27,weight1Row28,weight1Row29,weight1Row30,weight1Row31,weight1Row32,weight1Row33,weight1Row34,weight1Row35,weight1Row36,weight1Row37,weight1Row38,weight1Row39,weight1Row40,weight1Row41,weight1Row42,weight1Row43,weight1Row44,weight1Row45,weight1Row46,weight1Row47]

private def perm2 : Fin 48 → Fin 48 := ![0,1,2,44,3,4,5,6,36,7,8,43,9,10,11,12,45,13,42,14,15,41,16,17,37,18,19,38,20,21,22,40,23,46,39,24,25,26,27,47,28,29,30,31,32,33,34,35]
private def inv2 : Fin 48 → Fin 48 := ![0,1,2,4,5,6,7,9,10,12,13,14,15,17,19,20,22,23,25,26,28,29,30,32,35,36,37,38,40,41,42,43,44,45,46,47,8,24,27,34,31,21,18,11,3,16,33,39]
private def weight2Row0 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row1 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row2 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row3 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row4 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row5 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row6 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row7 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row8 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row9 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row10 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row11 : Fin 3 → ℚ := ![((-4) / 1 : ℚ),((-1) / 1 : ℚ),(1 / 4 : ℚ)]
private def weight2Row12 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row13 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row14 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row15 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row16 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row17 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row18 : Fin 3 → ℚ := ![((-4) / 1 : ℚ),(1 / 1 : ℚ),((-1) / 4 : ℚ)]
private def weight2Row19 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row20 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row21 : Fin 3 → ℚ := ![((-4) / 1 : ℚ),(1 / 1 : ℚ),((-1) / 4 : ℚ)]
private def weight2Row22 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row23 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row24 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row25 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row26 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row27 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(4 / 1 : ℚ),(1 / 4 : ℚ)]
private def weight2Row28 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row29 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row30 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row31 : Fin 3 → ℚ := ![((-4) / 1 : ℚ),((-1) / 1 : ℚ),(1 / 4 : ℚ)]
private def weight2Row32 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row33 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row34 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row35 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row36 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row37 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row38 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row39 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row40 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row41 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row42 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row43 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row44 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row45 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row46 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weight2Row47 : Fin 3 → ℚ := ![(1 / 1 : ℚ),(1 / 1 : ℚ),(1 / 1 : ℚ)]
private def weights2 : Fin 48 → Fin 3 → ℚ := ![weight2Row0,weight2Row1,weight2Row2,weight2Row3,weight2Row4,weight2Row5,weight2Row6,weight2Row7,weight2Row8,weight2Row9,weight2Row10,weight2Row11,weight2Row12,weight2Row13,weight2Row14,weight2Row15,weight2Row16,weight2Row17,weight2Row18,weight2Row19,weight2Row20,weight2Row21,weight2Row22,weight2Row23,weight2Row24,weight2Row25,weight2Row26,weight2Row27,weight2Row28,weight2Row29,weight2Row30,weight2Row31,weight2Row32,weight2Row33,weight2Row34,weight2Row35,weight2Row36,weight2Row37,weight2Row38,weight2Row39,weight2Row40,weight2Row41,weight2Row42,weight2Row43,weight2Row44,weight2Row45,weight2Row46,weight2Row47]


def perm (c : Fin 3) : Fin 48 → Fin 48 := (![perm0,perm1,perm2] : Fin 3 → _) c
def inv (c : Fin 3) : Fin 48 → Fin 48 := (![inv0,inv1,inv2] : Fin 3 → _) c
def weight (c : Fin 3) : Fin 48 → Fin 3 → ℚ := (![weights0,weights1,weights2] : Fin 3 → _) c

theorem perm_inv (c : Fin 3) (s : Fin 48) : inv c (perm c s) = s := by
  fin_cases c <;> fin_cases s <;> decide +kernel

theorem inv_perm (c : Fin 3) (s : Fin 48) : perm c (inv c s) = s := by
  fin_cases c <;> fin_cases s <;> decide +kernel

def termPermutation (c : Fin 3) : Fin 48 ≃ Fin 48 where
  toFun := perm c
  invFun := inv c
  left_inv := perm_inv c
  right_inv := inv_perm c

theorem weights_product (c : Fin 3) (s : Fin 48) :
    weight c s 0 * weight c s 1 * weight c s 2 = 1 := by
  fin_cases c <;> fin_cases s <;> decide +kernel

theorem denominator_nonzero (c : Fin 3) : eval (parameter c) (family c).den ≠ 0 := by
  fin_cases c <;> decide +kernel

def Match (c : Fin 3) (s : Fin 48) (m : Fin 3) (a : Entry) : Prop :=
  chartCoord c s m a = weight c s m * tableCoord c (perm c s) m a

instance (c : Fin 3) (s : Fin 48) (m : Fin 3) (a : Entry) : Decidable (Match c s m a) := by
  unfold Match
  infer_instance

private theorem match_0_0_0 (a : Entry) : Match 0 0 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_1 (a : Entry) : Match 0 1 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_2 (a : Entry) : Match 0 2 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_3 (a : Entry) : Match 0 3 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_4 (a : Entry) : Match 0 4 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_5 (a : Entry) : Match 0 5 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_6 (a : Entry) : Match 0 6 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_7 (a : Entry) : Match 0 7 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_8 (a : Entry) : Match 0 8 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_9 (a : Entry) : Match 0 9 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_10 (a : Entry) : Match 0 10 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_11 (a : Entry) : Match 0 11 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_12 (a : Entry) : Match 0 12 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_13 (a : Entry) : Match 0 13 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_14 (a : Entry) : Match 0 14 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_15 (a : Entry) : Match 0 15 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_16 (a : Entry) : Match 0 16 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_17 (a : Entry) : Match 0 17 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_18 (a : Entry) : Match 0 18 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_19 (a : Entry) : Match 0 19 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_20 (a : Entry) : Match 0 20 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_21 (a : Entry) : Match 0 21 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_22 (a : Entry) : Match 0 22 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_23 (a : Entry) : Match 0 23 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_24 (a : Entry) : Match 0 24 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_25 (a : Entry) : Match 0 25 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_26 (a : Entry) : Match 0 26 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_27 (a : Entry) : Match 0 27 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_28 (a : Entry) : Match 0 28 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_29 (a : Entry) : Match 0 29 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_30 (a : Entry) : Match 0 30 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_31 (a : Entry) : Match 0 31 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_32 (a : Entry) : Match 0 32 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_33 (a : Entry) : Match 0 33 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_34 (a : Entry) : Match 0 34 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_35 (a : Entry) : Match 0 35 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_36 (a : Entry) : Match 0 36 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_37 (a : Entry) : Match 0 37 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_38 (a : Entry) : Match 0 38 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_39 (a : Entry) : Match 0 39 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_40 (a : Entry) : Match 0 40 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_41 (a : Entry) : Match 0 41 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_42 (a : Entry) : Match 0 42 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_43 (a : Entry) : Match 0 43 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_44 (a : Entry) : Match 0 44 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_45 (a : Entry) : Match 0 45 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_46 (a : Entry) : Match 0 46 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_0_47 (a : Entry) : Match 0 47 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_0 (a : Entry) : Match 0 0 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_1 (a : Entry) : Match 0 1 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_2 (a : Entry) : Match 0 2 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_3 (a : Entry) : Match 0 3 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_4 (a : Entry) : Match 0 4 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_5 (a : Entry) : Match 0 5 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_6 (a : Entry) : Match 0 6 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_7 (a : Entry) : Match 0 7 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_8 (a : Entry) : Match 0 8 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_9 (a : Entry) : Match 0 9 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_10 (a : Entry) : Match 0 10 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_11 (a : Entry) : Match 0 11 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_12 (a : Entry) : Match 0 12 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_13 (a : Entry) : Match 0 13 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_14 (a : Entry) : Match 0 14 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_15 (a : Entry) : Match 0 15 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_16 (a : Entry) : Match 0 16 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_17 (a : Entry) : Match 0 17 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_18 (a : Entry) : Match 0 18 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_19 (a : Entry) : Match 0 19 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_20 (a : Entry) : Match 0 20 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_21 (a : Entry) : Match 0 21 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_22 (a : Entry) : Match 0 22 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_23 (a : Entry) : Match 0 23 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_24 (a : Entry) : Match 0 24 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_25 (a : Entry) : Match 0 25 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_26 (a : Entry) : Match 0 26 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_27 (a : Entry) : Match 0 27 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_28 (a : Entry) : Match 0 28 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_29 (a : Entry) : Match 0 29 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_30 (a : Entry) : Match 0 30 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_31 (a : Entry) : Match 0 31 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_32 (a : Entry) : Match 0 32 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_33 (a : Entry) : Match 0 33 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_34 (a : Entry) : Match 0 34 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_35 (a : Entry) : Match 0 35 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_36 (a : Entry) : Match 0 36 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_37 (a : Entry) : Match 0 37 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_38 (a : Entry) : Match 0 38 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_39 (a : Entry) : Match 0 39 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_40 (a : Entry) : Match 0 40 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_41 (a : Entry) : Match 0 41 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_42 (a : Entry) : Match 0 42 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_43 (a : Entry) : Match 0 43 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_44 (a : Entry) : Match 0 44 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_45 (a : Entry) : Match 0 45 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_46 (a : Entry) : Match 0 46 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_1_47 (a : Entry) : Match 0 47 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_0 (a : Entry) : Match 0 0 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_1 (a : Entry) : Match 0 1 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_2 (a : Entry) : Match 0 2 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_3 (a : Entry) : Match 0 3 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_4 (a : Entry) : Match 0 4 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_5 (a : Entry) : Match 0 5 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_6 (a : Entry) : Match 0 6 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_7 (a : Entry) : Match 0 7 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_8 (a : Entry) : Match 0 8 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_9 (a : Entry) : Match 0 9 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_10 (a : Entry) : Match 0 10 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_11 (a : Entry) : Match 0 11 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_12 (a : Entry) : Match 0 12 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_13 (a : Entry) : Match 0 13 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_14 (a : Entry) : Match 0 14 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_15 (a : Entry) : Match 0 15 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_16 (a : Entry) : Match 0 16 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_17 (a : Entry) : Match 0 17 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_18 (a : Entry) : Match 0 18 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_19 (a : Entry) : Match 0 19 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_20 (a : Entry) : Match 0 20 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_21 (a : Entry) : Match 0 21 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_22 (a : Entry) : Match 0 22 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_23 (a : Entry) : Match 0 23 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_24 (a : Entry) : Match 0 24 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_25 (a : Entry) : Match 0 25 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_26 (a : Entry) : Match 0 26 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_27 (a : Entry) : Match 0 27 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_28 (a : Entry) : Match 0 28 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_29 (a : Entry) : Match 0 29 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_30 (a : Entry) : Match 0 30 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_31 (a : Entry) : Match 0 31 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_32 (a : Entry) : Match 0 32 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_33 (a : Entry) : Match 0 33 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_34 (a : Entry) : Match 0 34 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_35 (a : Entry) : Match 0 35 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_36 (a : Entry) : Match 0 36 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_37 (a : Entry) : Match 0 37 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_38 (a : Entry) : Match 0 38 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_39 (a : Entry) : Match 0 39 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_40 (a : Entry) : Match 0 40 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_41 (a : Entry) : Match 0 41 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_42 (a : Entry) : Match 0 42 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_43 (a : Entry) : Match 0 43 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_44 (a : Entry) : Match 0 44 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_45 (a : Entry) : Match 0 45 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_46 (a : Entry) : Match 0 46 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_0_2_47 (a : Entry) : Match 0 47 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_0 (a : Entry) : Match 1 0 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_1 (a : Entry) : Match 1 1 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_2 (a : Entry) : Match 1 2 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_3 (a : Entry) : Match 1 3 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_4 (a : Entry) : Match 1 4 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_5 (a : Entry) : Match 1 5 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_6 (a : Entry) : Match 1 6 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_7 (a : Entry) : Match 1 7 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_8 (a : Entry) : Match 1 8 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_9 (a : Entry) : Match 1 9 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_10 (a : Entry) : Match 1 10 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_11 (a : Entry) : Match 1 11 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_12 (a : Entry) : Match 1 12 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_13 (a : Entry) : Match 1 13 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_14 (a : Entry) : Match 1 14 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_15 (a : Entry) : Match 1 15 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_16 (a : Entry) : Match 1 16 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_17 (a : Entry) : Match 1 17 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_18 (a : Entry) : Match 1 18 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_19 (a : Entry) : Match 1 19 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_20 (a : Entry) : Match 1 20 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_21 (a : Entry) : Match 1 21 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_22 (a : Entry) : Match 1 22 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_23 (a : Entry) : Match 1 23 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_24 (a : Entry) : Match 1 24 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_25 (a : Entry) : Match 1 25 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_26 (a : Entry) : Match 1 26 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_27 (a : Entry) : Match 1 27 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_28 (a : Entry) : Match 1 28 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_29 (a : Entry) : Match 1 29 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_30 (a : Entry) : Match 1 30 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_31 (a : Entry) : Match 1 31 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_32 (a : Entry) : Match 1 32 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_33 (a : Entry) : Match 1 33 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_34 (a : Entry) : Match 1 34 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_35 (a : Entry) : Match 1 35 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_36 (a : Entry) : Match 1 36 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_37 (a : Entry) : Match 1 37 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_38 (a : Entry) : Match 1 38 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_39 (a : Entry) : Match 1 39 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_40 (a : Entry) : Match 1 40 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_41 (a : Entry) : Match 1 41 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_42 (a : Entry) : Match 1 42 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_43 (a : Entry) : Match 1 43 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_44 (a : Entry) : Match 1 44 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_45 (a : Entry) : Match 1 45 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_46 (a : Entry) : Match 1 46 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_0_47 (a : Entry) : Match 1 47 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_0 (a : Entry) : Match 1 0 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_1 (a : Entry) : Match 1 1 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_2 (a : Entry) : Match 1 2 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_3 (a : Entry) : Match 1 3 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_4 (a : Entry) : Match 1 4 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_5 (a : Entry) : Match 1 5 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_6 (a : Entry) : Match 1 6 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_7 (a : Entry) : Match 1 7 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_8 (a : Entry) : Match 1 8 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_9 (a : Entry) : Match 1 9 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_10 (a : Entry) : Match 1 10 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_11 (a : Entry) : Match 1 11 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_12 (a : Entry) : Match 1 12 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_13 (a : Entry) : Match 1 13 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_14 (a : Entry) : Match 1 14 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_15 (a : Entry) : Match 1 15 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_16 (a : Entry) : Match 1 16 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_17 (a : Entry) : Match 1 17 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_18 (a : Entry) : Match 1 18 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_19 (a : Entry) : Match 1 19 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_20 (a : Entry) : Match 1 20 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_21 (a : Entry) : Match 1 21 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_22 (a : Entry) : Match 1 22 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_23 (a : Entry) : Match 1 23 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_24 (a : Entry) : Match 1 24 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_25 (a : Entry) : Match 1 25 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_26 (a : Entry) : Match 1 26 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_27 (a : Entry) : Match 1 27 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_28 (a : Entry) : Match 1 28 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_29 (a : Entry) : Match 1 29 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_30 (a : Entry) : Match 1 30 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_31 (a : Entry) : Match 1 31 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_32 (a : Entry) : Match 1 32 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_33 (a : Entry) : Match 1 33 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_34 (a : Entry) : Match 1 34 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_35 (a : Entry) : Match 1 35 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_36 (a : Entry) : Match 1 36 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_37 (a : Entry) : Match 1 37 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_38 (a : Entry) : Match 1 38 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_39 (a : Entry) : Match 1 39 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_40 (a : Entry) : Match 1 40 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_41 (a : Entry) : Match 1 41 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_42 (a : Entry) : Match 1 42 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_43 (a : Entry) : Match 1 43 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_44 (a : Entry) : Match 1 44 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_45 (a : Entry) : Match 1 45 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_46 (a : Entry) : Match 1 46 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_1_47 (a : Entry) : Match 1 47 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_0 (a : Entry) : Match 1 0 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_1 (a : Entry) : Match 1 1 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_2 (a : Entry) : Match 1 2 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_3 (a : Entry) : Match 1 3 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_4 (a : Entry) : Match 1 4 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_5 (a : Entry) : Match 1 5 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_6 (a : Entry) : Match 1 6 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_7 (a : Entry) : Match 1 7 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_8 (a : Entry) : Match 1 8 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_9 (a : Entry) : Match 1 9 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_10 (a : Entry) : Match 1 10 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_11 (a : Entry) : Match 1 11 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_12 (a : Entry) : Match 1 12 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_13 (a : Entry) : Match 1 13 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_14 (a : Entry) : Match 1 14 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_15 (a : Entry) : Match 1 15 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_16 (a : Entry) : Match 1 16 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_17 (a : Entry) : Match 1 17 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_18 (a : Entry) : Match 1 18 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_19 (a : Entry) : Match 1 19 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_20 (a : Entry) : Match 1 20 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_21 (a : Entry) : Match 1 21 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_22 (a : Entry) : Match 1 22 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_23 (a : Entry) : Match 1 23 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_24 (a : Entry) : Match 1 24 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_25 (a : Entry) : Match 1 25 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_26 (a : Entry) : Match 1 26 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_27 (a : Entry) : Match 1 27 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_28 (a : Entry) : Match 1 28 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_29 (a : Entry) : Match 1 29 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_30 (a : Entry) : Match 1 30 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_31 (a : Entry) : Match 1 31 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_32 (a : Entry) : Match 1 32 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_33 (a : Entry) : Match 1 33 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_34 (a : Entry) : Match 1 34 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_35 (a : Entry) : Match 1 35 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_36 (a : Entry) : Match 1 36 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_37 (a : Entry) : Match 1 37 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_38 (a : Entry) : Match 1 38 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_39 (a : Entry) : Match 1 39 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_40 (a : Entry) : Match 1 40 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_41 (a : Entry) : Match 1 41 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_42 (a : Entry) : Match 1 42 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_43 (a : Entry) : Match 1 43 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_44 (a : Entry) : Match 1 44 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_45 (a : Entry) : Match 1 45 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_46 (a : Entry) : Match 1 46 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_1_2_47 (a : Entry) : Match 1 47 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_0 (a : Entry) : Match 2 0 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_1 (a : Entry) : Match 2 1 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_2 (a : Entry) : Match 2 2 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_3 (a : Entry) : Match 2 3 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_4 (a : Entry) : Match 2 4 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_5 (a : Entry) : Match 2 5 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_6 (a : Entry) : Match 2 6 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_7 (a : Entry) : Match 2 7 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_8 (a : Entry) : Match 2 8 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_9 (a : Entry) : Match 2 9 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_10 (a : Entry) : Match 2 10 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_11 (a : Entry) : Match 2 11 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_12 (a : Entry) : Match 2 12 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_13 (a : Entry) : Match 2 13 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_14 (a : Entry) : Match 2 14 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_15 (a : Entry) : Match 2 15 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_16 (a : Entry) : Match 2 16 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_17 (a : Entry) : Match 2 17 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_18 (a : Entry) : Match 2 18 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_19 (a : Entry) : Match 2 19 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_20 (a : Entry) : Match 2 20 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_21 (a : Entry) : Match 2 21 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_22 (a : Entry) : Match 2 22 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_23 (a : Entry) : Match 2 23 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_24 (a : Entry) : Match 2 24 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_25 (a : Entry) : Match 2 25 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_26 (a : Entry) : Match 2 26 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_27 (a : Entry) : Match 2 27 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_28 (a : Entry) : Match 2 28 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_29 (a : Entry) : Match 2 29 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_30 (a : Entry) : Match 2 30 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_31 (a : Entry) : Match 2 31 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_32 (a : Entry) : Match 2 32 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_33 (a : Entry) : Match 2 33 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_34 (a : Entry) : Match 2 34 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_35 (a : Entry) : Match 2 35 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_36 (a : Entry) : Match 2 36 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_37 (a : Entry) : Match 2 37 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_38 (a : Entry) : Match 2 38 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_39 (a : Entry) : Match 2 39 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_40 (a : Entry) : Match 2 40 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_41 (a : Entry) : Match 2 41 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_42 (a : Entry) : Match 2 42 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_43 (a : Entry) : Match 2 43 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_44 (a : Entry) : Match 2 44 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_45 (a : Entry) : Match 2 45 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_46 (a : Entry) : Match 2 46 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_0_47 (a : Entry) : Match 2 47 0 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_0 (a : Entry) : Match 2 0 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_1 (a : Entry) : Match 2 1 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_2 (a : Entry) : Match 2 2 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_3 (a : Entry) : Match 2 3 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_4 (a : Entry) : Match 2 4 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_5 (a : Entry) : Match 2 5 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_6 (a : Entry) : Match 2 6 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_7 (a : Entry) : Match 2 7 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_8 (a : Entry) : Match 2 8 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_9 (a : Entry) : Match 2 9 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_10 (a : Entry) : Match 2 10 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_11 (a : Entry) : Match 2 11 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_12 (a : Entry) : Match 2 12 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_13 (a : Entry) : Match 2 13 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_14 (a : Entry) : Match 2 14 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_15 (a : Entry) : Match 2 15 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_16 (a : Entry) : Match 2 16 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_17 (a : Entry) : Match 2 17 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_18 (a : Entry) : Match 2 18 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_19 (a : Entry) : Match 2 19 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_20 (a : Entry) : Match 2 20 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_21 (a : Entry) : Match 2 21 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_22 (a : Entry) : Match 2 22 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_23 (a : Entry) : Match 2 23 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_24 (a : Entry) : Match 2 24 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_25 (a : Entry) : Match 2 25 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_26 (a : Entry) : Match 2 26 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_27 (a : Entry) : Match 2 27 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_28 (a : Entry) : Match 2 28 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_29 (a : Entry) : Match 2 29 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_30 (a : Entry) : Match 2 30 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_31 (a : Entry) : Match 2 31 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_32 (a : Entry) : Match 2 32 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_33 (a : Entry) : Match 2 33 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_34 (a : Entry) : Match 2 34 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_35 (a : Entry) : Match 2 35 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_36 (a : Entry) : Match 2 36 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_37 (a : Entry) : Match 2 37 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_38 (a : Entry) : Match 2 38 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_39 (a : Entry) : Match 2 39 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_40 (a : Entry) : Match 2 40 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_41 (a : Entry) : Match 2 41 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_42 (a : Entry) : Match 2 42 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_43 (a : Entry) : Match 2 43 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_44 (a : Entry) : Match 2 44 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_45 (a : Entry) : Match 2 45 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_46 (a : Entry) : Match 2 46 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_1_47 (a : Entry) : Match 2 47 1 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_0 (a : Entry) : Match 2 0 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_1 (a : Entry) : Match 2 1 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_2 (a : Entry) : Match 2 2 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_3 (a : Entry) : Match 2 3 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_4 (a : Entry) : Match 2 4 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_5 (a : Entry) : Match 2 5 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_6 (a : Entry) : Match 2 6 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_7 (a : Entry) : Match 2 7 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_8 (a : Entry) : Match 2 8 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_9 (a : Entry) : Match 2 9 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_10 (a : Entry) : Match 2 10 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_11 (a : Entry) : Match 2 11 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_12 (a : Entry) : Match 2 12 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_13 (a : Entry) : Match 2 13 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_14 (a : Entry) : Match 2 14 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_15 (a : Entry) : Match 2 15 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_16 (a : Entry) : Match 2 16 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_17 (a : Entry) : Match 2 17 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_18 (a : Entry) : Match 2 18 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_19 (a : Entry) : Match 2 19 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_20 (a : Entry) : Match 2 20 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_21 (a : Entry) : Match 2 21 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_22 (a : Entry) : Match 2 22 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_23 (a : Entry) : Match 2 23 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_24 (a : Entry) : Match 2 24 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_25 (a : Entry) : Match 2 25 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_26 (a : Entry) : Match 2 26 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_27 (a : Entry) : Match 2 27 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_28 (a : Entry) : Match 2 28 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_29 (a : Entry) : Match 2 29 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_30 (a : Entry) : Match 2 30 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_31 (a : Entry) : Match 2 31 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_32 (a : Entry) : Match 2 32 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_33 (a : Entry) : Match 2 33 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_34 (a : Entry) : Match 2 34 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_35 (a : Entry) : Match 2 35 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_36 (a : Entry) : Match 2 36 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_37 (a : Entry) : Match 2 37 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_38 (a : Entry) : Match 2 38 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_39 (a : Entry) : Match 2 39 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_40 (a : Entry) : Match 2 40 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_41 (a : Entry) : Match 2 41 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_42 (a : Entry) : Match 2 42 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_43 (a : Entry) : Match 2 43 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_44 (a : Entry) : Match 2 44 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_45 (a : Entry) : Match 2 45 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_46 (a : Entry) : Match 2 46 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem match_2_2_47 (a : Entry) : Match 2 47 2 a := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel

private theorem matches0_0 (s : Fin 48) (a : Entry) : Match 0 s 0 a := by
  revert a
  fin_cases s
  · exact match_0_0_0
  · exact match_0_0_1
  · exact match_0_0_2
  · exact match_0_0_3
  · exact match_0_0_4
  · exact match_0_0_5
  · exact match_0_0_6
  · exact match_0_0_7
  · exact match_0_0_8
  · exact match_0_0_9
  · exact match_0_0_10
  · exact match_0_0_11
  · exact match_0_0_12
  · exact match_0_0_13
  · exact match_0_0_14
  · exact match_0_0_15
  · exact match_0_0_16
  · exact match_0_0_17
  · exact match_0_0_18
  · exact match_0_0_19
  · exact match_0_0_20
  · exact match_0_0_21
  · exact match_0_0_22
  · exact match_0_0_23
  · exact match_0_0_24
  · exact match_0_0_25
  · exact match_0_0_26
  · exact match_0_0_27
  · exact match_0_0_28
  · exact match_0_0_29
  · exact match_0_0_30
  · exact match_0_0_31
  · exact match_0_0_32
  · exact match_0_0_33
  · exact match_0_0_34
  · exact match_0_0_35
  · exact match_0_0_36
  · exact match_0_0_37
  · exact match_0_0_38
  · exact match_0_0_39
  · exact match_0_0_40
  · exact match_0_0_41
  · exact match_0_0_42
  · exact match_0_0_43
  · exact match_0_0_44
  · exact match_0_0_45
  · exact match_0_0_46
  · exact match_0_0_47

private theorem matches0_1 (s : Fin 48) (a : Entry) : Match 0 s 1 a := by
  revert a
  fin_cases s
  · exact match_0_1_0
  · exact match_0_1_1
  · exact match_0_1_2
  · exact match_0_1_3
  · exact match_0_1_4
  · exact match_0_1_5
  · exact match_0_1_6
  · exact match_0_1_7
  · exact match_0_1_8
  · exact match_0_1_9
  · exact match_0_1_10
  · exact match_0_1_11
  · exact match_0_1_12
  · exact match_0_1_13
  · exact match_0_1_14
  · exact match_0_1_15
  · exact match_0_1_16
  · exact match_0_1_17
  · exact match_0_1_18
  · exact match_0_1_19
  · exact match_0_1_20
  · exact match_0_1_21
  · exact match_0_1_22
  · exact match_0_1_23
  · exact match_0_1_24
  · exact match_0_1_25
  · exact match_0_1_26
  · exact match_0_1_27
  · exact match_0_1_28
  · exact match_0_1_29
  · exact match_0_1_30
  · exact match_0_1_31
  · exact match_0_1_32
  · exact match_0_1_33
  · exact match_0_1_34
  · exact match_0_1_35
  · exact match_0_1_36
  · exact match_0_1_37
  · exact match_0_1_38
  · exact match_0_1_39
  · exact match_0_1_40
  · exact match_0_1_41
  · exact match_0_1_42
  · exact match_0_1_43
  · exact match_0_1_44
  · exact match_0_1_45
  · exact match_0_1_46
  · exact match_0_1_47

private theorem matches0_2 (s : Fin 48) (a : Entry) : Match 0 s 2 a := by
  revert a
  fin_cases s
  · exact match_0_2_0
  · exact match_0_2_1
  · exact match_0_2_2
  · exact match_0_2_3
  · exact match_0_2_4
  · exact match_0_2_5
  · exact match_0_2_6
  · exact match_0_2_7
  · exact match_0_2_8
  · exact match_0_2_9
  · exact match_0_2_10
  · exact match_0_2_11
  · exact match_0_2_12
  · exact match_0_2_13
  · exact match_0_2_14
  · exact match_0_2_15
  · exact match_0_2_16
  · exact match_0_2_17
  · exact match_0_2_18
  · exact match_0_2_19
  · exact match_0_2_20
  · exact match_0_2_21
  · exact match_0_2_22
  · exact match_0_2_23
  · exact match_0_2_24
  · exact match_0_2_25
  · exact match_0_2_26
  · exact match_0_2_27
  · exact match_0_2_28
  · exact match_0_2_29
  · exact match_0_2_30
  · exact match_0_2_31
  · exact match_0_2_32
  · exact match_0_2_33
  · exact match_0_2_34
  · exact match_0_2_35
  · exact match_0_2_36
  · exact match_0_2_37
  · exact match_0_2_38
  · exact match_0_2_39
  · exact match_0_2_40
  · exact match_0_2_41
  · exact match_0_2_42
  · exact match_0_2_43
  · exact match_0_2_44
  · exact match_0_2_45
  · exact match_0_2_46
  · exact match_0_2_47

private theorem matches0 (s : Fin 48) (m : Fin 3) (a : Entry) : Match 0 s m a := by
  fin_cases m
  · exact matches0_0 s a
  · exact matches0_1 s a
  · exact matches0_2 s a

private theorem matches1_0 (s : Fin 48) (a : Entry) : Match 1 s 0 a := by
  revert a
  fin_cases s
  · exact match_1_0_0
  · exact match_1_0_1
  · exact match_1_0_2
  · exact match_1_0_3
  · exact match_1_0_4
  · exact match_1_0_5
  · exact match_1_0_6
  · exact match_1_0_7
  · exact match_1_0_8
  · exact match_1_0_9
  · exact match_1_0_10
  · exact match_1_0_11
  · exact match_1_0_12
  · exact match_1_0_13
  · exact match_1_0_14
  · exact match_1_0_15
  · exact match_1_0_16
  · exact match_1_0_17
  · exact match_1_0_18
  · exact match_1_0_19
  · exact match_1_0_20
  · exact match_1_0_21
  · exact match_1_0_22
  · exact match_1_0_23
  · exact match_1_0_24
  · exact match_1_0_25
  · exact match_1_0_26
  · exact match_1_0_27
  · exact match_1_0_28
  · exact match_1_0_29
  · exact match_1_0_30
  · exact match_1_0_31
  · exact match_1_0_32
  · exact match_1_0_33
  · exact match_1_0_34
  · exact match_1_0_35
  · exact match_1_0_36
  · exact match_1_0_37
  · exact match_1_0_38
  · exact match_1_0_39
  · exact match_1_0_40
  · exact match_1_0_41
  · exact match_1_0_42
  · exact match_1_0_43
  · exact match_1_0_44
  · exact match_1_0_45
  · exact match_1_0_46
  · exact match_1_0_47

private theorem matches1_1 (s : Fin 48) (a : Entry) : Match 1 s 1 a := by
  revert a
  fin_cases s
  · exact match_1_1_0
  · exact match_1_1_1
  · exact match_1_1_2
  · exact match_1_1_3
  · exact match_1_1_4
  · exact match_1_1_5
  · exact match_1_1_6
  · exact match_1_1_7
  · exact match_1_1_8
  · exact match_1_1_9
  · exact match_1_1_10
  · exact match_1_1_11
  · exact match_1_1_12
  · exact match_1_1_13
  · exact match_1_1_14
  · exact match_1_1_15
  · exact match_1_1_16
  · exact match_1_1_17
  · exact match_1_1_18
  · exact match_1_1_19
  · exact match_1_1_20
  · exact match_1_1_21
  · exact match_1_1_22
  · exact match_1_1_23
  · exact match_1_1_24
  · exact match_1_1_25
  · exact match_1_1_26
  · exact match_1_1_27
  · exact match_1_1_28
  · exact match_1_1_29
  · exact match_1_1_30
  · exact match_1_1_31
  · exact match_1_1_32
  · exact match_1_1_33
  · exact match_1_1_34
  · exact match_1_1_35
  · exact match_1_1_36
  · exact match_1_1_37
  · exact match_1_1_38
  · exact match_1_1_39
  · exact match_1_1_40
  · exact match_1_1_41
  · exact match_1_1_42
  · exact match_1_1_43
  · exact match_1_1_44
  · exact match_1_1_45
  · exact match_1_1_46
  · exact match_1_1_47

private theorem matches1_2 (s : Fin 48) (a : Entry) : Match 1 s 2 a := by
  revert a
  fin_cases s
  · exact match_1_2_0
  · exact match_1_2_1
  · exact match_1_2_2
  · exact match_1_2_3
  · exact match_1_2_4
  · exact match_1_2_5
  · exact match_1_2_6
  · exact match_1_2_7
  · exact match_1_2_8
  · exact match_1_2_9
  · exact match_1_2_10
  · exact match_1_2_11
  · exact match_1_2_12
  · exact match_1_2_13
  · exact match_1_2_14
  · exact match_1_2_15
  · exact match_1_2_16
  · exact match_1_2_17
  · exact match_1_2_18
  · exact match_1_2_19
  · exact match_1_2_20
  · exact match_1_2_21
  · exact match_1_2_22
  · exact match_1_2_23
  · exact match_1_2_24
  · exact match_1_2_25
  · exact match_1_2_26
  · exact match_1_2_27
  · exact match_1_2_28
  · exact match_1_2_29
  · exact match_1_2_30
  · exact match_1_2_31
  · exact match_1_2_32
  · exact match_1_2_33
  · exact match_1_2_34
  · exact match_1_2_35
  · exact match_1_2_36
  · exact match_1_2_37
  · exact match_1_2_38
  · exact match_1_2_39
  · exact match_1_2_40
  · exact match_1_2_41
  · exact match_1_2_42
  · exact match_1_2_43
  · exact match_1_2_44
  · exact match_1_2_45
  · exact match_1_2_46
  · exact match_1_2_47

private theorem matches1 (s : Fin 48) (m : Fin 3) (a : Entry) : Match 1 s m a := by
  fin_cases m
  · exact matches1_0 s a
  · exact matches1_1 s a
  · exact matches1_2 s a

private theorem matches2_0 (s : Fin 48) (a : Entry) : Match 2 s 0 a := by
  revert a
  fin_cases s
  · exact match_2_0_0
  · exact match_2_0_1
  · exact match_2_0_2
  · exact match_2_0_3
  · exact match_2_0_4
  · exact match_2_0_5
  · exact match_2_0_6
  · exact match_2_0_7
  · exact match_2_0_8
  · exact match_2_0_9
  · exact match_2_0_10
  · exact match_2_0_11
  · exact match_2_0_12
  · exact match_2_0_13
  · exact match_2_0_14
  · exact match_2_0_15
  · exact match_2_0_16
  · exact match_2_0_17
  · exact match_2_0_18
  · exact match_2_0_19
  · exact match_2_0_20
  · exact match_2_0_21
  · exact match_2_0_22
  · exact match_2_0_23
  · exact match_2_0_24
  · exact match_2_0_25
  · exact match_2_0_26
  · exact match_2_0_27
  · exact match_2_0_28
  · exact match_2_0_29
  · exact match_2_0_30
  · exact match_2_0_31
  · exact match_2_0_32
  · exact match_2_0_33
  · exact match_2_0_34
  · exact match_2_0_35
  · exact match_2_0_36
  · exact match_2_0_37
  · exact match_2_0_38
  · exact match_2_0_39
  · exact match_2_0_40
  · exact match_2_0_41
  · exact match_2_0_42
  · exact match_2_0_43
  · exact match_2_0_44
  · exact match_2_0_45
  · exact match_2_0_46
  · exact match_2_0_47

private theorem matches2_1 (s : Fin 48) (a : Entry) : Match 2 s 1 a := by
  revert a
  fin_cases s
  · exact match_2_1_0
  · exact match_2_1_1
  · exact match_2_1_2
  · exact match_2_1_3
  · exact match_2_1_4
  · exact match_2_1_5
  · exact match_2_1_6
  · exact match_2_1_7
  · exact match_2_1_8
  · exact match_2_1_9
  · exact match_2_1_10
  · exact match_2_1_11
  · exact match_2_1_12
  · exact match_2_1_13
  · exact match_2_1_14
  · exact match_2_1_15
  · exact match_2_1_16
  · exact match_2_1_17
  · exact match_2_1_18
  · exact match_2_1_19
  · exact match_2_1_20
  · exact match_2_1_21
  · exact match_2_1_22
  · exact match_2_1_23
  · exact match_2_1_24
  · exact match_2_1_25
  · exact match_2_1_26
  · exact match_2_1_27
  · exact match_2_1_28
  · exact match_2_1_29
  · exact match_2_1_30
  · exact match_2_1_31
  · exact match_2_1_32
  · exact match_2_1_33
  · exact match_2_1_34
  · exact match_2_1_35
  · exact match_2_1_36
  · exact match_2_1_37
  · exact match_2_1_38
  · exact match_2_1_39
  · exact match_2_1_40
  · exact match_2_1_41
  · exact match_2_1_42
  · exact match_2_1_43
  · exact match_2_1_44
  · exact match_2_1_45
  · exact match_2_1_46
  · exact match_2_1_47

private theorem matches2_2 (s : Fin 48) (a : Entry) : Match 2 s 2 a := by
  revert a
  fin_cases s
  · exact match_2_2_0
  · exact match_2_2_1
  · exact match_2_2_2
  · exact match_2_2_3
  · exact match_2_2_4
  · exact match_2_2_5
  · exact match_2_2_6
  · exact match_2_2_7
  · exact match_2_2_8
  · exact match_2_2_9
  · exact match_2_2_10
  · exact match_2_2_11
  · exact match_2_2_12
  · exact match_2_2_13
  · exact match_2_2_14
  · exact match_2_2_15
  · exact match_2_2_16
  · exact match_2_2_17
  · exact match_2_2_18
  · exact match_2_2_19
  · exact match_2_2_20
  · exact match_2_2_21
  · exact match_2_2_22
  · exact match_2_2_23
  · exact match_2_2_24
  · exact match_2_2_25
  · exact match_2_2_26
  · exact match_2_2_27
  · exact match_2_2_28
  · exact match_2_2_29
  · exact match_2_2_30
  · exact match_2_2_31
  · exact match_2_2_32
  · exact match_2_2_33
  · exact match_2_2_34
  · exact match_2_2_35
  · exact match_2_2_36
  · exact match_2_2_37
  · exact match_2_2_38
  · exact match_2_2_39
  · exact match_2_2_40
  · exact match_2_2_41
  · exact match_2_2_42
  · exact match_2_2_43
  · exact match_2_2_44
  · exact match_2_2_45
  · exact match_2_2_46
  · exact match_2_2_47

private theorem matches2 (s : Fin 48) (m : Fin 3) (a : Entry) : Match 2 s m a := by
  fin_cases m
  · exact matches2_0 s a
  · exact matches2_1 s a
  · exact matches2_2 s a

theorem factor_matches (c : Fin 3) (s : Fin 48) (m : Fin 3) (a : Entry) : Match c s m a := by
  fin_cases c
  · exact matches0 s m a
  · exact matches1 s m a
  · exact matches2 s m a

/-- Each complete rank-one summand agrees, not merely their sum.
Case 0 binds D(2) to the archived base table; cases 1 and 2 bind
the two actual first-chart parameters to the replacement table. -/
theorem summand_matches (c : Fin 3) (s : Fin 48) (a b d : Entry) :
    (point (family c) (parameter c)).u s a *
    (point (family c) (parameter c)).v s b *
    (point (family c) (parameter c)).w s d =
    tableCoord c (perm c s) 0 a * tableCoord c (perm c s) 1 b *
      tableCoord c (perm c s) 2 d := by
  change chartCoord c s 0 a * chartCoord c s 1 b * chartCoord c s 2 d = _
  have ha := factor_matches c s 0 a
  have hb := factor_matches c s 1 b
  have hd := factor_matches c s 2 d
  unfold Match at ha hb hd
  rw [ha,hb,hd]
  calc
    _ = (weight c s 0 * weight c s 1 * weight c s 2) *
      (tableCoord c (perm c s) 0 a * tableCoord c (perm c s) 1 b *
       tableCoord c (perm c s) 2 d) := by ring
    _ = _ := by rw [weights_product,one_mul]

end Brent.Paper2.Early.FamilyDegeneration.Agarwal
