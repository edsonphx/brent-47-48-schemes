#!/usr/bin/env python3
"""Check byte identity of the independently regenerated eta archive outputs
against all three downstream copies. No Lean or archived code is run.
Usage: python verify_eta_archive_chain.py PUBLICATION_BUNDLE.zip
"""
import hashlib,json,sys
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile
from verify_inverse_weights import BUNDLE,ARCHIVE,MEMBER,PREFIX,check,sha
P='characteristic-zero/archives/'
PROVENANCE=P+'DPS48_four_slot_provenance_audit.zip'
DIVISION=P+'DPS48_donor_division_and_odd_jet_certificate.zip'
PINS={MEMBER:ARCHIVE,PROVENANCE:'3291e51e191407a074c78f1258c9ceca58ae75a3d5dd1845b3d9ce725bd234d8',DIVISION:'ec33b87e124c5e0805f35ed65888768504677b1e85a6b835cf7911c2e319a1a2'}
def member(z,n):
    check(z.namelist().count(n)==1,'missing or duplicate member '+n);return z.read(n)
def verify(bundle):
    with bundle.open('rb')as f:check(hashlib.file_digest(f,'sha256').hexdigest()==BUNDLE,'bundle hash')
    with ZipFile(bundle)as z:
        raw={n:member(z,n)for n in PINS};check(all(sha(v)==PINS[n]for n,v in raw.items()),'nested archive hash')
    with ZipFile(BytesIO(raw[MEMBER]))as u,ZipFile(BytesIO(raw[PROVENANCE]))as a,ZipFile(BytesIO(raw[DIVISION]))as b:
        out=[]
        for i in range(4):
            n=PREFIX+f'eta/{i}.txt';data=member(u,n);copies=[(a,PROVENANCE,f'DPS48_four_slot_provenance_audit/inputs/eta-original/{i}.txt'),(a,PROVENANCE,f'DPS48_four_slot_provenance_audit/inputs/receiving_source/c195/eta/{i}.txt'),(b,DIVISION,f'dps48-division-odd-certificate/division/eta/{i}.txt')];check(all(member(z,p)==data for z,k,p in copies),'eta archive copy mismatch');out.append({'slot':i,'source_member':n,'sha256':sha(data),'bytes':len(data),'copies':[{'archive':k,'member':p}for z,k,p in copies]})
    return {'scope':'byte identity of the four independently regenerated upstream eta matrices and all three downstream copies; existing direct Lean eta binding uses eta-original','bundle_sha256':BUNDLE,'archive_sha256':PINS,'slots':out,'exact_byte_comparisons':12,'mismatches':0,'lean_kernel_receipt':False}
if __name__=='__main__':
    if len(sys.argv)!=2:raise SystemExit(__doc__)
    print(json.dumps(verify(Path(sys.argv[1])),indent=2))
