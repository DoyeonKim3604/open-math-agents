"""A320422, U = 0 for odd N divisible by 3. Python 3.10+, no -O.
This is a computer-assisted proof, not a kernel verification.
The encoding contains the 30 factorization tables from i-qedaudit,
https://github.com/i-qedaudit/open-math-agents/blob/395338e4c0eb0b7244404c78ec5be755eb26c12b/research/YoungOddTorsion/pencil-factors.json
(Git blob 1dbd83e2d9e8c4f6842a31e55a1d614eaf6846aa).
All products and all matching systems are checked directly.
The search builds on the related projection-at-five verifier.
For the theorem see https://oeis.org/A320422 and the companion note.
"""
if not __debug__:
    raise RuntimeError("Use Python without -O")
import itertools as it, re, math
from collections import Counter
from functools import lru_cache as memo
from math import gcd,lcm
data="""0 2,0,0,1,0,0;0,2,0,0,1,0;0,0,1,1,1,-2 2 -2,-2,-2 1:ABA+1AAA-1 1:ABA+1AAA+1 1:AAC+1AAA+1 2:AAB+1AAA-1 1:BAA+1AAA-1 1:BAA+1ABA-1 1:BAA+1AAA+1 1:BBA+1AAA-1
1 1,1,0,0,0,0;0,2,0,-1,1,0;0,0,1,1,1,-2 -2 -2,-3,-3 1:ABA+1AAA-1 1:ABA+1AAA+1 1:AAC+1AAA+1 2:AAB+1AAA-1 1:BBA+1AAA-1 1:BBA+1AAB-1 1:BBA+1AAA+1 1:BBB+1AAA-1
2 2,0,0,1,0,0;0,2,0,0,1,2;0,0,1,1,1,-2 2 -2,-5,-2 1:ACA+1AAC+1 1:ABA+1AAA-1 1:ABA+1AAA+1 2:ABA+1AAB-1 1:BAA+1AAA-1 1:BAA+1ABA-1 1:BAA+1ACA-1 1:BAA+1ABA+1
3 2,0,0,1,0,0;0,2,0,0,1,0;0,0,1,1,1,0;0,0,0,0,0,1 -2 -2,-2,-2,-2 1:ABAA+1AAAA-1 1:AAAB+1AAAA+1 1:BAAA+1AAAA-1 1:BAAA+1ABAA-1 1:CCBB+2CCAB-1CCAA-1CBBB+2CBAB-1CBAA-1CADC-2CABB+2BCBB+2BCAB-1BCAA-1BBDC-2BBBB+2BAED+1BAEC+1BADC-2ACDC-2ACBB+2ABED+1ABEC+1ABDC-2AAED+1AAEC+1AADC-2
4 2,0,0,1,0,2;0,2,0,0,1,2;0,0,1,1,1,-2 -2 -5,-5,-2 1:ABA+1AAA-1 1:BAA+1AAA-1 1:BAA+1ABA-1 1:BBA+1AAA-1 1:CCA+1AAC+1 1:FEA+1EFA+1EEA+1EDA+1ECB-2DEA+1DDB-2DDA+1DCC+1DCB-2DCA+1DBB-2CEB-2CDC+1CDB-2CDA+1CCC+1CCB-2CBC+1BDB-2BCC+1BBC+1BAC+1ABC+1
5 2,0,0,1,0,-2;0,2,0,0,1,2;0,0,1,1,1,-2 2 -6,-5,-2 1:ABA+1AAA-1 1:BAA+1AAA-1 1:BAA+1ABA-1 1:CAA+1ABA-1 1:CAC+1ACA+1 1:GBC+1GAC+1FBC+1EDB-2EDA+1ECC+1ECB-2ECA+1EBC+1EBB-2DDB-2DDA+1DCC+1DCB-2CEB-2CEA+1CDC+1CDB-2CDA+1CCC+1CCB-2BEA+1AFA+1AEA+1
6 2,0,0,1,0,2;0,2,0,0,1,-2;0,0,1,1,1,-2 -2 -5,-6,-2 1:ABA+1AAA-1 1:BAA+1AAA-1 1:BAA+1ABA-1 1:BAA+1ACA-1 1:CAA+1ACC+1 1:FAA+1ECB-2ECA+1EBA+1EAA+1DEB-2DEA+1DDB-2DDA+1DCC+1DCB-2DCA+1CEC+1CEB-2CEA+1CDC+1CDB-2CCC+1CCB-2BGC+1BFC+1BEC+1BEB-2AGC+1
7 2,0,0,-1,0,2;0,2,0,0,-1,2;0,0,1,1,1,-2 -2 -5,-5,-2 1:ABA+1AAA-1 1:BAA+1AAA-1 1:BAA+1ABA-1 1:BAA+1ACA-1 1:BBA+1AAA-1 2:BBA+1AAB+1 1:CAA+1ABA-1 1:CCA+1AAC+1
8 2,0,0,1,1,0;0,2,0,0,1,2;0,0,1,1,1,-2 2 -3,-5,-3 1:ACA+1AAC+1 1:BAA+1AAA-1 1:FEC+2FEB-1FCD-1EGB-2EGA+1EED-2EEC+4EEB-1EDC-2ECE+1ECD-1EBC+2DGB-2DGA+1DFC+2DED-2DEC+2DEB+1DDC-2DCE+1DCD+1DCB-1DAD-1CIB+1CGD+1CGB-1CGA-1CFC+2CED-1CEC-2CEB+2CDC-2CCE-1CCD+2BHC-2BGB+1BGA-1BFC+2BED+1BEC-4BEB+2BCE-1BCD+2AGB+1AED+1AEC-2
9 2,0,0,1,-1,0;0,2,0,0,1,2;0,0,1,1,1,-2 -2 -3,-5,-3 1:ACA+1AAC+1 1:BAA+1AAA-1 1:FEC+2FEB-2FCD-2FCB+1FAD+1EGB-1EGA+1EED-1EEC+4EEB-2EDC+2ECE+1ECD-2EBC-2DGB-1DGA+1DFC-2DED-1DEC+2DEB-1DDC+2DCE+1DCD-1CGB+1CGA-1CFC-2CED+1CEC-2CEB+1CDC+2CCE-1CCD+1BHC+2BGB+2BGA-1BFC-2BED+2BEC-4BEB+1BCE-1BCD+1AIB-1AGD-1AGB+2AED+2AEC-2
10 2,0,0,1,0,0;0,1,0,0,0,1;0,0,1,1,0,-2;0,0,0,0,1,0 -2 -2,-2,-4,-1 1:ABAA+1AACA+1 1:BAAA+1AAAA-1 1:DCEA+2DCDA-2DBFA-2DBDB+2DBDA+1DBCC-2DBBC+1DAFA+1DADC+1DADB-2CDDA-1CDCA+1CCFA-1CCEA+4CCDB-2CCDA-2CCBC+2CCAC-1CBGA+1CBFA-2CBDC+2CBDB+2CBCC-4CBBC+1CAEC-1CADC+1BDDA-1BDCA+1BCFA-1BCEA+4BCDB-2BCDA-2BCBC+2BCAC-1BBGA+1BBFA-2BBDC+2BBDB+2BBCC-4BBBC+1BAEC-1BADC+1ADDB+2ADDA-1ADBC-1ACFA-1ACEA+2ACDC-1ACDB-2ACBC+2ABDC+2ABCC-2
11 2,0,0,-1,-1,4;0,2,0,0,1,-2;0,0,1,1,1,-2 -2 -8,-6,-3 1:BAA+1AAA-1 1:BAA+1ACA-1 1:EAA+1ACC+1 1:KBA+1JDB-1JDA+1JCB-1JBA+1JAB-1IEB-1IDB-1IDA+1ICC+2ICB-2IBB+1IAB-1HEC+2HEB-2HDC-2HDB+2HCC+2HCB-2GGC+2GGB-1GFC-2GFB+1GEC+2GEB-2GDB-1GCC+2GCB-1FGC+2FGB-1FFD-1FED-1FEC+4FEB-1FDB-1FCD-1FCC+2EGD-1EGC+2EFD-1EED-2EEC+2EDD+1EDC-2ECD-1ECC+2DGD-2DGC+2DFD+2DFC-2DED-2DEC+2CID-1CHD+1CGD-2CGC+2CFE+1CFD-1CED-1BID-1BHE+1BGD-1BFE+1BFD-1AHE+1
12 2,0,0,1,1,0;0,2,0,0,-1,2;0,0,1,1,1,-2 2 -3,-5,-3 1:ACA+1AAC+1 1:BAA+1AAA-1 1:BAA+1ACA-1 1:ECC+2ECB-1EAD-1DEC+2DEB-3DEA+1DDC-2DCD-3DCC+4DCB-1DBC+2DAE+1DAD-1CGB-1CGA+1CED-1CEC+4CEB-4CEA+1CCE+1CCD-4CCC+4CCB-1CAE+1CAD-1BGB-1BGA+1BFC+2BED-1BEC+4BEB-3BDC-2BCE+1BCD-3BCC+2AGB-1AED-1AEC+2
13 2,0,0,2,1,-2;0,1,0,0,0,2;0,0,1,1,1,-2 2 -5,-4,-3 1:AAB+1AAA-1 1:BAA+1AAA-1 1:BAA+1ABA-1 1:BAA+1AAA+1 1:BAA+1ABA+1 2:BAB+1ABA-1 1:CAB+1ACA-1 1:CAC+1ACA+1
14 2,0,0,1,0,2;0,2,0,1,1,0;0,0,1,1,1,-2 -2 -5,-3,-3 1:ABA+1AAA-1 1:CAA+1AAC+1 1:ICB+1HBC-2GEB-2GEA+1GDB-2GDA+1GCD+1GCB-1GCA-1GBB+1GBA-1GAB+1FDC+2FCC+2FBC+2EFC+2EFB-1EED-2EEC+4EEB-1EDD-2EDC+2EDB+1ECD-1ECC-2ECB+2EBD+1EBC-4EBB+2EAD+1EAC-2DEC-2DDC-2DCC-2CFD-1CEE+1CED-1CDE+1CDD+1CDB-1CCE-1CCD+2CBE-1CBD+2BEC+2ADD-1
15 2,0,0,1,0,-2;0,2,0,-1,-1,4;0,0,1,1,1,-2 2 -6,-8,-3 1:ABA+1AAA-1 1:CAA+1ABA-1 1:CAC+1AEA+1 1:ICD+1IBD+1HCD-1HBE-1HAE-1GGC-2GGB+1GFC-2GFB+1GED+1GEC-2GDD+2GDC-2GCD+2GCC-2GBD+1FGC+2FGB-1FFD+1FED+1FDD-2FDC+2FCE-1FCD+1FBE-1FBD+1EIB+1EHC-2EHB+2EGC-2EGB+2EFD+1EFC-4EFB+1EED+2EEC-2EDD+2EDC-2ECD+1DJB+1DJA-1DIB+1DIA-1DHC+2DHB-2DGB+1DFB+1DED-1DEC+2CJB+1CIC-2CIB+2CHC-2CHB+2CGC-2CGB+1CFD+1CFC-2CED+1CEC-2BKA-1BJA-1BIB-1AJB+1AIB+1
16 2,0,0,1,0,2;0,2,0,-1,1,0;0,0,1,1,1,-2 -2 -5,-3,-3 1:ABA+1AAA-1 1:CAA+1AAC+1 1:IAB+1HBC-2GEB+1GEA-1GDB+1GDA-1GCB-1GCA+1GBB-2GBA+1GAD+1GAB-2FDC+2FCC+2FBC+2EFC-2EFB+2EED+1EEC-4EEB+2EDD+1EDC-2EDB+1ECD-1ECC+2ECB-1EBD-2EBC+4EBB-1EAD-2EAC+2DEC-2DDC-2DCC-2CFD+2CFB-1CEE-1CED+2CDE-1CDD+1CCE+1CCD-1CBE+1CBD-1BEC+2AFD-1
17 1,0,0,0,0,1;0,2,0,0,1,0;0,0,1,0,1,-2;0,0,0,1,0,0 -2 -2,-2,-4,-1 1:ABAA+1AAAA-1 1:BAAA+1AACA+1 1:DCDA+1DCCA-1DBDA+1DBCA-1DADB-2DADA+1DABC+1CDEA-2CDDA+2CCFA+1CCEA-4CCDB+2CCDA+2CCBC-2CCAC+1CBFA+1CBEA-4CBDB+2CBDA+2CBBC-2CBAC+1CAFA+1CAEA-2CADC+1CADB+2CABC-2BDFA+2BDDB-2BDDA-1BDCC+2BDBC-1BCGA-1BCFA+2BCDC-2BCDB-2BCCC+4BCBC-1BBGA-1BBFA+2BBDC-2BBDB-2BBCC+4BBBC-1BADC-2BACC+2ADFA-1ADDC-1ADDB+2ACEC+1ACDC-1ABEC+1ABDC-1
18 2,0,0,-1,0,2;0,2,0,1,1,0;0,0,1,1,1,-2 -2 -5,-3,-3 1:ABA+1AAA-1 1:CAA+1ABA-1 1:CAA+1AAC+1 1:GCB+1GCA-1GBB+1GBA-1GAB+1FBC-2EDC-2EDB+3EDA-1ECD+1ECC-4ECB+4ECA-1EBD+1EBC-4EBB+3EAD+1EAC-2DDC+2DBC+2CEC-2CEB+1CDD+3CDC-4CDB+1CCE-1CCD+4CCC-4CCB+1CBE-1CBD+3CBC-2BDC-2AED+1ADE-1ADD+1ACE-1ACD+1
19 2,-2,0,0,-1,2;0,0,1,0,0,2;0,0,0,1,1,-4 2 -6,-5,-8 1:BAA+1AAA-1 1:BAA+1AAA+1 1:BCA+1AAC-1 1:CCA+1AAE+1 1:HGB+1HEE-2HED+1GGA-1GFC-1GED+2GDF+2GCG-2FEF+1FEE-2FED+1FEC-1FDE-1FCH+1FCF+1EGB+1EFC-1EEE-2EED+1EDG-1EDF+2ECH+2ECG-2DEE-2DED+2DDF+2DDE-1DCH+1DCG-2DBI-1DAJ+1CEF+1CED+1CDG-1CCI-1CCH+1CCG-2CCF+1BEE-2BDF+2BCH+2BBI-1BAK-1ACH+1ACG-2AAJ+1
20 2,0,0,0,1,2;0,2,0,1,0,2;0,0,1,1,1,-2 -2 -5,-5,-3 1:BAA+1ABA-1 1:BBA+1AAA-1 1:CCA+1AAC+1 1:GFB+1GFA-1GDB+1GCC-2GCB+1FGB+1FGA-1FFB-1FEB+2FEA-1FDC-2FDB+1FCC+2FCB+1FBC-2EFB+2EFA-1EEC-2EEB-2EDD+1EDB+2ECC-2EBD+1EBC+2EAD+1EAC-2DGB+1DFC-2DFB+1DED+1DEB+2DDD-1DDC-4DDB-1DCD+2DCB+1DBD+1DBC-2DAD+1CGC-2CGB+1CFC+2CFB+1CEC-2CDD+2CDB+1CCD-2CCC-2CBE-1CBD+2BFC-2BED+1BEC+2BDD+1BDC-2BCE-1BCD+2BBD-1BAE-1BAD+1AED+1AEC-2ADD+1ABE-1ABD+1
21 2,0,0,0,-1,2;0,2,0,1,2,-2;0,0,1,1,1,-2 2 -5,-5,-3 1:BAA+1ABA-1 1:CAA+1ACC+1 1:HBB+1HAA-1GCB+1GBC-2GBA-1GAB+2FFC-2FFB+1FDD+1FDC+2FDB-1FCC-4FCA+1FBB+2EED+1EEC+2EEB-2EDC-2EDA+1ECD+2ECC-2ECB+1EAB-1DHD+1DFD-1DFC+2DFB-2DEE-1DEC+2DDD+2DDC-2DDB-1CGD-2CFE-1CFC+4CED+1CEC-2CEB-1CCD-1CCC+2BHD-2BGE+1BGC+2BFD-1AHE+1AGD-1
22 2,0,0,2,1,-2;0,2,0,-1,0,2;0,0,1,1,1,-2 2 -5,-5,-3 1:BAA+1ABA-1 1:CAC+1ACA+1 1:HDD+1HBD-2HAE+1GCD-2GBE+1GBC+2GAD-1FFC-2FFB+1FDD-1FDC+2FDB-2FCE-1FCC+4FBD-1EED+1EEC+2EEB-2EDE-1EDC+2ECD+1ECC-2ECB-1DFD+1DFC+2DFB-1DEC-2DEA+1DDD+2DDC-2DDB-1CGB+1CFC-4CFA+1CED+2CEC-2CEB+1CCD-1CCC+2BHB+1BGC-2BGA-1BFB+2AHA-1AGB+2AEB-1
23 1,1,0,0,0,1;0,2,0,0,1,0;0,0,1,0,0,0;0,0,0,1,1,-2 -2 -2,-2,-1,-4 1:ABAA+1AAAA-1 1:BAAA+1AAAC+1 1:DDCB+1DDBD-2DDAD+1DCCB+1DCCA-1DBCB+1DBCA-1CDCD+1CDCC-2CDBD+2CDAF+1CDAD-2CCCD+1CCCC-4CCCB+2CCBD+2CCAD-2CCAC+1CBCD+1CBCC-4CBCB+2CBBD+2CBAD-2CBAC+1CACC-2CACB+2BDAF-2BDAE+2BCCE-1BCCD+2BCBD-2BCAF-2BCAE+4BCAD-1BBCE-1BBCD+2BBBD-2BBAF-2BBAE+4BBAD-1BACD+2BACB-1BABD-2BAAE+2BAAD-1ACAG+1ACAF-1ABAG+1ABAF-1AACD-1AABD+2AAAF-1
24 2,0,0,0,-1,2;0,2,0,-1,0,2;0,0,1,1,1,-2 -2 -5,-5,-3 1:BAA+1ABA-1 1:BBA+1AAA-1 1:CCA+1AAC+1 1:GFA+1GEB-1FGA+1FFB-1FEA+1FDB-3FCC+2EGB-1EFA+1EEC+2EEB-4EDC+4ECD-1ECC-2ECB-1EBC+2DFB-3DEC+4DDD-1DDB-1DCC+4DBD-3CFC+2CED-1CEC-2CEB-1CDC+4CCD-4CCC+2CBE+1CAD-1BEC+2BDD-3BCE+1BBD-1BAE+1ACD-1ABE+1
25 4,2,0,1,0,2;0,0,1,1,0,-4;0,0,0,0,1,2 -2 -6,-8,-5 1:BAA+1AAA-1 1:BAA+1AAA+1 1:BCA+1AAC-1 1:CAC+1AEA+1 1:HGC+2HFC-1HDE-1GFD-2GEE+2GED+1GDE-2GCE+1FJA-1FHC-1FGC+2FDE-1FCF+1FBG-1FAG+1EIB+1EHC-2EGC+2EFD-2EFC-1EEE+2EED+1EDE-1DHC-1DGD+1DGC+2DFE-1DFD-2DEE+2DDE-2DCF+1CKA+1CJA-1CIB+1CHC-1CEE+2CDE-1CBG-1BIC+1BHC-2BGD+1BGC+2BFD-2AHC-1AFE-1AEE+2
26 1,0,0,0,0,2;0,2,0,1,2,-2;0,0,1,1,1,-2 -2 -4,-5,-3 1:ABA+1AAA-1 1:ABA+1AAA+1 1:AAB+1AAA-1 1:BAA+1ABA-1 1:BAA+1ABA+1 2:BAA+1ABB-1 1:CAA+1ACB-1 1:CAA+1ACC+1
27 2,4,0,0,1,2;0,0,1,0,1,-4;0,0,0,1,0,2 2 -6,-8,-5 1:BAA+1AAA-1 1:BAA+1AAA+1 1:BCA+1AAC-1 1:CAC+1AEA+1 1:HGC+2HFC-1HDE-1GFD-2GEE+2GED+1GDE-2GCE+1FJA-1FHC-1FGC+2FDE-1FCF+1FBG-1FAG+1EIB+1EHC-2EGC+2EFD-2EFC-1EEE+2EED+1EDE-1DHC-1DGD+1DGC+2DFE-1DFD-2DEE+2DDE-2DCF+1CKA+1CJA-1CIB+1CHC-1CEE+2CDE-1CBG-1BIC+1BHC-2BGD+1BGC+2BFD-2AHC-1AFE-1AEE+2
28 4,0,0,1,0,2;0,4,0,0,1,2;0,0,1,1,1,-2 2 -6,-6,-2 1:ABA+1AAA-1 1:BAA+1AAA-1 1:BAA+1ABA-1 1:BAA+1ACA-1 1:BBA+1AAA-1 1:CAA+1ABA-1 1:CCA+1AAC+1 1:EDA+1ECA+1EBB+2DEA+1DDB+2DCB+2DCA+1DBB+2DAB+2CEA+1CDB+2CDA+1CCB+4CBC+1CBB+2CAC+1BEB+2BDB+2BCC+1BCB+2BBB+2BAC+1ADB+2ACC+1ABC+1
29 2,0,0,1,0,2;0,2,0,0,1,0;0,0,1,1,1,-2 -2 -5,-2,-2 1:ABA+1AAA-1 1:BAA+1AAA-1 1:BAA+1ABA-1 1:BAA+1AAA+1 1:BAA+1ABA+1 2:BAA+1AAB-1 1:CAA+1ABA-1 1:CAA+1AAC+1"""
def unravel():
    for line in data.splitlines():
        idx,k,u,sh,*f=line.split()
        basis=[list(map(int,w.split(',')))for w in k.split(';')]
        factors=[]
        for row in f:
            n,h=row.split(':')
            terms=[(tuple(ord(z)-65 for z in a),int(b))for a,b in re.findall('([A-Z]+)([+-][0-9]+)',h)]
            factors.append((int(n),terms))
        yield int(idx),basis,int(u),tuple(map(int,sh.split(','))),factors
def unpack():
    for idx,basis,u,sh,factors in unravel():
        for n,terms in factors:
            if len(terms)>2:yield idx,basis,terms
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def split(E,L):
 s=[[] for i in range(L)]
 for e,c in E:s[dot(e,grade)%L].append((e,c))
 return s

from fractions import Fraction as F
def add(a,b,m=1):return tuple(i+m*j for i,j in zip(a,b))
def norm(x):return x[:-1]+(x[-1]%1,)
def unit(i,d):return tuple(int(i==k)for k in range(d))+(F(0),)
def lin(e,values):
 out=unit(-1,len(values[0])-1)
 for c,v in zip(e,values):
  if c:out=add(out,v,c)
 return norm(out)
def exclude(B):
  x2,x3,y1,y2,y3,s=zip(*B)
  x1=(0,)*len(s);xx=(x1,x2,x3);yy=(y1,y2,y3)
  Z=[s]+[add(a,b,-1)for w in [xx,yy]for a,b in it.combinations(w,2)]
  for x,y in zip(xx,yy):
   d=add(x,y,-1)
   Z.extend([d,add(d,s,-1),add(add(d,d),s,-1)])
  return Z
@memo(None)
def mat(v):
 v=list(v);d=len(v)
 I=[[int(i==j)for i in range(d)]for j in range(d)]
 for i in range(1,d):
  while v[i]:
   k=v[0]//v[i];v[0],v[i]=v[i],v[0]-k*v[i]
   I[0],I[i]=I[i],[a-k*b for a,b in zip(I[0],I[i])]
 if v[0]<0:v[0]=-v[0];I[0]=[-e for e in I[0]]
 return v[0],I
def cut(L,h):
 v=h[:-1];target=-h[-1];g,I=mat(v)
 while gcd(g,C)>1:
  b=gcd(g,C);g//=b
  target=(target*pow(b,-1,target.denominator))%1
 for j in range(g):
  t=(target+j)/g
  yield tuple(tuple(dot(u,row)for row in I[1:])+((u[-1]+t*dot(u,I[0]))%1,) for u in L)
primes=(3,5,7,11,13,17,19,23,29,31,37)
def splitlow(rows,D):
 best=None
 for row in rows:
  g=gcd(*row.values())
  B=[e for e,v in row.items()if v//g%2]
  m=len(B)
  if m>=2*p:continue
  for z in B:
   candidates=[norm(add(y,z,-1)) for y in B if y!=z and y[:-1]!=z[:-1]]
   if not candidates and (m%2==0 or m<p):return set()
   need=set(candidates)
   if m%2==1 and m>=p:
    for r in primes:
     if r<p or r>m:continue
     known=sum(y[:-1]==z[:-1]and (z[-1]-y[-1]).denominator==r for y in B)
     if known>=r-1:need=None;break
     t=len(candidates)-(r-1-known)+1
     for h in candidates[:max(t,0)]:
      for i in (range(1,r) if D%r==0 else [1]):
       need.add(h[:-1]+((h[-1]-F(i,r))%1,))
   if need is None:continue
   if not need:return set()
   if best is None or len(best)>len(need):best=need
   if not(m%2==1 and m>=p):break
 return best

@memo(None)
def field(N):
 for k in range(2,20000,2):
  q=k*N+1
  if any(q%m==0 for m in range(2,math.isqrt(q)+1)):continue
  for a in range(2,min(q,80)):
   w=pow(a,k,q)
   if all(pow(w,N//i,q)!=1 and pow(w,i,q)!=1 for i in range(2,math.isqrt(N)+1)if N%i==0) and w!=1:
    return q,w
 raise ArithmeticError(N)
def point(L):
 d=lcm(*(u[-1].denominator for u in L))
 vec=[int(u[-1]*d)for u in L]
 if E>1:
  vec=[v*E+d*g for v,g in zip(vec,grade)]
  d*=E
 co=[dot(v,vec)%d for v in zip(*B)]
 g=gcd(d,*co);N=d//g;co=[j//g for j in co]
 if N<=1 or N%D or gcd(N//E,E)>1 or any((N//D)%p for p in (3,5,7,11)if (D//E)%p==0) or gcd(N,co[-1])>1:return
 inv=pow(co[-1],-1,N)
 X=tuple(j*inv%N for j in co)
 if (N,X) in done:return
 u,v,x,y,z,s=X
 if any(dot(e,X)%N==0 for e in exclude_free):return
 if 3*u%N==3*v%N==(u+y-x)%N==(v+z-x)%N==0:return
 done.add((N,X))
 q,w=field(N)
 for _ in range(6):
  if not field_zero(q,w,u,v,x,y,z): return
  w=w*w%q
 bad.append((N,X))
def field_zero(q,w,u,v,x,y,z):
 rows=[]
 for a,b in [(0,x),(u,y),(v,z)]:
  t=(pow(w,b,q)+pow(w,b+1,q))%q
  T=(pow(w,-b,q)+pow(w,-b-1,q))%q
  f=pow(w,a,q);F=pow(w,-a,q)
  rows.append((2*F-T,t-2*f,f*T-F*t))
 (a,b,c),(d,e,f),(g,h,i)=rows
 return ((a*(e*i-f*h)+b*(f*g-d*i)+c*(d*h-e*g))%q)==0
def groups(D,T):
 # T list of prime factors p where exact projection is taken for D p-part.
 J=[ [(i,1)] for i in range(D) ]
 for p in T:
  H=[]
  for i in range(D):
   if i%(D//p)!=i:continue
   for j in range(i,i+D,D//p):
    for k in range(j+D//p,i+D,D//p):
     H.append([(j,1),(k,-1)])
  if len(T)==1:return H
 if len(T)==2:
  p,q=T
  assert D%(p*q)==0
  out=[]
  step=D//(p*q)
  for h in range(step):
   for i,j in it.combinations(range(p),2):
    for k,l in it.combinations(range(q),2):
     out.append([(h+a*step,+1 if (a%p==i)==(a%q==k) else -1)for a in range(p*q)if a%p in(i,j)and a%q in(k,l)])
  return out
 return J

def rowdata(L):
 grouped=[Counter()for _ in range(D)]
 for (e,c),j in zip(P,pGrades):
  grouped[j][lin(e,L)]+=c
 out=[]
 for K in table:
  row=Counter()
  for j,g in K:
   if g>0:row.update(grouped[j])
   else:row.subtract(grouped[j])
  row={k:v for k,v in row.items()if v}
  if row:out.append(row)
 return out
@memo(None)
def FF(den):
 if den==1:
  assert all(1000003%k for k in range(2,1001))
  return 1000003,1
 return field(den)

def known_nonzero(terms,den):
 q,w=FF(den)
 return bool(sum(c*pow(w,int(a*den),q)for a,c in terms)%q)

def line_dead(rows,den):
 # Every nonzero specialized row is divisible by the same monic minimal polynomial.
 q,w=FF(den)
 G=None
 for row in rows:
  lo=min(y[0]for y in row)
  hi=max(y[0]for y in row)
  if hi-lo>400: continue
  R=[0]*(hi-lo+1)
  for (j,h),v in row.items():R[j-lo]+=v*pow(w,int(den*h),q)
  R=[x%q for x in R]
  while R and R[-1]==0:R.pop()
  if not R:continue
  while R[0]==0:R.pop(0)
  if G is None:G=R
  else:
   while R:
    inv=pow(R[-1],-1,q)
    while len(G)>=len(R):
     d=len(G)-len(R);z=G[-1]*inv%q
     for i,v in enumerate(R):G[d+i]=(G[d+i]-z*v)%q
     while G and G[-1]==0:G.pop()
    G,R=R,G
  if len(G)==1:return True
 return False

def fallback(rows,den):
 best=None
 for row in sorted(rows,key=len):
  if len({y[:-1] for y in row})==1 and known_nonzero([(y[-1],c) for y,c in row.items()],den):return set()
  if len(row)>8:continue
  # For a minimal rational relation all differences have squarefree order supported on primes <= length
  R=math.prod(r for r in primes if p<=r<=len(row))
  for z in row:
   grp=[(y[-1],v) for y,v in row.items()if y[:-1]==z[:-1]and R%(y[-1]-z[-1]).denominator==0]
   if not known_nonzero(grp,den):continue
   terms={norm(add(y,z,-1)) for y in row if y[:-1]!=z[:-1]}
   if not terms:return set()
   cand=set()
   for h in terms:
    for r in range(1,R+1):
     if R%r:continue
     seen=set()
     for j in range(1,r+1):
      if gcd(j,r)!=1 or j%gcd(den,r)in seen:continue
      seen.add(j%gcd(den,r))
      cand.add(h[:-1]+((h[-1]-F(j,r))%1,))
   if best is None or len(best)>len(cand):best=cand
   break
 return best

def run(L):
 d=len(L[0])-1;stats[d]+=1
 if any(not any(lin(e,L)) for e in forbid):return
 if expect and all(not any(lin(e,L))for e in expect):return
 if d==0:point(L);return
 # For 27 | N the grade modulo 9 remains true up to a unit.
 # Any difference of order dividing three has zero grade.
 if D==9 and E==1:
  for i in range(len(L)):
   if grade[i] and not any(L[i][:-1]) and 3%L[i][-1].denominator==0:return
   for j in range(i):
    if grade[i]!=grade[j] and L[i][:-1]==L[j][:-1] and 3%(L[i][-1]-L[j][-1]).denominator==0:return
 den=lcm(*(u[-1].denominator for u in L))
 rows=rowdata(L)
 if d==1 and (p==13 or D==9 and E==1) and line_dead(rows,den):return
 M=splitlow(rows,den)
 if M is None:M=fallback(rows,den)
 if M is None:
  unresolved.append((idx,grade,L,den,[sum(c%2 for c in row.values())for row in rows]))
  return
 for v in M:
  for z in cut(L,v):run(z)
def cases(D0,E0,p0,indices):
 global idx,B,P,grade,D,E,table,expect,forbid,pGrades,p,C,stats,unresolved,exclude_free,done,bad
 D,E,p=D0,E0,p0
 C=2*math.prod(t for t in primes if t<p)
 table=groups(D,[q for q in primes if E%q==0])
 done=set();bad=[];exclude_free=exclude([[int(i==j)for i in range(6)]for j in range(6)])
 for idx,B,P in unpack():
  if idx not in indices:continue
  stats=Counter();unresolved=[]
  z=next(i for i,u in enumerate(B)if gcd(u[-1],D)==1)
  x2,x3,y1,y2,y3,s=zip(*B)
  ext=[tuple(3*a for a in x)for x in [x2,x3]]+[add(add(x,y),y1,-1)for x,y in [(x2,y2),(x3,y3)]]
  pre=tuple(unit(i,len(B))for i in range(len(B)))
  Z=exclude(B)
  for v in it.product(range(D),repeat=len(B)-1):
   grade=v[:z]+(0,)+v[z:]
   j=(1-dot(s,grade))*pow(s[z],-1,D)%D
   grade=grade[:z]+(j,)+grade[z+1:]
   if (idx,D,E)==(10,9,1) and grade in [(0,1,0,0),(0,8,8,8)]:
    assert B==[[2,0,0,1,0,0],[0,1,0,0,0,1],[0,0,1,1,0,-2],[0,0,0,0,1,0]]
    assert max(e[1]for e,c in P)<9
    # These two grades are covered by the chart 10 algebraic certificate.
    continue
   pGrades=[dot(e,grade)%D for e,c in P]
   if D>3:
    cnt=[0]*D
    for (_,c),j in zip(P,pGrades):cnt[j]+=c%2
    if any(sum(cnt[k]for k,_ in K)==1 for K in table):continue
   forbid=[e for e in Z if dot(e,grade)%E==0]
   expect=ext if all(dot(e,grade)%E==0 for e in ext)else []
   run(pre)
  assert not unresolved and not bad,(D,E,p,idx,unresolved[:3],bad[:1])
 return (D,E,p,sorted(indices),len(done),max((n for n,x in done),default=0))

I=[[int(i==j)for i in range(6)]for j in range(6)]
def inc(B):
    x2,x3,y1,y2,y3,s=zip(*B)
    xx=((0,)*len(s),x2,x3);yy=(y1,y2,y3)
    A=[]
    def neg(v):return tuple(-k for k in v)
    for x,y in zip(xx,yy):
        t=add(y,s)
        A.append((
            [(neg(x),2),(neg(y),-1),(neg(t),-1)],
            [(y,1),(t,1),(x,-2)],
            [(add(x,y,-1),1),(add(x,t,-1),1),(add(y,x,-1),-1),(add(t,x,-1),-1)]))
    P=Counter()
    for j,(a,b,c) in enumerate(it.permutations(range(3))):
        sign=[1,-1,-1,1,1,-1][j]
        for (x,u),(y,v),(z,w)in it.product(A[0][a],A[1][b],A[2][c]):
            P[add(add(x,y),z)]+=sign*u*v*w
    return {v:c for v,c in P.items() if c}
def det(M):
    if not M:return 1
    return sum((-1)**i*a*det([r[:i]+r[i+1:] for r in M[1:]])for i,a in enumerate(M[0])if a)
def good_gcd(M):
    g=gcd(*(det(list(k))for k in it.combinations(list(zip(*M)),len(M))))
    return g>0 and (g&(g-1))==0
def cand(s):
    if not s:yield [];return
    for j in range(1,len(s)):
        for k in [-1,1]:
            for q in cand(s[1:j]+s[j+1:]):yield [add(s[0],s[j],k)]+q
def canonical():
    global C
    C=2
    Z=exclude(I)
    bases={}
    for i,B,u,sh,F in unravel():
        assert good_gcd(B)
        P={sh:u}
        for n,f in F:
            for _ in range(n):
                A=Counter()
                for v,c in P.items():
                    for z,k in f:A[add(v,z)]+=c*k
                P={v:c for v,c in A.items()if c}
            if len(f)==2:
                (v,c),(z,k)=f
                if c==k:continue
                assert c==-k
                t=add(v,z,-1)
                g,H=mat(t)
                assert (g&(g-1))==0
                W=exclude(B)
                assert any(all(dot(r,w)==0 for r in H[1:]) for w in W)
        assert inc(B)==P,(i,len(P),len(inc(B)))
        bases[i]=B
    print("All products",len(bases))
    x2,x3,y1,y2,y3,s=I
    xx=((0,)*6,x2,x3);yy=(y1,y2,y3);Y=add(add(y1,y2),y3)
    W=[add(add(add(x,y,2),Y,-1),add(add(x,y,2),Y,-1))for i,x in enumerate(xx)for j,y in enumerate(yy)if i!=j]
    W=[add(t,s,-1)for t in W]
    seen=set();count=0
    for eqs in cand(W):
        count+=1
        L=tuple(unit(i,6)for i in range(6))
        for h in eqs:
            p=lin(h,L)
            if any(p):
                g,H=mat(p[:-1])
                assert g&(g-1)==0
                L=next(cut(L,p))
        if any(not any(lin(e,L))for e in Z):continue
        G=[i for i,B in bases.items() if len(B)==len(L[0])-1 and all(dot(t,h)==0 for t in B for h in eqs)]
        assert G
        seen.update(G)
    print("all systems",count,len(seen))

    assert count==120 and len(bases)==30
    assert seen=={7}|{i for i,B,f in unpack()}
    assert sum(1 for _ in unpack())==len(seen)-1
def permrow(v,seq,flip):
 x=(0,v[0],v[1]); y=v[2:5]; s=v[5]
 a,b,c=seq; h=x[a]
 return (x[b]-h,x[c]-h)+tuple(y[i]-h+flip*s for i in seq)+((-s if flip else s),)

def contained(v,B):
 return all(not det(M) for M in it.combinations(list(zip(*B,v)),len(B)+1))
def reps():
 out={}
 for i,B,f in unpack():
  eq=[]
  for j,C in out.items():
   if len(C)!=len(B):continue
   for flip in [0]:
    for seq in it.permutations(range(3)):
     if all(contained(permrow(v,seq,flip),C)for v in B):
      eq.append((j,seq,flip))
  if not eq:out[i]=B
  print("matrix",i,eq[:1])
 return set(out)

class _Poly(dict):
    """Integral Laurent polynomials in x,t,y,z."""

    def __init__(self, value=0):
        if isinstance(value,int):
            value={(0,0,0,0):value}
        super().__init__((e,c) for e,c in value.items() if c)

    def __add__(self, other):
        r=dict(self)
        for e,c in _Poly(other).items():
            r[e]=r.get(e,0)+c
        return _Poly(r)

    __radd__=__add__

    def __neg__(self):
        return _Poly({e:-c for e,c in self.items()})

    def __sub__(self,other):
        return self+(-other)

    def __rsub__(self,other):
        return other+(-self)

    def __mul__(self,other):
        r={}
        for e,c in self.items():
            for f,d in _Poly(other).items():
                h=tuple(a+b for a,b in zip(e,f))
                r[h]=r.get(h,0)+c*d
        return _Poly(r)

    __rmul__=__mul__

    def __pow__(self,n):
        if n<0:
            e,c=next(iter(self.items()))
            assert len(self)==1 and abs(c)==1
            return _Poly({tuple(i*n for i in e):c**(-n)})
        q=_Poly(1)
        for _ in range(n):
            q=q*self
        return q

    def coeff(self,i,j):
        return _Poly({e[:i]+(0,)+e[i+1:]:c for e,c in self.items() if e[i]==j})

    def degree(self,i):
        return max((e[i] for e in self),default=-1)

    def subst(self,X):
        q=_Poly()
        for e,c in self.items():
            r=_Poly(c)
            for v,i in zip(X,e):
                r=r*v**i
            q=q+r
        return q

    def divz(self,monic):
        """Exact long division by a polynomial monic in z."""
        s=monic.degree(3)
        assert monic.coeff(3,s)==_Poly(1)
        z=_Poly({(0,0,0,1):1})
        p=self
        q=_Poly()
        while p.degree(3)>=s:
            d=p.degree(3)
            t=p.coeff(3,d)*z**(d-s)
            q=q+t
            p=p-t*monic
            assert p.degree(3)<d
        assert not p and q*monic==self
        return q

def _res(A,B,i):
    """Sylvester determinant in the i-th variable by subsets of columns."""
    m,n=A.degree(i),B.degree(i)
    assert m>0 and n>0
    assert all(e[i]>=0 for f in (A,B) for e in f)
    M=[]
    for f,d,k in ((A,m,n),(B,n,m)):
        v=[f.coeff(i,j) for j in range(d,-1,-1)]
        for r in range(k):
            M.append([0]*r+v+[0]*(k-1-r))
    D={0:_Poly(1)}
    for row in M:
        H={}
        for w,t in D.items():
            for j,c in enumerate(row):
                if not c or w&(1<<j):
                    continue
                v=w|(1<<j)
                a=t*c
                if (w>>(j+1)).bit_count()%2:
                    a=-a
                H[v]=H.get(v,_Poly())+a
        D=H
    return D[(1<<(m+n))-1]

def _coprime(A,B):
    # Both leading coefficients remain nonzero modulo the prime 101.
    def vec(P):
        assert all(i==j==l==0 and k>=0 for i,j,k,l in P)
        v=[P.get((0,0,k,0),0)%101 for k in range(1+P.degree(2))]
        assert v[-1]
        return v
    a,b=vec(A),vec(B)
    while b:
        while len(a)>=len(b):
            q=a[-1]*pow(b[-1],-1,101)%101
            n=len(a)-len(b)
            for j,t in enumerate(b):
                a[n+j]=(a[n+j]-q*t)%101
            while a and not a[-1]:
                a.pop()
        a,b=b,a
    return len(a)==1

def chart10(terms):
    if not __debug__:
        raise RuntimeError("Assertions required")
    F=_Poly()
    for e,c in terms:
        F=F+_Poly({tuple(e):c})
    assert len(F)==52 and F.degree(1)==3
    x,t,y,z=[_Poly({tuple(int(i==j) for i in range(4)):1}) for j in range(4)]
    assert F.subst((x,t,t*y**-1,t*z*y**-2))==t**4*y**-8*F
    Q=y**2+z**2-2*z
    Q1=y**-2+z**-2-2*z**-1
    R=y**2-2*y**4+2*y**2*z-2*y*z**2+z**2
    S=y**5-2*y**4+2*y**2*(z**2+z)-4*y*z**2+z**2
    a=x**2*Q-(x+1)*z**2*(y-1)
    b=y*z**2*Q1+x*(x+1)*(y-1)
    L=x**3*R+x*(x+1)*S+2*y*(y-1)*z**2
    assert F.coeff(1,0)==x*y**3*a
    assert F.coeff(1,1)==y*L
    assert b==x**2*y*z**2*a.subst((x**-1,t**-1,y**-1,z**-1))
    E=-y*z**2*Q1*((y-1)*z**2*R+Q*S)+2*y*(y-1)**2*z**2*Q
    assert (y-1)*Q*L==E+b*((y-1)*z**2*R+Q*S)+x*(y-1)*R*a
    P=_res(a,b,0)
    P1=(y**2*P).divz((z-y**2)**2)
    E1=(-y*E).divz((z-y)*(z-y**2)**2)
    J=8*y**8+56*y**7-193*y**6+92*y**5-76*y**4+136*y**3-128*y**2-48*y-16
    assert _res(P1,E1,3)==8*y**7*(y-1)**12*J
    assert _coprime(J,y**8*J.subst((x,t,y**-1,z)))
    return True


def check_case(v):
 return cases(*v)

if __name__=='__main__':
 import sys, multiprocessing
 canonical()
 A=reps()
 assert A=={3,4,8,10,11,12,19,28}
 assert chart10(next(f for i,B,f in unpack() if i==10))
 print("PASS chart 10 resultants and reciprocal gcd",flush=True)
 jobs=[(15,15,7,A),(15,3,5,A),(21,21,11,A),(21,3,7,A),(33,33,13,A),
       (33,3,11,A),(3,3,13,A),(9,9,5,A-{11}),(9,9,7,{11}),
       (45,45,7,{11}),(45,9,5,{11}),(9,1,3,A)]
 with multiprocessing.Pool(int(sys.argv[1]) if len(sys.argv)>1 else 4) as pool:
  for result in pool.imap_unordered(check_case,jobs):
   print('PASS',result,flush=True)
 print('PASS all U=0, odd N with 3 | N; including both chart 10 resultant grades.')

