"""
Young's median incidence problem. Exact verifier of the new range 5 | N, 3 does not divide N.
Python 3.10+ standard library. Run without -O.
This is a paper proof certificate. No network or data files are used.

The numerical data below are an encoding of the 30 factorizations in
i-qedaudit, Young's polygon-median formula at orders coprime to fifteen,
https://github.com/i-qedaudit/open-math-agents/blob/395338e4c0eb0b7244404c78ec5be755eb26c12b/research/YoungOddTorsion/pencil-factors.json
(original Git blob 1dbd83e2d9e8c4f6842a31e55a1d614eaf6846aa).
Every product and the coverage of the 120 matching systems are checked in canonical.
The new projection at the prime five and its binary branch reductions are implemented here.
The original target is https://oeis.org/A320422. See the companion proof for the geometry.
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
def rowdata(L):
        grouped=[Counter()for _ in range(pr)]
        for (e,c),j in zip(P,pGrades):
            grouped[j][lin(e,L)]+=c
        rows=grouped if typ==2 else [diff(a,b)for a,b in it.combinations(grouped,2)]
        return [{w:c for w,c in row.items()if c}for row in rows if any(row.values())]
def diff(x,y):
    z=x.copy();z.subtract(y);return z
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
            if all(pow(w,i,q)!=1 for i in range(1,N)if N%i==0):
                return q,w
    raise ArithmeticError(N)
def point(L):
    d=lcm(*(u[-1].denominator for u in L))
    vec=[int(u[-1]*d)for u in L]
    if typ==1:
        vec=[v*pr+d*g for v,g in zip(vec,grade)]
        d*=pr
    co=[dot(v,vec)%d for v in zip(*B)]
    g=gcd(d,*co);N=d//g;co=[j//g for j in co]
    if N<=1 or N%pr or (typ==1)!=(N%(pr*pr)!=0) or gcd(N,co[-1])>1:return
    inv=pow(co[-1],-1,N)
    X=tuple(j*inv%N for j in co)
    if (N,X) in done:return
    u,v,x,y,z,s=X
    if any(dot(e,X)%N==0 for e in exclude_free):return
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
def run(L):
    d=len(L[0])-1;stats[d]+=1
    if any(not any(lin(e,L)) for e in forbid):return
    if d==0:point(L);return
    D=lcm(*(u[-1].denominator for u in L))
    rows=rowdata(L)
    M=splitlow(rows,D)
    if M is None:
        unresolved.append((idx,grade,typ,L,D,[len(row)for row in rows]))
        return
    for v in M:
        for z in cut(L,v):run(z)
def census(indices):
    global idx,B,P,grade,pr,typ,forbid,pGrades,p,C,stats,unresolved,exclude_free,done,bad
    pr=5;done=set();bad=[];exclude_free=exclude([[int(i==j)for i in range(6)]for j in range(6)])
    for idx,B,P in unpack():
        if idx not in indices:continue
        stats=Counter();unresolved=[]
        for grade in it.product(range(pr),repeat=len(B)):
            if sum(x*b[-1] for x,b in zip(grade,B))%pr!=1:continue
            pGrades=[dot(e,grade)%pr for e,c in P]
            for typ in (1,2):
                C=2*3*(pr if typ==1 else 1);p=7 if typ==1 else 5
                forbid=[e for e in exclude(B)if typ==2 or dot(e,grade)%pr==0]
                run(tuple(unit(i,len(B))for i in range(len(B))))
        print(idx,dict(stats),len(unresolved),len(done),len(bad),flush=True)
        assert not unresolved and not bad
    print("max",max(n for n,x in done),"bad",bad[:14])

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

canonical()
census(range(30))
print("PASS all odd orders divisible by 5 and coprime to 3")

