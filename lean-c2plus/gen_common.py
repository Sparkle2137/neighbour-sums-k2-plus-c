ENDS={0:(4,10,6,8),1:(5,11,9,7)}
CT={(0,1,2,0):0,(0,2,1,0):1,(1,0,0,2):2,(2,0,0,1):3}
def digits(s): a,k=s.split(' '); return int(a),[ord(c)-48 for c in k.strip()]
def decode(a,ks):
    z=a;o=[z]
    for k in ks: z=2*k*k-z;o.append(z)
    return o
def encQ(par,ps):
    """ps: four (start, digits) for (0,0),(1,0),(0,1),(1,1)  ->  number D of chkQ"""
    P,Q,P2,Q2=ENDS[par];ty=[]
    for a,ks in ps: ty.append({(P,Q):0,(P,P2):1,(Q,Q2):2}[(a,decode(a,ks)[-1])])
    seq=ps[3][1]+ps[0][1]+ps[1][1]+ps[2][1]
    b=''.join(format(d,'05b') for d in reversed(seq))+format(CT[tuple(ty)],'02b')
    return hex(int(b,2))
