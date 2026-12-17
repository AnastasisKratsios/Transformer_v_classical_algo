"""Check the exact-real closed forms on the paper's test grids at 100 digits.
This is a secondary numerical check, outside the Lean certificate.
It does not repeat the binary64 experiments or the original array evaluation.
"""
from mpmath import mp as m
m.dps=100
U=[m.mpf(i)/128 for i in range(129)]
tol=m.mpf(1)/20
sig=lambda t: 1/(1+m.exp(-t))
sw=lambda t:t*sig(t)
maxima=[]
for a in range(2,41,2):
    n=2**a
    A=32*n
    C=m.mpf(100*n)
    h=m.log(2)
    b=6*m.log(C)
    tau=C**-2
    depth=int(m.ceil(m.log(1+m.log(C,2),2)))
    def E(z):
        return C**6/h*(sw(z-b)-2*sw(z-b-h))
    def T(p,d=1/(m.mpf(128)*n*n)):
        L=n*p+m.log(A)
        return A*sig(-L/m.sqrt(1+d*d*L*L))
    F=lambda p:(1-p)**n
    rare=[t/(4*m.sqrt(n)) for t in U]
    R=max(abs(T(p)/F(p)-1) for p in rare)
    AZ=n*max(abs(T(p)-F(p)) for p in set(U).union(16*t/n for t in U if 16*t<=n))
    P=n*max(abs(sig(t/m.sqrt(1+8*t*t/n))-sig(t)) for t in U)
    assert R<=tol and AZ<=1 and P<=1
    assert max(abs(T(p,1)/F(p)-1) for p in rare)>tol
    passes=[j for j in range(a+1) if all(
        abs(max(0,1-2**(a-j)*p)**(2**j)/F(p)-1)<=tol for p in rare)]
    assert min(passes)==a-1
    S=[m.mpf(0)]*(depth+1)
    for t in U:
        p=t/2
        u=m.mpf(0)
        f=F(p)
        for j in range(depth+1):
            scale=m.sqrt(1+tau**2*(p*p+u*u)/3)
            v=u/scale
            S[j]=max(S[j],abs(E(-n*v)/f-1))
            if j<depth:
                u+=1-(E(v+tau*(1-p/scale))-E(v))/tau
    start=min(j for j in range(depth+1) if S[j]<=tol)
    assert S[depth]<=tol and S[depth//2]>tol
    assert start==depth-int(a!=24)
    row=(R,AZ,P,S[depth],S[start])
    maxima.append(row)
    print(a,depth,start,*[m.nstr(k,8) for k in row],flush=True)
for col in zip(*maxima):
    print('range',m.nstr(min(col),9),m.nstr(max(col),9))
for q in range(3,17):
    n=2**q
    for w in range(n+1):
        for x1 in (0,1):
            if w<x1 or w>n-1+x1: continue
            w0=(w+n*((1<<(q+1))-2)*x1)%(1<<(q+1))
            assert w==w0==sum(((w0>>j)&1)<<j for j in range(q+1))
    low=next(s for s in range(q+1) if n+1<=(1+s*(2*q+2)+s*(s+1))*2**s)
    print("grid",q,low,2*q+3)
print("Closed-form and digit checks passed.")
