"""Check a binary witness for each integer 101..N using a linear totient sieve."""
from array import array
from hashlib import sha256
from math import isqrt
from pathlib import Path
import sys

def verify(path, expected_limit):
    raw=path.read_bytes()
    witness=array("I")
    if witness.itemsize != 4 or len(raw) != 4*(expected_limit-100) or expected_limit < 101:
        raise ValueError("expected one little-endian uint32 per integer from 101 to the requested limit")
    witness.frombytes(raw)
    if sys.byteorder!='little': witness.byteswap()
    limit=len(witness)+100
    phi=array('I',[0])*(limit+1)
    phi[1]=1
    primes=array('I')
    for i in range(2,limit+1):
        if phi[i]==0:
            phi[i]=i-1
            primes.append(i)
        for p in primes:
            j=i*p
            if j>limit:break
            if i%p==0:
                phi[j]=phi[i]*p
                break
            phi[j]=phi[i]*(p-1)
    peak=max(witness); npeak=101+witness.index(peak)
    for n,k in enumerate(witness,101):
        if not 0<k<n:
            raise ValueError((n,k))
        s=phi[k]+phi[n-k]
        if isqrt(4*s+1)**2!=4*s+1:
            raise ValueError((n,k,s))
    for k in range(1,peak):
        s=phi[k]+phi[npeak-k]
        if isqrt(4*s+1)**2==4*s+1:raise ValueError(('earlier witness',npeak,k))
    print(f'{len(witness)} verified witnesses for 101..{limit}. Largest stored k {peak} at {npeak}.')
    print(f'SHA-256 {sha256(raw).hexdigest()}')
if __name__=='__main__':verify(Path(sys.argv[1]), int(sys.argv[2]))
