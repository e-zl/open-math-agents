"""Independently reproduce the width-3511² seven-term orbit using Python integers."""
from hashlib import sha256

P = 3511
K = P*P
R = 1755
T = (2**R-1)//7

def jump(word, width, exponent):
    """The advancing bit at position i reads the old bit at i+1 (cyclically)."""
    mask = (1 << width) - 1
    shift = 1
    while exponent:
        if exponent & 1:
            wrap = (word & ((1 << shift)-1)) << (width-shift)
            word ^= (word >> shift) | wrap
        exponent >>= 1
        shift = 2 * shift % width
    return word & mask

def verify():
    for k in (3,5,7):
        mask = (1 << k)-1
        for x in range(1<<k):
            v=x
            for s in range(18):
                assert jump(x,k,s)==v
                v ^= (v >> 1) | ((v & 1) << (k-1))
                assert v<=mask
    assert 7*T + 1 == 2**R
    assert pow(2,R,K)==1
    w=3
    total=0
    expected=(2,6161708,6160082,6164990,6165800,6165534,6160676)
    for j,count in enumerate(expected):
        assert w.bit_count()==count
        assert bool((w >> 3) & 1)==(j==2)
        total ^= w
        w=jump(w,K,T)
    assert w==3 and total.bit_count()==6157248 and jump(total,K,T)==total
    assert jump(3,K,2*T)!=3
    print('width',K,'fixed configuration weight',total.bit_count())
    print('SHA-256 of the fixed vector (little-endian, padded to the width)',
          sha256(total.to_bytes((K+7)//8,'little')).hexdigest())
if __name__ == '__main__':
    verify()
