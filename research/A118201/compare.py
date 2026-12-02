"""Compare every little-endian uint64 from two independent implementations."""
from pathlib import Path
import hashlib
import subprocess
import sys

n = int(sys.argv[1])
cpp, rust = (str(Path(p).resolve()) for p in sys.argv[2:4])
digest = hashlib.sha256()
size = 8 * (n + 1)
with subprocess.Popen([cpp, str(n), "--binary"], stdout=subprocess.PIPE) as a, \
     subprocess.Popen([rust, str(n)], stdout=subprocess.PIPE) as b:
    for start in range(0, size, 1 << 18):
        count = min(1 << 18, size - start)
        left, right = a.stdout.read(count), b.stdout.read(count)
        if len(left) != count or left != right:
            raise ValueError(f"sequence mismatch at or after index {start // 8}")
        digest.update(left)
    if a.stdout.read(1) or b.stdout.read(1) or a.wait() or b.wait():
        raise ValueError("extra terms or nonzero exit")
print(f"indices 0..{n} agree term by term; SHA-256 {digest.hexdigest()}")
