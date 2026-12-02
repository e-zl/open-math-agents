"""Generate Lean checkpoint equalities for the literal greedy walk."""
from pathlib import Path
import argparse

def state(x, vs, ds, lower):
    return f'⟨{x}, 0x{vs:x}, 0x{ds:x}, {lower}⟩'

def generate(out, steps, chunk, bound):
    x, vs, ds, lower = 0, 1, 0, 1
    text = ['import Bounds', '', 'namespace A118201Certificate', 'open OMA.S_oeis_a118201',
            '', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 20000000',
            '', 'def s0 : State := initial',
            'theorem v0 {a : Nat → Nat} (ha : IsA118201 a) : Valid s0 a 0 := initial_valid ha', '']
    for i in range(1, steps+1):
        while ds >> lower & 1:
            lower += 1
        d = lower
        while True:
            if not (ds >> d & 1):
                if d < x and not (vs >> (x - d) & 1):
                    x -= d
                    break
                if not (vs >> (x + d) & 1):
                    x += d
                    break
            d += 1
        vs |= 1 << x
        ds |= 1 << d
        if i % chunk == 0 or i == steps:
            prev = (i-1) // chunk * chunk
            text.extend([f'def s{i} : State := {state(x, vs, ds, lower)}',
                f'theorem link{i} : run {prev} s{prev} {i-prev} = some s{i} := by decide +kernel',
                f'theorem v{i} {{a : Nat → Nat}} (ha : IsA118201 a) : Valid s{i} a {i} :=',
                f'  run_valid ha (v{prev} ha) link{i}', ''])
    text.extend([f'theorem covers_{bound} {{a : Nat → Nat}} (ha : IsA118201 a) {{k : Nat}} (hk : k ≤ {bound}) :',
                f'    ∃ i ≤ {steps}, a i = k :=',
                f'  covered_of_valid (v{steps} ha) (bound := {bound}) (by decide +kernel) hk', '',
                'end A118201Certificate'])
    out.write_text('\n'.join(text)+'\n')

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('out', type=Path)
    parser.add_argument('steps', type=int)
    parser.add_argument('chunk', type=int)
    parser.add_argument('bound', type=int)
    opts = parser.parse_args()
    generate(opts.out, opts.steps, opts.chunk, opts.bound)
