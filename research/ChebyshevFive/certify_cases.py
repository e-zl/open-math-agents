"""Generate small, independently compilable Lean goals for the residue test."""
from pathlib import Path
from itertools import product
from math import isqrt
import argparse


def primes_through(bound):
    return [p for p in range(5,bound+1) if all(p % q for q in range(2,isqrt(p)+1))]


def combine(names):
    if len(names)==1:
        return names[0]
    half=len(names)//2
    return f'(join_blocks {combine(names[:half])} {combine(names[half:])})'


def module(dest, name, imports, declarations):
    source=''.join(f'import {dep}\n' for dep in imports)
    source+='\nnamespace ChebyshevFive\n\n'
    for declaration in declarations:
        source+='set_option maxRecDepth 50000 in\nset_option maxHeartbeats 3000000 in\n'+declaration+'\n\n'
    (dest/f'{name}.lean').write_text(source+'end ChebyshevFive\n')
    return name


def generate(dest, bound):
    third_block_length=96
    blocks_per_module=5
    build_order=[]
    ps=primes_through(bound)
    for p in ps:
        name=f'Residue{p}'
        if p<29:
            build_order.append(module(dest,name,['ResidueFive'],
                [f'theorem residue_{p} : checkResidues {p} := by decide +kernel']))
            continue
        leaves=[]
        all_signs=[]
        for a,b in product((1,-1),repeat=2):
            code=''.join('P' if x==1 else 'M' for x in (a,b))
            aa,bb=('1' if x==1 else '(-1)' for x in (a,b))
            hard = {s for s in primes_through(4*p+1) if p<s
                    and a!=b and (3*p*s+1)//abs(a*s+b*p)>s+150}
            ends=sorted({p,4*p+1} | {x for s in hard for x in (s-1,s)})
            blocks=[]
            for i,(lo,hi) in enumerate(zip(ends,ends[1:])):
                leaf=f'{name}{code}{i}'
                th=f'block_{p}_{code}_{i}'
                prefix=f'signedBlock {p} {aa} {bb} {lo} {hi}'
                if hi in hard and lo==hi-1:
                    last=(3*p*hi+1)//abs(a*hi+b*p)
                    parts=[]
                    imports=[]
                    statements=[]
                    starts=range(hi,last,third_block_length)
                    for j,start in enumerate(starts):
                        stop=min(last,start+third_block_length)
                        term=f'third_{p}_{code}_{hi}_{j}'
                        stmt=f'theorem {term} : thirdBlock {p} {hi} {aa} {bb} {start} {stop} := by decide +kernel'
                        statements.append(stmt)
                        parts.append(term)
                        if len(statements)==blocks_per_module or j+1==len(starts):
                            part=f'{leaf}T{j//blocks_per_module}'
                            build_order.append(module(dest,part,['SignBlocks'],statements))
                            imports.append(part)
                            statements=[]
                    stmt=f'theorem {th} : {prefix} :=\n  single_second (finish_third (by decide +kernel) {combine(parts)})'
                    build_order.append(module(dest,leaf,imports,[stmt]))
                else:
                    stmt=f'theorem {th} : {prefix} := by decide +kernel'
                    build_order.append(module(dest,leaf,['SignBlocks'],[stmt]))
                leaves.append(leaf)
                blocks.append(th)
            all_signs.append(combine(blocks))
        build_order.append(module(dest,name,leaves,[
            f'theorem residue_{p} : checkResidues {p} :=\n  assemble_signs {p}\n    '+ '\n    '.join(all_signs)]))
    members=' ∨ '.join(f'k.val={p}' for p in ps)
    cases='|'.join(f'h' for _ in ps)
    proof=f'''theorem exclude_by_residues {{p s t u v : ℕ}}
    (hp : p.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime) (hv : v.Prime)
    (hmin : 5≤p) (hmax : p≤{bound}) (hps : p<s) (hst : s<t) (htu : t<u) (huv : u<v) :
    ¬ Pass (p*s*t*u*v) := by
  have finite : ∀ k : Fin {bound+1}, k.val.Prime → 5≤k.val → {members} := by decide +kernel
  rcases finite ⟨p,by omega⟩ hp hmin with {cases}
  all_goals change p=_ at h; subst p
'''
    proof+='\n'.join(f'  · exact no_five_residues residue_{p} hp hs ht hu hv hmin hps hst htu huv' for p in ps)
    build_order.append(module(dest,'CertifiedResidues',[f'Residue{p}' for p in ps],[proof]))
    return build_order


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory',type=Path)
    parser.add_argument('--through',type=int,required=True)
    args=parser.parse_args()
    args.directory.mkdir(parents=True,exist_ok=True)
    print('\n'.join(generate(args.directory,args.through)))
