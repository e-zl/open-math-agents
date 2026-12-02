"""Generate the Lean proofs from the explicit witnesses and prime ranks."""
from math import isqrt
from pathlib import Path
import sys

def choice(rows, indent):
    if len(rows)==1:
        name=rows[0][2]
        return indent+f'exact {name} (by omega) (by omega)'
    m=len(rows)//2
    boundary=rows[m][0]
    return (indent+f'by_cases h{boundary} : n < {boundary}\n'+
            indent+'· '+choice(rows[:m],indent+'  ').lstrip()+'\n'+
            indent+'· '+choice(rows[m:],indent+'  ').lstrip())

def generate(output, witnesses, rankfile):
    output.mkdir(parents=True,exist_ok=True)
    ks=[int(x) for x in witnesses.read_text().split()]
    rows=[tuple(map(int,x.split())) for x in rankfile.read_text().splitlines()]
    end=rows[-1][1]
    sieve=bytearray([1])*(end+1)
    sieve[:2]=bytes(2)
    for d in range(2,isqrt(end)+1):
        if sieve[d]: sieve[d*d::d]=bytes(1+(end-d*d)//d)
    ranks={r:q for q,r in rows}
    checkpoints=sorted(set(ranks)|set(range(160,end,160)))
    lines=['import ExtendedBase','namespace A235682Extended','open A235682Finite',
           'set_option maxRecDepth 200000','set_option maxHeartbeats 20000000',
           'theorem rank0 : Nat.count Nat.Prime 0=0 := Nat.count_zero _']
    modules=[]
    last,total=0,0
    for position in checkpoints:
        extra=sum(sieve[last:position])
        lines.append(f'theorem rank{position} : Nat.count Nat.Prime {position}={total+extra} :=\n'
                     f'  count_step (start:={last}) (len:={position-last}) (extra:={extra}) rank{last} (by decide +kernel)')
        total+=extra
        if position in ranks:
            q=ranks[position]
            assert sieve[position] and total==q-1
            lines.append(f'theorem good{q} : Good {q} := good_of_proofs (r:={position}) rank{position} (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)')
        if position//4000 > last//4000:
            name=f'RankBlock{len(modules):02}'
            (output/(name+'.lean')).write_text('\n\n'.join(lines)+'\nend A235682Extended\n')
            modules.append(name)
            lines=['import '+name,'namespace A235682Extended','open A235682Finite',
                   'set_option maxRecDepth 200000','set_option maxHeartbeats 20000000']
        last=position
    lines.append('def allowed : List ℕ := ['+','.join(str(q) for q,_ in rows)+']')
    lines.append('theorem allowed_sound (q : ℕ) (h : q ∈ allowed) : Good q := by\n'
                 '  simp only [allowed,List.mem_cons,List.not_mem_nil,or_false] at h\n'
                 '  rcases h with '+' | '.join('rfl' for _ in rows)+'\n'+
                 '\n'.join(f'  · exact good{q}' for q,_ in rows))
    lines.append('end A235682Extended')
    (output/'Ranks.lean').write_text('\n\n'.join(lines)+'\n')
    groups=[]
    last_n=len(ks)+84
    for i,start in enumerate(range(85,last_n+1,2048)):
        end_index=min(start+2048,last_n+1)
        group=f'Cases{i:02}'
        lines=['import Ranks','namespace A235682Extended','open OMA.S_oeis_a235682',
               'set_option maxRecDepth 200000','set_option maxHeartbeats 20000000']
        blocks=[]
        for a in range(start,end_index,16):
            b=min(a+16,end_index)
            values=','.join(map(str,ks[a-85:b-85]))
            name=f'b{a}'
            lines.append(f'private theorem {name} {{n : ℕ}} (lo : {a} ≤ n) (hi : n < {b}) : 0 < OMA.S_oeis_a235682.a n :=\n'
                         f'  many_sound (ks:=[{values}]) allowed_sound (by decide +kernel) lo hi')
            blocks.append((a,b,name))
        lines.append(f'theorem case{start} {{n : ℕ}} (lo : {start} ≤ n) (hi : n < {end_index}) : 0 < a n := by\n'+choice(blocks,'  '))
        groups.append((start,end_index,'case'+str(start),group))
        (output/(group+'.lean')).write_text('\n\n'.join(lines)+'\nend A235682Extended\n')
    text='\n'.join('import '+g for _,_,_,g in groups)+'\nnamespace A235682Extended\nopen OMA.S_oeis_a235682\n'
    text+=f'theorem bounded_tail {{n : ℕ}} (lo : 84 < n) (hi : n ≤ {last_n}) : 0 < a n := by\n'+choice(groups,'  ')
    text+='\n#print axioms bounded_tail\nend A235682Extended\n'
    (output/'CertifiedInterval.lean').write_text(text)

if __name__=='__main__': generate(*(Path(p) for p in sys.argv[1:]))
