use std::{env,fs};

fn factors(n:usize)->Vec<u32>{
    let mut table=vec![0; n+1];
    for p in 2..=n {
        if table[p]!=0 {continue}
        table[p]=p as u32;
        if p<=n/p {for t in (p*p..=n).step_by(p) {if table[t]==0 {table[t]=p as u32;}}}
    }
    table
}
fn collect(mut n:usize, table:&[u32], dst:&mut Vec<u64>){
    while n>1 {
        let d=table[n] as usize;
        if !dst.contains(&(d as u64)) {dst.push(d as u64)}
        while n%d==0 {n/=d;}
    }
}
fn pow(mut a:u64,mut e:u64,m:u64)->u64{
    let mut r=1;
    while e!=0 {
        if e&1!=0 {r=((r as u128*a as u128)%m as u128) as u64;}
        a=((a as u128*a as u128)%m as u128) as u64;
        e>>=1;
    }
    r
}
fn trial(x:u64,ps:&[u32])->bool{
    for &d in ps{
        let d=d as u64;
        if d*d>x {return true}
        if x%d==0 {return false}
    }
    assert!((ps.last().unwrap().to_owned() as u64 + 1).pow(2)>x);
    true
}
fn main(){
    let a:Vec<_>=env::args().collect();
    assert_eq!(a.len(),3,"verify LAST_N WITNESSES");
    let last:usize=a[1].parse().unwrap();
    assert!((10000..=10000000).contains(&last));
    let bytes=fs::read(&a[2]).unwrap();
    assert_eq!(bytes.len(),4*(last-1));
    let spf=factors(last);
    let primes:Vec<_>=(2..=last).filter(|&i|spf[i] as usize==i).map(|x|x as u32).collect();
    let mut divisors=Vec::new();
    let mut high=0;
    let mut first=0;
    for (i,b) in bytes.chunks_exact(4).enumerate(){
        let n=i+2;
        let p=u32::from_le_bytes(b.try_into().unwrap()) as usize;
        assert!(p>=2 && p<=n && spf[p] as usize==p);
        let q=(p as u64-1)*n as u64+1;
        divisors.clear();
        collect(p-1,&spf,&mut divisors);
        collect(n,&spf,&mut divisors);
        // Exhibit order q-1 using the complete prime factors of (p-1)n.
        let mut verified=false;
        for g in 2..q.min(128) {
            assert_eq!(pow(g,q-1,q),1,"composite at {n}");
            if divisors.iter().all(|d| pow(g,(q-1)/d,q)!=1) { verified=true;break }
        }
        assert!(verified || trial(q,&primes),"composite at {n}");
        for &r in primes.iter().take_while(|&&r| (r as usize)<p) {
            assert!(!trial((r as u64-1)*n as u64+1,&primes),"smaller witness at {n}");
        }
        if p>high {high=p;first=n;}
    }
    println!("all least witnesses checked at 2..{last}; maximum {high} first at {first}");
}
