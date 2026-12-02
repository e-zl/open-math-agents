// Independent witness reader. Recompute totients by factoring the two
// arguments, enumerate odd primes, and prove primality using Lucas's test.
use std::{collections::HashSet, env, fs};

fn prime_list(count: usize) -> Vec<u64> {
    let mut bound = 8 * count + 32;
    loop {
        // Index i represents the odd integer 2*i+1.
        let mut composite = vec![false; bound/2+1];
        let mut d = 3;
        while d*d <= bound {
            if !composite[d/2] {
                for i in (d*d/2..composite.len()).step_by(d) { composite[i] = true; }
            }
            d += 2;
        }
        let mut result = vec![2];
        for x in (3..=bound).step_by(2) {
            if !composite[x/2] { result.push(x as u64); }
        }
        if result.len() >= count { return result; }
        bound *= 2;
    }
}

fn factor_table(n: usize) -> Vec<u32> {
    let mut spf = vec![0; n+1];
    for p in 2..=n {
        if spf[p] != 0 { continue; }
        spf[p] = p as u32;
        if p > n/p { continue; }
        for m in (p*p..=n).step_by(p) {
            if spf[m] == 0 { spf[m] = p as u32; }
        }
    }
    spf
}

fn totient(mut x: usize, factors: &[u32]) -> usize {
    let mut value = x;
    while x > 1 {
        let d = factors[x] as usize;
        value = value/d*(d-1);
        while x % d == 0 { x /= d; }
    }
    value
}

fn power(mut base: u64, mut exponent: u64, modulus: u64) -> u64 {
    let mul = |x: u64, y: u64| ((x as u128*y as u128) % modulus as u128) as u64;
    let mut value = 1;
    while exponent > 0 {
        if exponent & 1 == 1 { value = mul(value, base); }
        exponent >>= 1;
        base = mul(base, base);
    }
    value
}

fn lucas(x: u64, primes: &[u64]) -> bool {
    if x < 3 { return x == 2; }
    if x % 2 == 0 { return false; }
    let mut rem = x-1;
    let mut divisors = Vec::new();
    assert!(primes.last().unwrap().pow(2) > rem);
    for &d in primes {
        if d*d > rem { break; }
        if rem % d == 0 {
            divisors.push(d);
            while rem % d == 0 { rem /= d; }
        }
    }
    if rem > 1 { divisors.push(rem); }
    // An element of exact multiplicative order x-1 implies phi(x) >= x-1.
    for g in 2..x.min(256) {
        if power(g,x-1,x) != 1 { return false; } // Fermat witness
        if divisors.iter().all(|&d| power(g,(x-1)/d,x) != 1) { return true; }
    }
    // Exact fallback if none of the tested bases generates the group.
    !primes.iter().take_while(|&&d| d*d <= x).any(|&d| x % d == 0)
}

fn main() {
    let args: Vec<_> = env::args().collect();
    assert_eq!(args.len(), 3, "verify LAST_N WITNESSES");
    let last: usize = args[1].parse().unwrap();
    assert!((85..=50_000_000).contains(&last));
    let data = fs::read(&args[2]).unwrap();
    assert_eq!(data.len(), 4*(last-84));
    let factors = factor_table(last);
    let primes = prime_list(last);
    let mut seen = HashSet::new();
    for (index, bytes) in data.chunks_exact(4).enumerate() {
        let n = 85+index;
        let k = u32::from_le_bytes(bytes.try_into().unwrap()) as usize;
        assert!(k > 0 && k <= n-3, "invalid summands at {n}");
        let p = (totient(k, &factors) + totient(n-k, &factors)/2 + 1) as u64;
        if seen.insert(p) {
            let nth = primes[p as usize-1];
            assert!(lucas(p, &primes) && lucas(nth-p+1, &primes) &&
                lucas((p*(p+1)).saturating_sub(nth), &primes), "invalid triple at {n}");
        }
    }
    println!("verified every n from 85 to {last}; {} distinct prime parameters", seen.len());
}
