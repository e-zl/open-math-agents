// Independent recurrence. Store holes below a moving frontier in sorted order.
// Store visited values in fixed-size pages. None of the C++ search code is used.
use std::collections::BTreeSet;
use std::io::{self, Write};

#[derive(Default)]
struct Vertices(Vec<Option<Box<[u64; 1024]>>>);
impl Vertices {
    fn seen(&self, x: u64) -> bool {
        self.0.get((x >> 16) as usize).and_then(Option::as_ref).is_some_and(|page|
            page[((x >> 6) & 1023) as usize] & (1 << (x & 63)) != 0)
    }
    fn visit(&mut self, x: u64) {
        let index = (x >> 16) as usize;
        if self.0.len() <= index { self.0.resize_with(index + 1, || None); }
        let page = self.0[index].get_or_insert_with(|| Box::new([0; 1024]));
        page[((x >> 6) & 1023) as usize] |= 1 << (x & 63);
    }
}
fn main() {
    let n: u64 = std::env::args().nth(1).unwrap().parse().unwrap();
    assert!(n <= 3_000_000_000);
    let summary = std::env::args().nth(2).is_some_and(|s| s == "--summary");
    let mut first_missing = 1u64;
    let (mut last_gap, mut cover_time, mut maximum, mut digest) = (0u64, 0u64, 0u64, 0u64);
    let mut out = io::BufWriter::new(io::stdout().lock());
    let mut holes = BTreeSet::<u64>::new();
    let mut frontier = 1;
    let mut seen = Vertices::default();
    let mut x = 0u64;
    seen.visit(x);
    if !summary { out.write_all(&x.to_le_bytes()).unwrap(); }
    for i in 1..=n {
        let (selected, next) = holes.iter().copied().chain(frontier..).find_map(|d| {
            let lower = x.checked_sub(d).filter(|&v| v > 0 && !seen.seen(v));
            lower.or_else(|| (!seen.seen(x+d)).then_some(x+d)).map(|v| (d, v))
        }).unwrap();
        if selected < frontier {
            assert!(holes.remove(&selected));
        } else {
            holes.extend(frontier..selected);
            frontier = selected + 1;
        }
        x = next;
        seen.visit(x);
        if summary {
            if x == first_missing {
                last_gap = x;
                cover_time = i;
                while seen.seen(first_missing) { first_missing += 1; }
            }
            maximum = maximum.max(x);
            digest = digest.wrapping_mul(1_000_000_007).wrapping_add(x);
            if i == n || [20_000,1_000_000,3_000_000,10_000_000,100_000_000,1_000_000_000,1_500_000_000,2_000_000_000].contains(&i) {
                writeln!(out, "{i} {x} {first_missing} {last_gap} {cover_time} {maximum} {digest}").unwrap();
                out.flush().unwrap();
            }
        } else { out.write_all(&x.to_le_bytes()).unwrap(); }
    }
    if summary && n == 0 { writeln!(out, "0 0 1 0 0 0 0").unwrap(); }
    out.flush().unwrap();
}
