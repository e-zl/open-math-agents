// Independent recurrence. Store holes below a moving frontier in sorted order.
// Store visited values in fixed-size pages. None of the C++ search code is used.
use std::collections::{BTreeSet, HashMap};
use std::io::{self, Write};

#[derive(Default)]
struct Vertices(HashMap<u64, Box<[u64; 1024]>>);
impl Vertices {
    fn seen(&self, x: u64) -> bool {
        self.0.get(&(x >> 16)).is_some_and(|page|
            page[((x >> 6) & 1023) as usize] & (1 << (x & 63)) != 0)
    }
    fn visit(&mut self, x: u64) {
        let page = self.0.entry(x >> 16).or_insert_with(|| Box::new([0; 1024]));
        page[((x >> 6) & 1023) as usize] |= 1 << (x & 63);
    }
}
fn main() {
    let n: u64 = std::env::args().nth(1).unwrap().parse().unwrap();
    assert!(n <= 3_000_000_000);
    let mut out = io::BufWriter::new(io::stdout().lock());
    let mut holes = BTreeSet::<u64>::new();
    let mut frontier = 1;
    let mut seen = Vertices::default();
    let mut x = 0u64;
    seen.visit(x);
    out.write_all(&x.to_le_bytes()).unwrap();
    for _ in 0..n {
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
        out.write_all(&x.to_le_bytes()).unwrap();
    }
    out.flush().unwrap();
}
