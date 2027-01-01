use std::collections::BTreeMap;

fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let remainder = a % b;
        a = b;
        b = remainder;
    }
    a
}

fn mobius(mut d: u64) -> i64 {
    let mut sign = 1;
    let mut p = 2;
    while p <= d / p {
        if d % p == 0 {
            d /= p;
            if d % p == 0 {
                return 0;
            }
            sign = -sign;
        }
        p += 1;
    }
    if d > 1 {
        sign = -sign;
    }
    sign
}

fn squarefree(value: u64) -> bool {
    let mut divisor = 2;
    while divisor <= value / divisor {
        if value % (divisor * divisor) == 0 {
            return false;
        }
        divisor += 1;
    }
    true
}

fn direct_counts(start: u64, width: u64, modulus: u64) -> Vec<i64> {
    let mut counts = vec![0; modulus as usize];
    for offset in 1..=width {
        if squarefree(start + offset) {
            counts[(offset % modulus) as usize] += 1;
        }
    }
    counts
}

// Count the compatible residue class for each square divisor, then sum
// the Möbius weights. The least positive offset represents residue zero.
fn mobius_counts(start: u64, width: u64, modulus: u64) -> Vec<i64> {
    let mut counts = vec![0; modulus as usize];
    let mut d = 1;
    while d <= (start + width) / d {
        let weight = mobius(d);
        let square = d * d;
        let common = gcd(modulus, square);
        let period = (modulus / common) * square;
        let mut multiple = (start / square + 1) * square;
        if weight != 0 {
            while multiple <= start + width && multiple - start <= period {
                let offset = multiple - start;
                counts[(offset % modulus) as usize] +=
                    weight * (1 + (width - offset) / period) as i64;
                multiple += square;
            }
        }
        d += 1;
    }
    counts
}

fn admissible(value: u64, modulus: u64) -> bool {
    let mut divisor = 2;
    while divisor <= modulus / divisor {
        let square = divisor * divisor;
        if modulus % square == 0 && value % square == 0 {
            return false;
        }
        divisor += 1;
    }
    true
}

fn main() {
    let moduli = [4, 6, 18, 36, 45, 72, 100, 300, 900, 12100];
    let windows = [(113, 20), (2048, 41), (16391, 133), (68057, 241), (265225, 511)];
    let mut checked = 0;
    let mut blocked = 0;
    let mut smallest_counts = BTreeMap::new();
    for modulus in moduli {
        for (start, width) in windows {
            let direct = direct_counts(start, width, modulus);
            let sieve = mobius_counts(start, width, modulus);
            assert_eq!(direct, sieve, "modulus={modulus}, start={start}, width={width}");
            checked += direct.len();
            for (residue, &count) in direct.iter().enumerate() {
                if !admissible(start + residue as u64, modulus) {
                    assert_eq!(count, 0, "fixed square obstruction");
                    blocked += 1;
                }
            }
            if start == 113 && modulus <= 6 {
                smallest_counts.insert(modulus, direct);
            }
        }
    }
    for (modulus, counts) in smallest_counts {
        println!("start=113 width=20 modulus={modulus} counts={counts:?}");
    }
    println!(
        "matched {checked} residue counts across 50 windows; all {blocked} fixed-square obstructions gave zero"
    );
}
