use std::collections::BTreeSet;
use std::io;

fn squarefree(value: u64) -> bool {
    assert!(value > 0);
    let mut divisor = 2;
    while divisor <= value / divisor {
        if value % (divisor * divisor) == 0 {
            return false;
        }
        divisor += 1;
    }
    true
}

fn main() -> io::Result<()> {
    let table = std::fs::read_to_string("table.txt")?;
    let mut seen = BTreeSet::new();
    let mut sum = 0;
    let mut checked = 0;
    for line in table
        .lines()
        .filter(|line| !line.is_empty() && !line.starts_with('#'))
    {
        let mut fields = line.split_whitespace();
        let n: u64 = fields.next().unwrap().parse().unwrap();
        let expected: u64 = fields.next().unwrap().parse().unwrap();
        assert!(fields.next().is_none());
        assert_eq!(n, checked);
        let candidate = (1..)
            .find(|k| !seen.contains(k) && squarefree(sum + k))
            .unwrap();
        assert_eq!(candidate, expected);
        assert!(candidate <= 4 * (n + 1));
        assert!(seen.insert(candidate));
        sum += candidate;
        checked += 1;
        assert!(sum <= 2 * checked * (checked + 1));
    }
    let width = 4 * (checked + 1);
    let fresh: Vec<_> = (1..=width)
        .filter(|k| !seen.contains(k) && squarefree(sum + k))
        .collect();
    let bad = (1..=width).filter(|k| !squarefree(sum + k)).count();
    let first = *fresh.first().unwrap();
    println!("table entries replayed = {checked}");
    println!("next index = {checked}, old sum = {sum}, tested width = {width}");
    println!(
        "nonsquarefree offsets = {bad}, fresh squarefree offsets = {}",
        fresh.len()
    );
    println!(
        "first fresh squarefree offset = {first}, new sum = {}",
        sum + first
    );
    Ok(())
}
