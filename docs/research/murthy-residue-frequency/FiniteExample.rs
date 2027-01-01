fn main() {
    let squares = [4, 9, 25];
    let modulus = 900;
    let shift = 801;
    let states: Vec<_> = (0..modulus)
        .filter(|&state| squares.iter().all(|&square| state % square != 0))
        .filter(|&state| squares.iter().any(|&square| (state + 1) % square == 0))
        .filter(|&state| squares.iter().any(|&square| (state + square - 1) % square == 0))
        .collect();
    let first = 17;
    assert!(states.contains(&first));
    assert!(squares.iter().all(|&square| (first + shift) % square != 0));
    let transitions = states
        .iter()
        .filter(|&&state| states.binary_search(&((state + shift) % modulus)).is_ok())
        .count();
    assert_eq!(states.len(), 64);
    assert_eq!(transitions, 0);
    println!("P={modulus} r=1 states={} s={first} d={shift} transitions={transitions}", states.len());
}
