use super::*;

#[test]
fn shake256_of_nothing() {
    assert_eq!(hex(&Stream::new(vec![]).bytes(16)), "46b9dd2b0ba88d13233b3feb743eeb24");
}

#[test]
fn known_answers() {
    assert_eq!(include_str!("../KAT.txt").lines().count(), 7);
    for line in include_str!("../KAT.txt").lines() {
        let mut fields = line.split(' ');
        let (p, number) = (named(fields.next().unwrap()).unwrap(), fields.next().unwrap().parse().unwrap());
        assert_eq!(known_answer(p, number), line);
    }
}

#[test]
fn decoding_meets_its_threshold_exactly() {
    let (p, coins) = (&FULL, &mut Stream::new(b"threshold".to_vec()));
    for incorrect in 0..(p.j * p.j - p.coefficients).div_ceil(2) {
        for n in 0..30 {
            let correct = incorrect + p.coefficients - 1 + n % 3;
            let (secret, mut order): (_, Vec<usize>) = (p.polynomial(coins), (0..p.j * p.j).collect());
            order.sort_by_cached_key(|_| coins.word());
            let entry = |(x, &rank): (u32, &usize)| match Field::new(p.m).evaluate(&secret, x) {
                value if rank < correct => value,
                value if rank < correct + incorrect => (value + 1 + coins.below(p.m - 1)) % p.m,
                _ => p.m + coins.below(Q - p.m),
            };
            let (found, mask) = decode(p, &(0..).zip(&order).map(entry).collect::<Vec<_>>());
            assert_eq!(mask != 0 && found == secret, correct >= incorrect + p.coefficients);
        }
    }
}

#[test]
fn real_attempts_fail_exactly_when_simulated_ones_do() {
    let (p, mut seen) = (&Params { t: 71, ..TOY }, [0; 2]);
    for number in 0..200 {
        let (recipient, sender) = test_inputs(p, number);
        let a = attempt(p, &recipient, &sender);
        let coins = &mut p.hash(Label::SenderSecrets, &[&p.hash(Label::PublicKey, &[&a.pk]).bytes(64), &sender]);
        let secret = p.polynomial(coins);
        let lists = draw_lists(p, &mut p.hash(Label::RecipientSecrets, &[&recipient]));
        let (correct, incorrect) = count(p, &secret, &entries(p, &secret, &lists, &draw_lists(p, coins)));
        assert_eq!(a.agreed, correct >= incorrect + p.coefficients);
        seen[a.agreed as usize] += 1;
    }
    assert!(seen[0] > 20 && seen[1] > 20);
}

#[test]
fn the_parties_restart_until_they_agree() {
    assert!(exchanges(&Params { t: 74, ..TOY }, 25) > 25);
}

#[test]
fn the_parties_give_up() {
    let (p, (mut a, mut b)) = (&Params { k: 64, j: 2, ..TOY }, UnixStream::pair().unwrap());
    std::thread::scope(|s| {
        s.spawn(|| assert!(protocol::send(p, &mut b, &mut urandom()).is_err()));
        assert!(protocol::receive(p, &mut a, &mut urandom()).is_err());
    });
}

#[test]
fn a_changed_tag_or_length_is_rejected() {
    let (recipient, sender) = test_inputs(&TOY, 0);
    let a = attempt(&TOY, &recipient, &sender);
    assert!(a.agreed);
    let sk = || generate(&TOY, &recipient).1;
    for at in a.ct.len() - 66..a.ct.len() {
        let mut ct = a.ct.clone();
        ct[at] ^= 1 << (at % 8);
        assert_eq!(decapsulate_masked(sk(), &ct), (vec![0; 32], 0));
    }
    assert_eq!(decapsulate(sk(), &a.ct[1..]), Err(Failure::WrongLength));
}

/// About ten of these rows need a second redraw of one entry. Most are given too few padded redraws.
#[test]
fn secret_rows_equal_public_rows() {
    let a = matrix::Matrix::new(&FULL, &[0; 32]);
    let (mut x, mut y) = (vec![matrix::ZERO; 49], vec![matrix::ZERO; 49]);
    for row in 0..6000 {
        a.expand(|g| (row, g), &mut x);
        a.secret_row(row as u32, row % 4, &mut y);
        assert!(matrix::flat(&x) == matrix::flat(&y));
    }
    assert_eq!(matrix::redraws(49), 36);
}
