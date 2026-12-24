//! The space in which the prover walks.

use super::gauss::sample;
use crate::expand::Response;
use crate::hash::Stream;
use crate::keys::Secrets;
use crate::params::{KAPPA, RANKS, STRETCH_LAYERS, StretchLayer, TESTS};
use crate::ring::{self, DEGREE, Poly};
use crate::tables::{C_TAILS, Z_TAILS};

// Λᵢ = 1 + λᵢ² is the variance of a mask of layer i, in units of σ².
const LAMBDA_1: i64 = 26;
const LAMBDA_2: i64 = 101;
const _: () = assert!(STRETCH_LAYERS[0].mask_factor == 5 && STRETCH_LAYERS[1].mask_factor == 10);

/// The weights of the four parts in the inner product. Each is S divided by that part's variance,
/// where a state y is drawn with probability proportional to exp(−⟨y, y⟩/2S).
const WEIGHTS: [i64; 4] = [KAPPA as i64 * LAMBDA_1 * LAMBDA_2, LAMBDA_1 * LAMBDA_2, LAMBDA_2, LAMBDA_1];

/// A mask for each rounding in Stretch: m₁ and m₂.
#[derive(Clone)]
pub struct Masks(pub [Vec<Poly>; 2]);

/// (c, z, m₁, m₂): a response, and its masks.
#[derive(Clone)]
pub struct State {
    pub response: Response,
    pub masks: Masks,
}

fn draw_masks(layer: StretchLayer, coins: &mut Stream) -> Vec<Poly> {
    let rank = RANKS[layer.number] * (layer.digits as usize + 1);
    let mut masks = vec![[0; DEGREE]; rank];
    for k in 0..rank * DEGREE {
        let first = sample(&Z_TAILS, coins);
        let second = sample(&Z_TAILS, coins);
        let mask = first + layer.mask_factor * second;
        masks[k / DEGREE][k % DEGREE] = mask;
    }
    masks
}

fn concatenate(a: &[Poly], b: &[Poly]) -> Vec<Poly> {
    let mut both = a.to_vec();
    both.extend_from_slice(b);
    both
}

/// The second vector is ternary, so the sum fits 32 bits.
fn inner_product(a: &[Poly], b: &[Poly]) -> i64 {
    let mut sum = 0;
    for i in 0..a.len() {
        for n in 0..DEGREE {
            sum += a[i][n] * b[i][n];
        }
    }
    sum as i64
}

fn add_multiple(a: &mut [Poly], factor: i32, b: &[Poly]) {
    for i in 0..a.len() {
        for n in 0..DEGREE {
            a[i][n] += factor * b[i][n];
        }
    }
}

fn multiply_by_x(a: &mut [Poly]) {
    for i in 0..a.len() {
        ring::multiply_by_x(&mut a[i]);
    }
}

impl State {
    /// A Gaussian state whose c is even.
    pub fn draw(coins: &mut Stream) -> Self {
        let mut c = [0; DEGREE];
        for j in 0..TESTS {
            c[j] = 2 * sample(&C_TAILS, coins);
        }
        let mut z = vec![[0; DEGREE]; RANKS[0]];
        for k in 0..RANKS[0] * DEGREE {
            z[k / DEGREE][k % DEGREE] = sample(&Z_TAILS, coins);
        }
        let first = draw_masks(STRETCH_LAYERS[0], coins);
        let second = draw_masks(STRETCH_LAYERS[1], coins);
        Self { response: Response { c, z }, masks: Masks([first, second]) }
    }

    /// The move V = (1, s₀, (e₁, s₁), (e₂, s₂)).
    ///
    /// Its masks cancel what the noise would do to the roundings. So adding γ·V to a state adds
    /// exactly γ·s₂ to the result of Stretch (proofs.md, Lemma 3).
    pub fn movement(secrets: &Secrets) -> Self {
        let mut c = [0; DEGREE];
        c[0] = 1;
        let first = concatenate(&secrets.e[0], &secrets.s[1]);
        let second = concatenate(&secrets.e[1], &secrets.s[2]);
        Self { response: Response { c, z: secrets.s[0].to_vec() }, masks: Masks([first, second]) }
    }

    /// ⟨self, movement⟩.
    pub fn inner_product(&self, movement: &Self) -> i64 {
        WEIGHTS[0] * inner_product(&[self.response.c], &[movement.response.c])
            + WEIGHTS[1] * inner_product(&self.response.z, &movement.response.z)
            + WEIGHTS[2] * inner_product(&self.masks.0[0], &movement.masks.0[0])
            + WEIGHTS[3] * inner_product(&self.masks.0[1], &movement.masks.0[1])
    }

    pub fn add_multiple(&mut self, factor: i32, movement: &Self) {
        for n in 0..DEGREE {
            self.response.c[n] += factor * movement.response.c[n];
        }
        add_multiple(&mut self.response.z, factor, &movement.response.z);
        add_multiple(&mut self.masks.0[0], factor, &movement.masks.0[0]);
        add_multiple(&mut self.masks.0[1], factor, &movement.masks.0[1]);
    }

    pub fn multiply_by_x(&mut self) {
        ring::multiply_by_x(&mut self.response.c);
        multiply_by_x(&mut self.response.z);
        multiply_by_x(&mut self.masks.0[0]);
        multiply_by_x(&mut self.masks.0[1]);
    }
}
