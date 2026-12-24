import ShannonKEM.DecryptionFailures.OneBlock.Moments.Computation
/-! This file defines the computation `linesE`, which checks numerical side conditions and
tabulates, for each distance in a window, the moments of one inner block for the second polynomial.
The contribution of the linked pairs is recorded separately. The file contains only definitions. -/
noncomputable section
namespace ShannonKEM.Slots
open NoiseLaw NoiseLaw.Packed ShannonKEM.Tables.Metrics
variable {α : Type} (G b H : ℕ) (X Y : Src) (B : ℕ) (o : Hint)
/-- A `Tri` holds three expected counts for one distance: `n` counts the near pairs of symbols when
the noise is left out, `a` counts the near pairs of symbols that share a slot with the one numbered
0, and `q` counts the linked pairs, each of which consists of two pairs of symbols. -/
structure Tri where (n a q : ℕ)
/-- The sum of the tables for the three linked patterns in which the second inner message selects
slot 0 in `j` components. -/
def three (j e n : ℕ) (k : (ℕ → ℕ → V) → α) : α := shape G X Y B o j 0 1 (n * (G - j) * pairs b H j 1 e) fun Q =>
  shape G X Y B o j 1 0 (n * (G - j) * pairs b H 1 j e) fun R => shape G X Y B o j 1 1 (n * (G - j) * (G - j - 1) * pairs b H 1 (j + 1) e) fun S => k fun ε d => (Q ε d).add ((R ε d).add (S ε d))
/-- For each noise weight `d`, two tables of the linked second moment by the bound on the first
distance. The second distance is below `d` in one and below `d + 1` in the other. -/
def linked (e : ℕ) (k : (ℕ → V) → (ℕ → V) → α) : α := three G b H X Y B o 0 (e + o.r) 1 fun P => three G b H X Y B o 1 e G fun Q => X.tb 1 0 (1 * X.l + 1) o.r fun μ =>
  X.tb (G - 1) 0 o.t1 o.r fun g => Y.tb (G - 1) (o.t1 + 1) (o.t1 + 1) o.r2 fun β' => below Y B (G - 1) (o.t1 + 1) o.r1 (G * pairs b H 1 1 (e + o.r + o.r3)) fun β =>
  (fun (go : ℕ → ((ℕ → V) → α) → α) => go 0 fun p => go 1 (k p)) fun ε k => cross B (o.t1 + 1) 0 (1 * X.l + 1) (o.t0 - X.l) o.t1 μ (Q ε) fun Q =>
    X.had B 1 o.t1 o.r (fun j => g j * β' (j + ε - 1)) fun R => k fun d => ((P ε d).add (Q d)).add (cut B (1 * X.l + 1) (o.t1 + 1) (R d) β)
/-- The function `tri` passes two results to `k`: the `Tri` formed from digit `y` of the three
tables `β`, `a'` and `p`, and the table for all pairs, linked or not. -/
def tri (v : Win) (β a a' p : V) (y : ℕ) (k : Tri → V → Bool) : Bool := fv p fun p => force (dig v.B β.x y * 2 ^ (v.S - o.r1)) fun n => force (dig v.B a'.x y) fun m => force (dig v.B p.x y) fun q =>
  fv (p.add (β.mul (dig v.B a.x y / 2 ^ o.r1 + 1))) (k ⟨n, m, q⟩)
/-- Build the lines and the triples for `n` noise weights from `d` on, and pass them to `k`. Second
moments are included only from `o.t0` up to `o.t1`. -/
def eachE (v : Win) (β : V) (f : ℕ → ℕ) (a a' p q : ℕ → V) (n : ℕ) : ℕ → (List Line → (ℕ → Tri × Tri) → Bool) → Bool := n.rec (fun _ k => k [] fun _ => (⟨0, 0, 0⟩, ⟨0, 0, 0⟩)) fun _ go d k =>
  force (d + 1) fun d' => force (f d) fun f => fv (a' d) fun a' => fv ((a d).add a') fun a => cond (o.t0.ble d && d.blt o.t1)
    (tri o v β a a' (p d) d fun s p => tri o v β a a' (q d) d' fun t q => (a.c + p.c + q.c).blt (2 ^ v.B) && force (dig v.B p.x d + dig v.B q.x d') fun x => fv (p.add q) fun p =>
      go d' fun L e => k (⟨f, x, a, p, true⟩ :: L) fun i => cond (i.beq d) (s, t) (e i))
    (go d' fun L => k (⟨f, 0, a, ⟨0, 0⟩, false⟩ :: L))
/-- Check the side conditions, compute all lines and triples from the bounds `z` on the noise
weight, and pass them to `k`. -/
def linesE (h l s : ℕ) (z : List ℕ) (v : Win) (o : Hint) (k : List Line → (ℕ → Tri × Tri) → Bool) : Bool := (fun X Y => fits G b h l s z o.b0 &&
  decide ((v.d0 < v.d1 ∧ v.d1 < 1024 ∧ o.r + o.r + o.r1 ≤ v.S) ∧ h ≤ 2 * b ∧ 3 * o.r + o.r1 + o.r2 + o.r3 ≤ v.S ∧ l ≤ o.t0 ∧ v.d0 < o.t0 ∧ o.t0 < o.t1 ∧ o.t1 ≤ v.d1) &&
  first G b h X Y o v 0 fun f a => first G b h X Y o v 1 fun _ a' => below Y v.B G (o.t1 + 1) o.r1 (2 ^ h) fun β => linked G b h X Y v.B o (v.S - (3 * o.r + o.r1 + o.r2 + o.r3)) fun p q =>
    eachE o v β (fun d => f d * 2 ^ (v.S - o.r)) a a' p q (v.d1 + 1 - v.d0) v.d0 k) (noise o.b0 l s z) (coin o.b0 l)
end ShannonKEM.Slots
