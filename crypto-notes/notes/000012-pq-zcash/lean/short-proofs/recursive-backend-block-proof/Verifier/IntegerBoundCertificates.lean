import Verifier.ImageParser
import Verifier.BinaryFieldArithmetic
/-! The loader's bounds in integers: moduli, query rounds, the Johnson level. Pin and γ rounds: kernel rows. Errors are in units of 2^-256, rounded up. -/
namespace TerminalVerifier
def cdiv (a b : Nat) : Nat := (a + b - 1) / b
/-- least y with x ≤ y^e (x < 2^(400 e)) -/
def croot (e x : Nat) : Nat := (400).fold (fun i _ y => let t := y + 2 ^ (399 - i); if t ^ e < x then t else y) 0 + 1
def hits (a n q : Nat) : Nat := cdiv (2 ^ 256 * q.fold (fun j _ x => x * (a - 1 - j)) 1) (q.fold (fun j _ x => x * (n - j)) 1)
def certOk (p : Par) : Bool := let ok := fun e t => decide (e * (if t = 0 then 2 ^ 64 else t) * 2 ^ p.g.i "lam" < 2 ^ 320)
  p.ly.toList.zipIdx.all fun (y, j) => let n := fun s => ((y.v s).map ((if j + 1 = p.ly.size then 2 else 5) ^ min · 32)).sum
    let t := y.i "t" / (if y.i "mp" = 1 then y.i "D" else 1); let a := y.i "a"; let k := y.i "jk"; let a0 := y.i "ja0"; let d := y.i "jd"; let D := y.i "jD"
    let ar := y.v "ja"; let N := n "jdep"; let nu := k + (ar.map (· - 1)).sum
    decide (y.i "q" < a ∧ a + 2 * y.i "t" + 9 ≤ n "dep" ∧ y.i "q" ≤ 48 ∧ t < 4096) && (y.v "m0").all (2 * · < t) && irr t ((y.v "m0").foldl (· ^^^ 2 ^ ·) 1) &&
    ok (hits a (n "dep") (y.i "q")) (y.i "thrq") && (y.i "jc" = 0 ||
      decide (N < 2 ^ 32 ∧ 1 ≤ y.i "jq" ∧ y.i "jq" < min k 100 ∧ 1 ≤ d ∧ 64 ≤ D ∧ N * (k - 1) < a0 * a0 ∧ k + ar.length * d ≤ a0 ∧ a0 + ar.length * d ≤ N ∧ y.i "jnp" ≤ 32) &&
      ar.all (· ≤ 16) && ok (hits (a0 + ar.length * d) N (y.i "jq") + 2 ^ 128 + 2 ^ (256 - y.i "s")) (y.i "thrjq") &&
      let r := ar.zipIdx.foldr (fun (w, i) (th, b) => (th + croot (i + 1) (cdiv ((2 ^ 128 * N * (a0 - k + 1)) ^ (w + 1) * nu ^ y.i "jnp" * 2 ^ (256 * (i + 1)))
        (((a0 * a0 - N * (k - 1)) * (D - w)) ^ (w + 1) * (2 ^ 128 - 2 ^ 33) ^ y.i "jnp")),
        b && ok (cdiv (((w - 1) * (N + 2 * d) + D * d) * 2 ^ 128) d + th) (y.i "thrjf"))) (0, true)
      r.2 && ok r.1 (y.i "thrjp"))
end TerminalVerifier
