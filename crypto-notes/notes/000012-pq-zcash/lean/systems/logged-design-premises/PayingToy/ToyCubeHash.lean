import PayingToy.MintAndPay
/-! A toy stand-in for the hash H, with no security: it cubes its input modulo a fixed number, and is constant on the calls vk. The kernel checks that it has no collision on the toy chain's two lists of calls. -/
namespace PayingToy
open WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.Frame TapeTheorems
def key (s : Str) : ℕ := val (s ++ [1])
def mix (n : ℕ) : ℕ := if n / 2 ^ 1024 = 56 + 2 ^ 51 + 2 ^ 56 then 0 else 2 * ((n % (2 ^ 254 - 245)) ^ 3 % (2 ^ 254 - 245))
def toyH (s : Str) : Wd 64 := num 64 (mix (key s))
def force (n : ℕ) (k : ℕ → Bool) : Bool := n.casesOn (k 0) fun m => k m.succ
def strict : List ℕ → List (ℕ × ℕ) → (List (ℕ × ℕ) → Bool) → Bool
  | [], acc, k => k acc
  | a :: l, acc, k => force a fun x => force (mix x) fun y => strict l ((x, y) :: acc) k
def apart : ℕ → List (ℕ × ℕ) → Bool
  | 0, l => l.all fun a => a.2 != 0 && l.all fun b => a.2 != b.2 || a.1 == b.1
  | k + 1, l => apart k (l.filter (·.2.testBit (k + 1))) && apart k (l.filter (!·.2.testBit (k + 1)))
def fam (g : ℕ → ℕ) (b : ℕ) : List ℕ := (List.range 1024).map fun f => g (b + 2 ^ 1024 * f)
def chk (l : List Cl) (g : ℕ → ℕ) (c d : Cl) : Bool := force (key (str c)) fun x => force (key (str d)) fun y =>
  strict (l.map (fun c => key (str c)) ++ (fam g x ++ fam g y)) [] (apart 10)
def a0 : Lnk ℚ := ⟨0, fun _ => num 48 0, 0, 0, num 32 0, num 32 0⟩
noncomputable def n0 {L : Type} [Field L] {H} {a : Lnk L} (o : (par H a).Opening) : Cl := .nf o.kx o.cm 0
def gn (n : ℕ) : ℕ := mix n + 2 ^ 1024 * (2 ^ 51 * 12 + 2 ^ 56)
set_option maxRecDepth 100000 in
theorem c0 : chk (wide0 toyH a0 (num 64 0)) id (n0 (oc toyH a0 (num 64 0))) (n0 (op toyH a0 (num 64 0))) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c1 : chk (short0 toyH a0 (num 64 0)) gn (n0 (oc toyH a0 (num 64 0))) (n0 (op toyH a0 (num 64 0))) = true := by decide +kernel
end PayingToy
