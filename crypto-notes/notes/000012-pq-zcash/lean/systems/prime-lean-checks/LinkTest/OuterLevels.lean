import LinkTest.Gadgets
/-! Networks whose first lv levels lie outside the copies. -/
namespace PrimeDesign.CircuitLink
variable (X : Ctx)
def waksK (lim : Nat) : Nat → List (Dv × Nat) → List (Dv × Nat) → G Unit
  | 0, a, b => waks X lim 20 a b
  | k + 1, a, b => do
    let l := if k = 0 then 0 else lim
    let s ← layer X l false (a.length / 2) a; let t ← layer X l false (a.length / 2) b; waksK lim k s.1 t.1; waksK lim k s.2 t.2
def netK (lv : Nat) (a b : List Dv) : G Unit := let n := (max a.length b.length + 2 ^ (lv + 1) - 1) / 2 ^ (lv + 1) * 2 ^ (lv + 1)
  waksK X 7 lv ((a ++ List.replicate (n - a.length) d0).map (·, 1)) ((b ++ List.replicate (n - b.length) d0).map (·, 1))
end PrimeDesign.CircuitLink
