import LinkStatement.BlockMatrices
namespace PrimeDesign.CircuitLink
/-- BLAKE3's compression as a list of steps. tools/CheckFiles.lean gives it to thePass, and shared/hash-vectors tests it. -/
def blake3 : Arx :=
  let perm := #[2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
  let sched := fun r => r.repeat (fun s : Array Nat => perm.map (s[·]!)) (Array.range 16)
  ⟨[0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A], (List.range 112).map fun n =>
    let g := n / 2 % 8; let c := g % 4; let d := g / 4
    ⟨c, 4 + (c + d) % 4, 8 + (c + 2 * d) % 4, 12 + (c + 3 * d) % 4, (sched (n / 16))[n % 16]!, [16, 8][n % 2]!, [12, 7][n % 2]!⟩⟩
end PrimeDesign.CircuitLink
