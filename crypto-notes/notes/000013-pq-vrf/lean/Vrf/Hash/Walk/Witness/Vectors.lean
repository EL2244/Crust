import Vrf.Hash.Walk.Proof.Bytes
/-! # The bytes of the points, and the blocks that SHA-256 compresses

lean/ties/VrfRefine/Walk runs the whole walk on SHA-256 against ref.py. -/
noncomputable section
namespace Vrf.Hash.Walk.Witness
open Common
abbrev two (κ : Kind) : Shape := ⟨2, 1, κ, by decide, true⟩
/-- The bytes a, a + 1, …, as a string and as a list. -/
def upFrom (n a : ℕ) : Str n := fun i => .ofNat 256 (a + i)
def span (a b : ℕ) : Bytes := (List.range' a (b - a)).map (.ofNat 256)
/-- An index reads the last bytes, big-endian. Addresses run through the tables in order. Each point has the bytes that ref.py
passes to SHA-256. -/
def Vectors : Prop :=
  let m : Input := ⟨[7, 8, 9], by decide⟩
  let pk : Key (two .tree) := (upFrom 16 0, upFrom 32 16)
  let flat : Key (two .flat) := (upFrom 16 0, fun j i => upFrom 32 (16 + 64 * j + 32 * i))
  (pos 20 (upFrom 32 0)).1 = 0xd1e1f ∧ (addr short 3 5).1 = 3 * 2 ^ 20 + 5 ∧
  Point.bytes (two .tree) (.secret (upFrom 32 0) (ix 0x01020304)) = [115] ++ span 0 32 ++ [1, 2, 3, 4] ∧
  Point.bytes (two .tree) (.leaf (upFrom 16 0) (ix 0x01020304) (upFrom 16 16)) = [108] ++ span 0 16 ++ [1, 2, 3, 4] ++ span 16 32 ∧
  Point.bytes (two .tree) (.parent (upFrom 32 0) (upFrom 32 32)) = [116] ++ span 0 64 ∧
  Point.bytes (two .tree) (.roots fun j => upFrom 32 (32 * j)) = [82] ++ span 0 64 ∧
  Point.bytes (two .tree) (.index pk 1 m fun _ => upFrom 16 200) =
    [105] ++ span 0 48 ++ [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 7, 8, 9] ++ span 200 216 ∧
  Point.bytes (two .tree) (.output pk m fun j => upFrom 16 (200 + 16 * j)) =
    [90] ++ span 0 48 ++ span 200 232 ++ [0, 0, 0, 0, 0, 0, 0, 3, 7, 8, 9] ∧
  Point.bytes (two .flat) (.index flat 0 m 0) = [105] ++ span 0 144 ++ [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 7, 8, 9] ∧
  Proof.bytes (two .tree) (fun j => (upFrom 16 (48 * j), [upFrom 32 (48 * j + 16)])) = span 0 96
/-- The blocks of a padded string of n bytes that lie after the whole blocks of the label and the key. -/
def blocks (s : Shape) (n : ℕ) : ℕ := (n + 72) / 64 - (1 + s.keyBytes) / 64
/-- For an input of 32 bytes the k indices and the output take 58 blocks at 14 tables. They take 216 at 35 tables in the key,
after the 286,720 blocks of the key. A secret and a leaf take one block each. -/
def Blocks : Prop := (∀ (s : Shape) pk (m : Input) (x : Fin s.k → Half), m.1.length = 32 →
    let n := ∑ j, blocks s (Point.bytes s (.index pk j m (before x j))).length + blocks s (Point.bytes s (.output pk m x)).length
    (s = short → n = 58) ∧ (s = long → n = 216)) ∧ (1 + short.keyBytes) / 64 = 0 ∧ (1 + long.keyBytes) / 64 = 286720 ∧
  ∀ s a c, (∀ b, (Point.bytes s (.leaf a c b)).length = 37) ∧ ∀ b, (Point.bytes s (.secret b c)).length = 37
theorem vectors : Vectors := by unfold Vectors; decide +kernel
theorem counts : Blocks := by
  refine ⟨fun s pk m x h => ?_, by decide, by decide, fun _ _ _ => by simp [Point.bytes, be_length, -List.ofFn_succ]⟩
  simp only [Point.bytes, List.length_cons, List.length_append, be_length, key_length, strs_length, h]
  constructor <;> rintro rfl <;> decide +kernel
end Vrf.Hash.Walk.Witness
