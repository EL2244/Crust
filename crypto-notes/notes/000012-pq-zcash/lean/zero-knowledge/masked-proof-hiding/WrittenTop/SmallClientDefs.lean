import WrittenTop.BuiltTopDefs
import TowerProofs.MaskedTop
/-! The seven formats of the block proof with their level certificates, and a small program for the clients.  DEFINITIONS ONLY. -/
namespace TowerProofs.ReferenceVerifier.SmallClient
open IndexMaps SlotProgramsModel Fmt
/-- certificates (X, R, nv, n, k, t, ground bits of points and of folds, 1, n, a0, d, D, N, θ) of the levels of format g -/
def cert : ℕ → List LvC
  | 0 => [⟨4, 8, 17, 1048576, 23040, 42, 19, 13, 1, 1048576, 155462, 137, 152, 13777, [429, 1, 1, 1, 1, 1, 1, 1]⟩,
      ⟨4, 4, 13, 1048576, 1440, 24, 19, 13, 1, 1048576, 38897, 159, 724, 9741, [900, 1, 1, 1]⟩,
      ⟨4, 3, 10, 65536, 180, 28, 16, 11, 1, 65536, 3462, 48, 362, 861, [343, 1, 1]⟩]
  | 1 => [⟨4, 8, 17, 2097152, 44800, 41, 21, 13, 1, 2097152, 306568, 276, 152, 16384, [458, 1, 1, 1, 1, 1, 1, 1]⟩,
      ⟨4, 4, 13, 524288, 2800, 31, 19, 13, 1, 524288, 38333, 79, 724, 9741, [900, 1, 1, 1]⟩,
      ⟨4, 4, 9, 524288, 175, 20, 18, 13, 1, 524288, 9570, 77, 512, 13777, [915, 1, 1, 1]⟩]
  | 2 => [⟨4, 8, 17, 4194304, 88320, 41, 21, 13, 1, 4194304, 608745, 553, 152, 16384, [458, 1, 1, 1, 1, 1, 1, 1]⟩,
      ⟨4, 4, 13, 1048576, 5520, 30, 19, 13, 1, 1048576, 76123, 159, 724, 9741, [900, 1, 1, 1]⟩,
      ⟨4, 4, 9, 262144, 345, 24, 18, 13, 1, 262144, 9506, 38, 512, 13777, [915, 1, 1, 1]⟩]
  | 3 => [⟨4, 8, 18, 4194304, 176384, 50, 20, 13, 1, 4194304, 860221, 555, 152, 16384, [484, 1, 1, 1, 1, 1, 1, 1]⟩,
      ⟨4, 4, 14, 2097152, 11024, 30, 19, 13, 1, 2097152, 152143, 324, 724, 9741, [1000, 1, 1, 1]⟩,
      ⟨4, 4, 10, 524288, 689, 24, 18, 13, 1, 524288, 19011, 78, 608, 13777, [925, 1, 1, 1]⟩]
  | 4 => [⟨4, 8, 19, 8388608, 354304, 49, 22, 13, 1, 8388608, 1724184, 1115, 152, 16384, [511, 1, 1, 1, 1, 1, 1, 1]⟩,
      ⟨4, 4, 15, 2097152, 22144, 35, 19, 11, 1, 2097152, 216414, 1556, 304, 1024, [392, 1, 1, 1]⟩,
      ⟨4, 4, 11, 524288, 1384, 27, 21, 13, 1, 524288, 26949, 78, 608, 11585, [925, 1, 1, 1]⟩,
      ⟨4, 3, 8, 131072, 173, 24, 18, 13, 1, 131072, 4756, 20, 724, 8192, [1132, 1, 1]⟩]
  | 5 => [⟨4, 8, 20, 8388608, 708608, 63, 21, 13, 1, 8388608, 2438295, 1114, 152, 13777, [504, 1, 1, 1, 1, 1, 1, 1]⟩,
      ⟨4, 4, 16, 2097152, 44288, 40, 21, 13, 1, 2097152, 304866, 327, 724, 8192, [1067, 1, 1, 1]⟩,
      ⟨4, 4, 12, 1048576, 2768, 27, 19, 11, 1, 1048576, 54275, 739, 256, 1217, [369, 1, 1, 1]⟩,
      ⟨4, 4, 8, 262144, 173, 23, 19, 11, 1, 262144, 6790, 173, 215, 1722, [317, 1, 1, 1]⟩]
  | _ => [⟨4, 8, 21, 16777216, 1413120, 63, 21, 13, 1, 16777216, 4869540, 2235, 181, 13777, [496, 1, 1, 1, 1, 1, 1, 1]⟩,
      ⟨4, 4, 17, 4194304, 88320, 40, 21, 13, 1, 4194304, 608896, 651, 724, 6888, [1025, 1, 1, 1]⟩,
      ⟨4, 4, 13, 1048576, 5520, 30, 19, 13, 1, 1048576, 76123, 159, 724, 9741, [900, 1, 1, 1]⟩,
      ⟨4, 4, 9, 524288, 345, 23, 19, 11, 1, 524288, 13608, 348, 215, 1448, [324, 1, 1, 1]⟩]
def level (p : LvC) : Lv := ⟨p.R, 1, p.n.log2, p.t, p.gq, p.gf, p.R + 3⟩
def cert0 (g i : ℕ) : LvC := (cert g).getD i ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, []⟩
/-- the place of hint word s -/
def place (s : ℕ) : ℕ := 4096 * (7168 + s) + 20
/-- The form that part k = a, b, c, d of slot s reads: number w + 1 is word w, and 0 is nothing.  Slots 2^15 + w are the pad slots of the
936 mask and product words.  From slot 2^15 + 1024 on: 28 rows for the products, the row ra rb = rc, and w w = w for the data words 939
and 940.  These two words are the live bits of wallet proofs 0 and 2 (parts d of slots 15 and 47), whose items are (w w, 0) (slots 0 and 8). -/
def reads (k s : ℕ) : ℕ :=
  if k = 3 then (if 32768 ≤ s ∧ s < 33704 then s - 32767 else if s = 15 then 940 else if s = 47 then 941 else 0)
  else if 33792 ≤ s ∧ s < 33820 then 3 * (s - 33792) + k + 1 else if s = 33820 then 937 + k else if s = 33821 then 940 else if s = 33822 then 941
  else if k = 2 then 0 else if s = 0 then 940 else if s = 8 then 941 else 0
@[irreducible] def tab {α : Type} (n : ℕ) (f : ℕ → α) : Array α := Array.ofFn (n := n) fun i => f i
def prog : Prog where
  inb := 9
  ns := 33823
  cls := Array.replicate 13 8192
  view := #[tab 128 fun i => Q.of (2 ^ i)]
  form := tab 942 fun i => if i = 0 then [] else [(place (i - 1), 0, 1)]
  sa := tab 33823 (reads 0)
  sb := tab 33823 (reads 1)
  sc := tab 33823 (reads 2)
  sx := tab 33823 (reads 3)
  ct := #[]
  clm := []
/-- format g: 2^g clients of 2^20 slots, 14 groups of calls and 29 segments of hints -/
noncomputable def fmt (g : ℕ) : Fmt where
  gg := g
  X := 4
  NE := 4 + g
  LN := (cert0 g 0).nv - 9
  neu := 14
  nU := 4 * 14 + 29 + 3 >>> g + 2
  mf := ((cert g).getLast?.map (·.k)).getD 0
  ns := 2 * (2 ^ (g + 11) + 2 ^ 13)
  tab := 11
  pl := true
  lv := (cert g).map level
  CB := cbQ
  v := 0
  th := 0
  C := 14
  H := 29
  nu := 30
  sp := 20
  pns := 33823
  voff := 0
  nm := 0
  np := 0
  cls s := prog.z12.cls.getD s 0
  gb := 0
  ct := 0
  clm := []
  fac := []
  al := []
end TowerProofs.ReferenceVerifier.SmallClient
