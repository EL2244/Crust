import Ledger.ByteEncoding
import Ledger.PrunedForms
import Ledger.DummySearch
/-! A mint, 100 empty blocks and a payment, on the ledger, for any H without a pair on two short lists. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace PayingToy
open WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.Frame TapeTheorems
/-- The link's maps, the key z and the blind k. -/
structure Lnk (L : Type) where
  Pk : Wd 32 → Fin 7 → L
  Fk : Wd 32 → Wd 48
  rd : Wd 48 → Fin 3 → L
  hm : Fin (7 + 3 - 1) → L
  (z k : Wd 32)
def num (n k : ℕ) : Wd n := ⟨le n k, le_len _ _⟩
def fill (n : ℕ) : ℕ := (264 - n % 136) % 136
variable {L : Type} [Field L] (H : Str → Wd 64) (a : Lnk L)
def side : Side L := ⟨num 31 77, 0, fill, H, a.Pk, a.Fk, a.rd, a.hm, fun _ => [], nofun, fun _ _ => some 256, fun _ _ _ _ _ => true⟩
noncomputable abbrev par := (side H a).par
def str (c : Cl) : Str := (fr (num 31 77) 0 c).str fill
def h (c : Cl) : Wd 64 := H (str c)
/-- Empty subtrees, and the way up from x at place p. -/
def emp : ℕ → Wd 64
  | 0 => z64
  | d + 1 => h H (.nd 0 (d + 1) (emp d) (emp d))
def upc (p d : ℕ) (x : Wd 64) : Cl := if p / 2 ^ d % 2 = 1 then .nd 0 (d + 1) (emp H d) x else .nd 0 (d + 1) x (emp H d)
def ris (p : ℕ) (x : Wd 64) : ℕ → Wd 64
  | 0 => x
  | d + 1 => h H (upc H p d (ris p x d))
def way (p : ℕ) : ℕ → ℕ → List (Bool × Wd 64)
  | _, 0 => []
  | d, k + 1 => (decide (p / 2 ^ d % 2 = 1), emp H d) :: way p (d + 1) k
def tl (p : ℕ) (x : Wd 64) (n : ℕ) : List Cl := (List.range n).flatMap fun d => [.nd 0 (d + 1) (emp H d) (emp H d), upc H p d (ris H p x d)]
/-- Pads beside place 0 of the tree of keys. -/
def pad : ℕ → ℕ → Wd 64
  | 0, p => h H (.pp p)
  | d + 1, p => h H (.nd 2 (d + 1) (pad d (2 * p)) (pad d (2 * p + 1)))
def sp : List (Bool × Wd 64) := [(false, pad H 0 1), (false, pad H 1 1), (false, pad H 2 1), (false, pad H 3 1)]
section
variable (y : Wd 64)
noncomputable def rt : Wd 64 := (par H a).climb 2 0 (h H (.kd y z64)) (sp H)
noncomputable def kd : Wd 64 := h H (.po (rt H a y) z64 1)
/-- The minted note, of value 100. -/
noncomputable def o0 : (par H a).Opening := ⟨kd H a y, num 32 1, num 32 2, num 32 3, (par H a).c32 (h H (.bm 0 0)), 100, 0⟩
noncomputable def owc : Wd 64 := h H (.ow (num 32 4) ((par H a).pk (kd H a y) (num 32 1) (num 32 2)))
noncomputable def owp : Wd 64 := h H (.ow (num 32 7) ((par H a).pk (num 64 9) (num 32 5) (num 32 6)))
noncomputable def plan : (par H a).Plan := ⟨num 32 8, 12345, 1, 0, 2, 0, owc H a y, 60, 2, 200, none, some (o0 H a y).cm, none, kd H a y⟩
noncomputable def as : List ℕ := [(par H a).name (plan H a y).B]
/-- Change, 59, and the payee's note, 40. -/
noncomputable def oc : (par H a).Opening := ⟨kd H a y, num 32 1, num 32 2, num 32 4, (par H a).al (as H a y) 0, 59, 0⟩
noncomputable def op : (par H a).Opening := ⟨num 64 9, num 32 5, num 32 6, num 32 7, (par H a).al (as H a y) 0, 40, 1⟩
noncomputable def qq : Ports (Wd 64) := ⟨fun j => if j = 0 then (o0 H a y).y 0 else h H (.dm (num 32 10) 0), fun _ => z64, (plan H a y).B, (plan H a y).B⟩
noncomputable def ff : (par H a).Form := ⟨⟨0, 2, 1, 0, (0, []), as H a y, [(op H a y).cm], [[1], [2]].map (par H a).lam⟩, 101, 1, (oc H a y).cm,
  fun i => (par H a).name ((qq H a y).y0 i), fun _ => 0, [[1], [2]]⟩
noncomputable def ww (Y : Wd 48) : (par H a).Wit := ⟨kd H a y, num 32 8, num 32 8, 12345, 1, 0, 12345, 1, 0, (plan H a y).D2, 60, 2, 200,
  fun j => if j = 0 then owc H a y else owp H a, fun j => if j = 0 then 59 else 40,
  fun j => if j = 0 then ⟨true, num 32 1, num 32 2, num 32 3, (o0 H a y).a, 100, 0, 0, num 32 0, way H (100 * 2 ^ 15) 0 40, fun _ => ⟨0, 0, 0, 0, []⟩⟩
    else ⟨false, num 32 0, num 32 0, num 32 0, num 32 0, 0, 0, 0, num 32 10, [], fun _ => ⟨0, 0, 0, 0, []⟩⟩,
  ⟨rt H a y, z64, 1, true, Y, z64, sp H, a.k⟩⟩
/-- All calls but vk that the finder on witnesses lists, and those of the finder on names; less the names of the two notes. -/
noncomputable def wide0 : List Cl := tl H (100 * 2 ^ 15) (wd (o0 H a y).cm 0) 40 ++ ([.dm (par H a).k0 0, .cm z64 ((par H a).al (as H a y) 1) 1 0,
  .po (rt H a y) z64 1, .kd y z64, .nf (o0 H a y).kx (o0 H a y).cm 0, .nf (o0 H a y).kx (o0 H a y).cm 1, .dm (num 32 10) 0, .dm (num 32 10) 1] ++
  ((par H a).pcalls 2 0 (h H (.kd y z64)) (sp H) ++ ((plan H a y).calls ++ ((o0 H a y).calls ++ (((ww H a y (num 48 0)).op 1).calls ++
  ((oc H a y).calls ++ (op H a y).calls))))))
noncomputable def short0 : List Cl := .bm 0 0 :: tieCalls (ff H a y) fun _ => qq H a y
noncomputable def wide : List Cl := wide0 H a y ++ ((oc H a y).wide ++ (op H a y).wide)
noncomputable def short : List Cl := short0 H a y ++ ((oc H a y).short ++ (op H a y).short)
end
/-! The data. -/
noncomputable def yv : Wd 64 := h H (.vk (a.Fk a.z))
noncomputable def mint : List (Wd 64 × Wd 12 × ℕ) := [((o0 H a (yv H a)).ow, num 12 0, 100)]
noncomputable def ms : List (par H a).Mint := minted 0 (mint H a)
noncomputable def f : (par H a).Form := ff H a (yv H a)
noncomputable def q : Ports (Wd 64) := qq H a (yv H a)
noncomputable def w : (par H a).Wit := ww H a (yv H a) (a.Fk a.z)
noncomputable def pc : Fin 7 → L := (par H a).Lk a.k (a.Fk a.z)
noncomputable def m : (par H a).Mined := ⟨101, f H a⟩
noncomputable def x : (par H a).Stmt := stmt [m H a] (ms H a) (f H a)
noncomputable def claims : List (par H a).Opening := [oc H a (yv H a), op H a (yv H a)]
/-- No pair on 62 bytes, none on 255 bits. -/
structure Good : Prop where
  wide : NoColl (fun s => (par H a).cut (H s)) ((.vk (a.Fk a.z) :: wide H a (yv H a)).map str)
  short : NoColl (fun s => (par H a).bits (H s)) ((short H a (yv H a)).map str)
/-- The first moves: the mint, then one empty block for each entry of es. -/
noncomputable def start (e0 : List (par H a).Stmt → Bool) (es : List (List (par H a).Stmt → Bool)) : List (Op (par H a)) :=
  .apply [] (mint H a) e0 :: es.map (.apply [] [])
end PayingToy
