import Spec.Program
import Witness.Clause

/-! # Words, formats and results: true and false cases -/
namespace HashToGroup.Code.Cases
open Standards Sp800186 Isa
open NistP.Shell (word)
open NistP.Shell.P521 (Below Cls)

attribute [-instance] instFintypeVectorByte_spec

/-- Elements are two words, and the first is their magnitude. -/
abbrev toy (radix := 3) (L := 1) : Build where
  code := []
  names := ["fe_mul", "fe_sqr", "fe_add", "fe_sub", "fe_is_zero", "fe_tighten", "fe_to_words", "fe_from_words",
      "words_from_bytes", "words_to_bytes"].map ("fastp1_" ++ · ++ "_toy") ++
    ["is_square", "is_square2", "invert_is_square", "run_sqr", "pair_load", "pair_store", "pair_mul", "pair_run_sqr",
      "f", "f_projective", "f_affine"].map ("p1_" ++ ·)
  curve := "1"
  suffix := "toy"
  L := L
  n := 2
  radix := radix
  pair := 3
  mag m a := (word a 0).toNat ≤ m
  loose a := (word a 0).toNat ≤ 8
  plain w := (word w 0).toNat ≤ 99

/-- Routines by their full names; the others return nothing. -/
def routines (l : List (String × (List W → List W))) : Calls :=
  ⟨fun i => ((toy.names[i]?).bind (l.lookup ·)).getD fun _ => [], fun _ _ => True⟩

/-- The element v with magnitude exactly m. -/
def el (m v : ℕ) (p := 23) [NeZero p] : List W := [.ofNat 64 m, .ofNat 64 ((GF.ofNat p v - .ofNat p m) / 8).val]

abbrev ones : W := 0xffffffffffffffff

/-- `f` holds of the first cases and fails on the second. -/
def Sorts {α : Type} (f : α → Bool) (good bad : List α) : Bool := good.all f && bad.all (!f ·)

variable {p : ℕ} [NeZero p]

instance {B : Build} {m r} {v : GF p} [Decidable (B.mag m r)] [∀ m, Decidable (B.mag m r)] : Decidable (B.Is m r v) := by
  unfold Build.Is; infer_instance
instance {w} {v : GF p} : Decidable (IsNum w v) := by unfold IsNum; infer_instance
instance {r L y j} {T : Triple p} : Decidable ((toy r L).Triple y j T) := by unfold Build.Triple; infer_instance
instance : ∀ (T : Triple p) P, Decidable (Stands T P)
  | (_, _, _), none => by unfold Stands; infer_instance
  | (_, _, _), some (_, _) => by unfold Stands; infer_instance
instance {r L y j} {P : Option (GF p × GF p)} : Decidable ((toy r L).Projective y j P) := by
  unfold Build.Projective; infer_instance

instance (priority := high) {α : Type} {o : Option α} {P : α → Prop} [DecidablePred P] : Decidable (∃ a, o = some a ∧ P a) :=
  decidable_of_iff (o.any (P ·)) (by cases o <;> simp)
instance (priority := high) {α β : Type} {o : Option α} {P : α → β → Prop} [∀ a, Decidable (∃ b, P a b)] : Decidable (∃ a b, o = some a ∧ P a b) :=
  decidable_of_iff (∃ a, o = some a ∧ ∃ b, P a b) (by simp)

instance {y j} {P : Option (GF p × GF p)} : Decidable (toy.Affine y j P) := by unfold Build.Affine; infer_instance
instance {F f b j} {P : Option (GF p × GF p)} : Decidable (toy.Map F f b j P) := by unfold Build.Map; infer_instance

/-! ## Words -/

theorem words_mask : words [0xff, 0, 0x80] = [0xff, 0, 0x80] ∧ mask true = ones ∧ mask false = 0 := by decide +kernel

theorem places : let x : List W := [1, 2, 3, 4, 5, 6, 7]
    [toy.at x 0, toy.at x 1, toy.at x 3, toy.at2 x 0, toy.at2 x 1, toy.at2 x 2] =
      [[1, 2], [3, 4], [7, 0], [1, 2, 3], [4, 5, 6], [7, 0, 0]] := by decide +kernel

theorem values : toy.fe 23 [5, 3] = 6 ∧ (toy 4).fe 23 [5, 3] = 7 ∧ num 23 [5, 3] = 0 ∧ num 23 [28] = 5 := by decide +kernel

theorem names : let F := routines [("p1_f", List.reverse), ("fastp1_fe_sqr_toy", List.tail)]
    toy.own F "f" [1, 2] = [2, 1] ∧ toy.lib F "fe_sqr" [1, 2] = [2] ∧ toy.own F "fe_sqr" [1, 2] = [] ∧
      toy.lib F "f" [1, 2] = [] ∧ toy.run F "f" [0xff, 2] = [2, 0xff] := by decide +kernel

theorem is : Sorts (fun (m, r) => toy.Is m r (6 : GF 23)) [(5, [5, 3]), (6, [5, 3]), (5, el 0 6)] [(4, [5, 3]), (5, [5, 4])] := by
  decide +kernel

theorem isNum : Sorts (IsNum · (5 : GF 23)) [[5], [5, 0]] [[28], [4], [5, 1], [0, 5]] ∧
    IsNum [1, 1] (2 ^ 64 + 1 : GF (2 ^ 64 + 13)) := by decide +kernel

/-! ## Open routines -/

instance {B : Build} {l} : Decidable (B.Leaves l) := by unfold Build.Leaves; infer_instance

theorem leaves : Sorts (fun (names, l) => { toy with names, code := [none, some default, none] }.Leaves l)
    [(["a", "b", "c"], ["c", "a"])]
    [(["a", "b", "c"], ["a"]), (["a", "b", "c"], ["b"]), (["a", "a", "c"], ["a", "c"]), (["a", "b", "c", "d"], ["a", "c"])] := by
  decide +kernel

theorem bound : toy.bound.Perm (toy.names.take 18 |>.erase "fastp1_fe_tighten_toy") ∧
    (toy 64).bound.Perm (toy.names.take 18 |>.erase "fastp1_fe_to_words_toy") := by decide +kernel

/-! ## The four builds -/

instance decBelow : ∀ b a, Decidable (Below b a)
  | b :: bs, a :: r => have := decBelow bs r; inferInstanceAs (Decidable (a.toNat ≤ b ∧ Below bs r))
  | [], _ => isTrue trivial
  | _ :: _, [] => isTrue trivial
instance {m a} : Decidable (Cls m a) := decBelow ..

theorem sizes : [B384, B521, B384Lanes, B521Lanes].map (fun B => (B.curve, B.suffix, B.L, B.n, B.radix, B.pair)) =
    [("384", "portable", 48, 6, 64, 12), ("521", "portable", 66, 9, 58, 18), ("384", "x86", 48, 6, 64, 16),
      ("521", "x86", 66, 9, 58, 56)] := by decide +kernel

/-- p − 1 and p, for P-384. -/
def last384 : List W := [0xfffffffe, 0xffffffff00000000, 0xfffffffffffffffe, ones, ones, ones]
def modulus384 : List W := [0xffffffff, 0xffffffff00000000, 0xfffffffffffffffe, ones, ones, ones]

theorem formats_384 : B384.mag 0 last384 ∧ ¬B384.mag 63 modulus384 ∧ B384.plain last384 ∧ ¬B384.plain modulus384 ∧
    B384.loose (.replicate 6 ones) := by
  unfold B384; dsimp only; decide +kernel

theorem formats_521 : let top := fun m : ℕ => BitVec.ofNat 64 (m * (2 ^ 58 + 2 ^ 16))
    B521.mag 3 [top 3] ∧ ¬B521.mag 3 [0, top 3 + 1] ∧ B521.loose [top 8] ∧ ¬B521.loose [top 8 + 1] ∧
      B521.plain (.replicate 9 ones) := by
  unfold B521; dsimp only; decide +kernel

/-! ## Results -/

theorem triple : Sorts (fun (y, j) => toy.Triple (.replicate 12 9 ++ y) j ((3, 4, 5) : Triple 23))
    [(el 8 3 ++ el 8 4 ++ el 8 5, 2)]
    [(el 8 3 ++ el 8 4 ++ el 8 5, 1), (el 9 3 ++ el 8 4 ++ el 8 5, 2), (el 8 3 ++ el 9 4 ++ el 8 5, 2), (el 8 3 ++ el 8 4 ++ el 9 5, 2),
      (el 8 4 ++ el 8 4 ++ el 8 5, 2), (el 8 3 ++ el 8 5 ++ el 8 5, 2), (el 8 3 ++ el 8 4 ++ el 8 4, 2)] := by decide +kernel

theorem stands : Sorts (fun (T, P) => Stands (p := 23) T P)
    [((0, 1, 0), none), ((0, 7, 0), none), ((10, 12, 2), some (5, 6)), ((5, 6, 1), some (5, 6))]
    [((1, 1, 0), none), ((0, 0, 0), none), ((0, 1, 1), none), ((11, 12, 2), some (5, 6)), ((10, 10, 2), some (5, 6)),
      ((12, 12, 2), some (5, 6)), ((0, 0, 0), some (5, 6)), ((0, 1, 0), some (5, 6))] := by decide +kernel

def point7 (m X Y Z : ℕ) : List W := el m X 7 ++ el 8 Y 7 ++ el 8 Z 7

theorem projective : Sorts (fun (y, j, P) => toy.Projective (p := 7) y j P)
    [(point7 8 4 6 2, 0, some (2, 3)), (point7 9 0 0 0 ++ point7 8 0 3 0, 1, none)]
    [(point7 9 4 6 2, 0, some (2, 3)), (point7 8 4 6 2, 0, some (2, 4)), (point7 8 4 6 2, 1, some (2, 3)), (point7 8 4 6 2, 0, none)] := by
  decide +kernel

theorem affine_1 : Sorts (fun (y, j, P) => toy.Affine (p := 263) y j P)
    [([5, 6, 7], 0, some (5, 6)), ([1, 1, 1, 1, 1, 1, 5, 6], 3, some (5, 6)), ([0, 0], 0, none)]
    [([6, 5], 0, some (5, 6)), ([5, 5], 0, some (5, 6)), ([6, 6], 0, some (5, 6)), ([5, 6], 1, some (5, 6)), ([5, 6], 0, none),
      ([0, 6], 0, some (256, 6)), ([261, 6], 0, some (5, 6))] := by decide +kernel

theorem affine_2 : (toy 3 2).Affine [9, 9, 9, 9, 1, 2, 0, 5] 1 (some ((258 : GF 263), 5)) :=
  ⟨#v[1, 2], #v[0, 5], by decide +kernel⟩

/-- Both entries have to give the point. -/
theorem map : Sorts
    (fun (y, z) => toy.Map (p := 7) (routines [("p1_f_projective", fun _ => y), ("p1_f_affine", (z ++ ·))]) "f" [3] 0 (some (2, 3)))
    [(point7 8 4 6 2, [2])] [(point7 8 4 6 2, [3]), (point7 8 4 6 1, [2])] := by decide +kernel

/-- A format of pairs has growing magnitudes. -/
theorem pairs_mono : ¬∃ Q : Pairs 23, Q.mag = fun i _ => i = 1 := fun ⟨Q, e⟩ => by
  have := @Q.mono 1 2 []
  rw [e] at this; revert this; decide +kernel

end HashToGroup.Code.Cases
