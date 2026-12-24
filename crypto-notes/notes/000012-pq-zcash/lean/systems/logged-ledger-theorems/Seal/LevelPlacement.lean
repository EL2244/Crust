import Seal.StepBits
import Seal.ListedTowers
import Seal.EntryCertificate
/-! Level 0 against the shape: where each site bit stands in the words, and that every table that is 0 off its places is named by words. -/
open Finset Module
open scoped Classical NNReal
namespace Seal
open PolyMultLevels BlockRowFolds StageTowerChecks
namespace Ent
variable (x : Ent)
/-- Row and coefficient of word (h, i). -/
def place (h i : ℕ) : ℕ × ℕ :=
  ((200 * (h / (x.lv0.k / 2 ^ x.g)) + i) / 2 ^ x.g,
    2 ^ x.g * (h % (x.lv0.k / 2 ^ x.g)) + (200 * (h / (x.lv0.k / 2 ^ x.g)) + i) % 2 ^ x.g)
theorem place_inj {h i h' i'} (hi : i < 200) (hi' : i' < 200) (e : x.place h i = x.place h' i') : h = h' ∧ i = i' := by
  obtain ⟨a, b⟩ := Prod.mk.inj e
  have D := Nat.two_pow_pos x.g
  have c := congrArg (· / 2 ^ x.g) b
  have d := congrArg (· % 2 ^ x.g) b
  simp only [Nat.mul_add_div D, Nat.mod_div_self, Nat.mul_add_mod, Nat.mod_mod, add_zero] at c d
  have n := (Nat.div_add_mod _ _).symm.trans ((congrArg₂ (2 ^ x.g * · + ·) a d).trans (Nat.div_add_mod _ _))
  refine ⟨?_, by omega⟩
  rw [← Nat.div_add_mod h (x.lv0.k / 2 ^ x.g), c, show h / _ = h' / (x.lv0.k / 2 ^ x.g) by omega, Nat.div_add_mod]
variable {x} (s : x.Shape)
include s
theorem place_lt {c i} (hc : c < x.J) (hi : i < 200) : (x.place (c / 16) i).1 < x.lv0.w ∧ (x.place (c / 16) i).2 < x.lv0.k := by
  obtain ⟨⟨j, -⟩, ⟨a, -, b, d⟩, -⟩ := s
  have D := Nat.two_pow_pos x.g
  have k : x.lv0.k / 2 ^ x.g * 2 ^ x.g = x.lv0.k := Nat.div_mul_cancel ((pow_dvd_pow 2 b).mul_right _)
  rw [← k, ← mul_assoc] at d
  have h : c / 16 < x.P * (x.lv0.k / 2 ^ x.g) := lt_of_lt_of_le (by omega) (Nat.le_of_mul_le_mul_right d D)
  have z : 0 < x.lv0.k / 2 ^ x.g := Nat.pos_of_mul_pos_left (by omega : 0 < x.P * _)
  have := (Nat.div_lt_iff_lt_mul z).2 h
  refine ⟨(Nat.div_lt_iff_lt_mul D).2 (by omega), ?_⟩
  have u := Nat.mul_le_mul_left (2 ^ x.g) (Nat.succ_le_of_lt (Nat.mod_lt (c / 16) z))
  have v := Nat.mod_lt (200 * (c / 16 / (x.lv0.k / 2 ^ x.g)) + i) D
  rw [Nat.mul_succ, mul_comm _ (_ / _), k] at u
  dsimp only [place]; omega
variable {St Y J : Type} {l : ℕ} (cn : Cube l ↪ ℕ) (sb : St ↪ Fin 200 × Fin 8) (jb : Fin 16 × Fin 8 ↪ J)
  (ι : Fin x.lv0.w × Fin x.lv0.k ↪ Y)
/-- Bit b of byte i of site c = 16 h + u stands in word (h, i) on e_(8u+b); sites from J on have no place. -/
def loc (y : Cube l × St) : Option (Y × J) := if hc : cn y.1 < x.J then
  some (ι (⟨_, (place_lt s hc (sb y.2).1.2).1⟩, ⟨_, (place_lt s hc (sb y.2).1.2).2⟩), jb (Fin.ofNat 16 (cn y.1), (sb y.2).2)) else none
theorem loc_none (y) : loc s cn sb jb ι y = none ↔ x.J ≤ cn y.1 := by simp [loc]
theorem loc_range {y z} (h : loc s cn sb jb ι y = some z) : z.1 ∈ Set.range ι := by
  unfold loc at h; split_ifs at h; exact ⟨_, congrArg (·.1) (Option.some.inj h)⟩
theorem loc_inj {y y' z} (h : loc s cn sb jb ι y = some z) (h' : loc s cn sb jb ι y' = some z) : y = y' := by
  unfold loc at h h'; split_ifs at h h'
  have e := h.trans h'.symm
  simp only [Option.some.injEq, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff, Fin.val_ofNat] at e
  obtain ⟨a, b⟩ := x.place_inj (sb y.2).1.2 (sb y'.2).1.2 (Prod.ext e.1.1 e.1.2)
  exact Prod.ext (cn.injective (by omega)) (sb.injective (Prod.ext (Fin.ext b) (Fin.ext e.2.2)))
end Ent

variable {B F F' St J : Type} [Field B] [Fintype B] [Field F] [Fintype F] [Algebra F2 F] [Algebra B F] [Field F'] [Fintype F']
  [Algebra F2 F'] [Fintype St] [Fintype J] {l : ℕ} (e : Basis J F2 F)
/-- Every table that is 0 where it has no place is named by words that are 0 where nothing is placed. -/
theorem table_onto {Y : Type} [Fintype Y] {loc : Cube l × St → Option (Y × J)} (inj : ∀ y y' z, loc y = some z → loc y' = some z → y = y')
    (w : Cube l → St → F2) (h0 : ∀ y, loc y = none → w y.1 y.2 = 0) :
    ∃ φ : Y → F, (∀ a, (∀ y j, loc y ≠ some (a, j)) → φ a = 0) ∧ Plan.table e loc φ = w := by
  refine ⟨fun a => e.equivFun.symm fun j => ∑ y, if loc y = some (a, j) then w y.1 y.2 else 0, fun a h => by simp [h],
    funext fun c => funext fun b => ?_⟩
  unfold Plan.table
  cases h : loc (c, b) with
  | none => exact (h0 _ h).symm
  | some z =>
    rw [Option.elim_some, ← e.equivFun_apply, LinearEquiv.apply_symm_apply,
      sum_eq_single (c, b) (fun y _ n => if_neg fun q => n (inj _ _ _ q h)) (by simp), if_pos h]
end Seal
