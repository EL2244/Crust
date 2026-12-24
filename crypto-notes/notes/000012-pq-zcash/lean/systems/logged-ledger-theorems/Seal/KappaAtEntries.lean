import Seal.ListSeal
import Seal.CompilerBound
/-! Grinding at the entries, toward the soundness bound: the bits a protocol grinds (IGr), answers that draw each coin within its bits (Draws, met by exists_coin), and formats that grind the listed bits (Grinds). -/
open Finset Module
open scoped Classical NNReal
namespace Seal
open PolyMultLevels FoldTowerTests BlockRowFolds
section
variable {Pos Col O O' Str Ans : Type} [Fintype Ans] (lam : ℕ)
def IGr : Iop Pos Col O → List ℕ → Prop
  | .done _, bs => bs = []
  | .send _ k, bs => ∀ m, IGr (k m) bs
  | @Iop.coin _ _ _ ε _ _ k, bs => ∃ b bs', bs = b :: bs' ∧ ε ≤ 2 ^ b / 2 ^ lam ∧ ∀ c, IGr (k c) bs'
  | .commit k, bs => IGr k bs
  | .read _ _ k, bs => ∀ c, IGr (k c) bs
/-- An answer gives each coin with chance at most 2^-b / (number of coins), and at least that less δ. -/
def Draws (δ : ℝ) : (π : Iop Pos Col O) → π.Format Str Ans → List ℕ → Prop
  | .done _, _, _ => True
  | .send _ k, f, bs => ∀ m, Draws δ (k m) (f.2 m) bs
  | @Iop.coin _ _ _ _ C _ k, f, bs => ∀ c, Pr (fun a => f.1 a = some c) ∈
      Set.Icc (1 / 2 ^ bs.headD 0 / Fintype.card C - δ) (1 / 2 ^ bs.headD 0 / Fintype.card C) ∧ Draws δ (k c) (f.2 c) bs.tail
  | .commit k, f, bs => Draws δ k f bs
  | .read _ _ k, f, bs => ∀ c, Draws δ (k c) (f c) bs
variable {lam}
theorem exists_coin [Nonempty Ans] (C : Type) [Fintype C] (b : ℕ) : ∃ g : Ans → Option C, ∀ c, Pr (fun a => g a = some c) ∈
    Set.Icc (1 / 2 ^ b / Fintype.card C - 1 / Fintype.card Ans : ℝ) (1 / 2 ^ b / Fintype.card C) := by
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le (α := C × Fin (Fintype.card Ans / (2 ^ b * Fintype.card C))) (β := Ans) (by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos b))).trans (Nat.mul_div_le _ _))
  refine ⟨Function.extend ι (some ·.1) fun _ => none, fun c => ?_⟩
  have k : #{a | Function.extend ι (some ·.1) (fun _ => none) a = some c} = Fintype.card Ans / (2 ^ b * Fintype.card C) := by
    refine (card_bij (s := univ) (fun i _ => ι (c, i)) (fun i _ => by simp [ι.injective.extend_apply]) (by simp)
      fun a h => ?_).symm.trans (card_fin _)
    by_cases r : ∃ z, ι z = a
    · obtain ⟨⟨c', i⟩, rfl⟩ := r
      obtain rfl : c' = c := by simpa [ι.injective.extend_apply] using h
      exact ⟨i, mem_univ _, rfl⟩
    · simp [Function.extend_apply' _ _ _ r] at h
  have n : (0 : ℝ) < Fintype.card Ans := by positivity
  have p : 0 < 2 ^ b * Fintype.card C := Nat.mul_pos (Nat.two_pow_pos b) (Fintype.card_pos_iff.2 ⟨c⟩)
  have e : (1 / 2 ^ b / Fintype.card C : ℝ) = 1 / (2 ^ b * Fintype.card C : ℕ) := by rw [div_div]; norm_cast
  have q : Pr (fun a => Function.extend ι (some ·.1) (fun _ => none) a = some c) =
      (Fintype.card Ans / (2 ^ b * Fintype.card C) : ℕ) / Fintype.card Ans := congrArg (fun n : ℕ => (n : ℝ) / _) (by convert k)
  rw [q, e]
  generalize 2 ^ b * Fintype.card C = M at p
  refine ⟨?_, by rw [div_le_iff₀ n, one_div_mul_eq_div]; exact Nat.cast_div_le⟩
  rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ (by positivity) n, one_mul]
  exact_mod_cast (Nat.lt_mul_div_succ _ p).le.trans_eq (mul_comm _ _)
theorem IGr.bind {f : O → Iop Pos Col O'} {b : List ℕ} (hf : ∀ o, IGr lam (f o) b) : ∀ {p : Iop Pos Col O} {a}, IGr lam p a →
    IGr lam (p.bind f) (a ++ b)
  | .done o, _, h => by obtain rfl : _ = [] := h; exact hf o
  | .send _ _, _, h => fun m => IGr.bind hf (h m)
  | @Iop.coin _ _ _ _ _ _ _, _, ⟨x, a, e, le, h⟩ => ⟨x, a ++ b, e ▸ rfl, le, fun c => IGr.bind hf (h c)⟩
  | .commit k, _, h => IGr.bind hf (p := k) h
  | .read _ _ _, _, h => fun c => IGr.bind hf (h c)
theorem IGr.map {p : Iop Pos Col O} {a} (h : IGr lam p a) (g : O → O') : IGr lam (p.bind fun o => .done (g o)) a :=
  List.append_nil a ▸ IGr.bind (f := fun o => .done (g o)) (b := []) (fun _ => rfl) h
theorem Gr.lift : ∀ {p : Proto O} {a}, Gr lam p a → IGr lam (Iop.lift p : Iop Pos Col O) a
  | .done _, _, h => h
  | .send _ _, _, h => fun m => (h m).lift
  | @Proto.coin _ _ _ _ _, _, ⟨x, a, e, le, h⟩ => ⟨x, a, e, le, fun c => (h c).lift⟩
theorem igr_read [Inhabited Col] (j) : ∀ l : List Pos, IGr lam (Iop.readAll j l : Iop Pos Col _) []
  | [] => rfl
  | _ :: l => fun _ => (igr_read j l).map _
end

variable {B F F' St J Pos Col Sh : Type} [Field B] [Fintype B] [Field F] [Fintype F] [Algebra B F] [Inhabited Col]
variable [Algebra F2 F] [Field F'] [Fintype F'] [Algebra F2 F'] [Fintype St] [Fintype J]
variable (A : Sh → Lst B F Pos Col F' St J) (e : Basis J F2 F) {es : J → F} {E : Sh → Ent} {bd : Sh → List ℕ} {Str Ans : Type}
  [Fintype Ans]
/-- After the list is named, answers grind the bits of its steps and of its entry. -/
def Grinds (E : Sh → Ent) (bd : Sh → List ℕ) (δ : ℝ) (fmt : (ver 7 A e es).Format Str Ans) : Prop :=
  ∀ x, Draws δ _ (fmt.2 x) ((E x).lv0.gf :: ((A x).T.bits 5 7 (bd x) ++ bits (E x).top (E x).ins))
end Seal
