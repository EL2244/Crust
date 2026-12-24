import RowLevels.TowerDefs
/-! Ground bits: along every path the coins carry the listed bits, and each label is at most 2^b / 2^lam. -/
open Finset
open scoped Classical NNReal
namespace Seal
open PolyMultLevels FoldTowerTests BlockRowFolds
variable {O O' : Type} (lam : ℕ)
def Gr : Proto O → List ℕ → Prop
  | .done _, bs => bs = []
  | .send _ k, bs => ∀ m, Gr (k m) bs
  | @Proto.coin _ ε _ _ k, bs => ∃ b bs', bs = b :: bs' ∧ ε ≤ 2 ^ b / 2 ^ lam ∧ ∀ c, Gr (k c) bs'
variable {lam}
theorem Gr.bind {f : O → Proto O'} {b : List ℕ} (hf : ∀ o, Gr lam (f o) b) : ∀ {p : Proto O} {a}, Gr lam p a →
    Gr lam (p.bind f) (a ++ b)
  | .done o, _, h => by obtain rfl : _ = [] := h; exact hf o
  | .send _ _, _, h => fun m => Gr.bind hf (h m)
  | @Proto.coin _ _ _ _ _, _, ⟨x, a, e, le, h⟩ => ⟨x, a ++ b, e ▸ rfl, le, fun c => Gr.bind hf (h c)⟩
theorem Gr.map {p : Proto O} {a} (h : Gr lam p a) (g : O → O') : Gr lam (p.bind fun o => .done (g o)) a :=
  List.append_nil a ▸ Gr.bind (f := fun o => .done (g o)) (b := []) (fun _ => rfl) h

variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F] {X : ℕ}
  (h1 : (1 / Fintype.card F : ℝ≥0) ≤ 2 ^ X / 2 ^ lam)
include h1
theorem two_le : (2 / Fintype.card F : ℝ≥0) ≤ 2 ^ (X + 1) / 2 ^ lam := by
  rw [pow_succ', mul_div_assoc, div_eq_mul_one_div]; gcongr
variable {V : Type} [AddCommGroup V] [Module F V]
theorem gr_cube : ∀ n (w : (Fin n → Bool) → Module.Dual F V) v, Gr lam (cubeRounds n w v) (List.replicate n (X + 1))
  | 0, _, _ => rfl
  | n + 1, _, _ => fun _ => ⟨_, _, rfl, two_le h1, fun _ => (gr_cube n _ _).map _⟩
theorem gr_switch : ∀ m q (s : ℕ → Module.Dual F V) v, Gr lam (switch m q s v) (List.replicate m X)
  | 0, _, _, _ => rfl
  | m + 1, _, _, _ => fun _ => ⟨_, _, rfl, h1, fun _ => gr_switch m _ _ _⟩
theorem gr_run (l : Lvl B F) {τ gf gz : ℕ} {εf εχ ε₈ : ℝ≥0} (hf : εf + εχ + 2 / Fintype.card F ≤ 2 ^ gf / 2 ^ lam)
    (hz : ε₈ ≤ 2 ^ gz / 2 ^ lam) : ∀ {h} (z : l.c.Pts τ (h + 1)) v s w cl, Gr lam (l.run εf εχ ε₈ z v s w cl)
      (List.replicate (h + 1) gf ++ X :: (List.replicate l.ν (X + 1) ++ [gz]))
  | 0, _, _, _, _, _ => fun _ => ⟨_, _, rfl, hf, fun _ => Gr.map (p := l.tail _ _ _ _ _) (fun _ => ⟨_, _, rfl, h1, fun _ =>
      Gr.bind (fun _ _ => ⟨_, _, rfl, hz, fun _ => rfl⟩) (gr_cube h1 _ _ _)⟩) _⟩
  | _ + 1, _, _, _, _, _ => fun _ => ⟨_, _, rfl, le_trans (by gcongr; exact le_self_add) hf, fun _ _ =>
      (gr_run l hf hz _ _ _ _ _).map _⟩
omit h1 in
variable (B lam X) in
/-- Stages whose labels are within the bits, level by level. -/
inductive Bits : (Y : Type) → Stage F Y → ℕ → List ℕ → Prop
  | last (L : Last B F) (Dom₀ As m) {ε₁ εζ εγ εq : ℝ≥0} {Q : Type} [Fintype Q] {t} (pts : Q → Fin t → B) {gf gz gg gq}
      (a : ε₁ ≤ 2 ^ gf / 2 ^ lam) (b : εζ ≤ 2 ^ gz / 2 ^ lam) (c : εγ ≤ 2 ^ gg / 2 ^ lam) (d : εq ≤ 2 ^ gq / 2 ^ lam) :
      Bits _ (L.stage Dom₀ As m ε₁ εζ εγ εq pts) gf (List.replicate L.R (X + 1) ++ (List.replicate L.ν (X + 1) ++ [gz, gg, gq]))
  | inner (l : Lvl B F) {Ξ Q J Y : Type} [Fintype Ξ] [Fintype Q] [Fintype J] [Fintype Y] {τ r t : ℕ} (a m : ℕ)
      (z : Ξ → l.c.Pts τ (r + 1)) {εs εf εχ ε₈ εq : ℝ≥0} (pts : Q → Fin t → B) (es : J → F) (bas) {up : Stage F Y} {gf gz gq b post}
      (hs : εs ≤ 2 ^ gf / 2 ^ lam) (hf : εf + εχ + 2 / Fintype.card F ≤ 2 ^ gf / 2 ^ lam) (hz : ε₈ ≤ 2 ^ gz / 2 ^ lam)
      (hq : εq + 1 / Fintype.card F ≤ 2 ^ gq / 2 ^ lam) (hu : Bits Y up b post) :
      Bits _ (l.stage a m z εs εf εχ ε₈ εq pts es bas up) gf
        ((List.replicate (r + 1) gf ++ X :: (List.replicate l.ν (X + 1) ++ [gz])) ++ b :: (gq :: List.replicate m X ++ post))
end Seal
