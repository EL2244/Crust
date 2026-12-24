import Superlinear.Levels.Flatten
import Superlinear.Oracles.Pooling

/-! # Carrying tools from level to level

Each level has a new oracle and a larger batch. The tools of the lower levels survive both changes, and a program that
permutes one whole batch becomes a new tool. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
set_option synthInstance.maxSize 4096
variable {O : Oracle} {A : Type} [Strings A] {N N' b n κ w scale scale' : ℕ}

/-- A tool also works in larger batches. -/
theorem Permutes.of_dvd (P : Permutes O N b κ w) (batch : N ∣ N') : Permutes O N' b κ w :=
  fun A ω _ _ _ v length wide fits => (P A ω v length wide fits).mono batch le_rfl

@[inherit_doc Permutes.of_dvd]
theorem Multiprefix.of_dvd (M : Multiprefix O N b κ w) (batch : N ∣ N') : Multiprefix O N' b κ w :=
  ⟨M.pos, M.wide, fun v wide => (M.computes v wide).imp fun _ h => ⟨h.1.mono batch le_rfl, h.2⟩⟩

/-- A tool also works with an oracle that answers the old calls at twice their price. -/
theorem Permutes.change_oracle {O' : Oracle} (P : Permutes O N b κ w) (includes : Runs O' n O.kernel (2 * O.price))
    (same : O'.guessPrice = O.guessPrice) : Permutes O' (n * N) b (2 * κ) w :=
  fun A ω _ _ _ v length wide fits => (Runs.change_oracle includes same (P A ω v length wide fits)).le (by linarith)

@[inherit_doc Permutes.change_oracle]
theorem Multiprefix.change_oracle {O' : Oracle} (M : Multiprefix O N b κ w)
    (includes : Runs O' n O.kernel (2 * O.price)) (same : O'.guessPrice = O.guessPrice) :
    Multiprefix O' (n * N) b (2 * κ) w :=
  ⟨Nat.mul_pos two_pos M.pos, M.wide, fun v wide =>
    (M.computes v wide).imp fun _ h => ⟨(Runs.change_oracle includes same h.1).le (by linarith), h.2⟩⟩

/-- The oracle that does nothing is easily removed. -/
theorem Oracle.none_removable {H : ℕ} (pos : 0 < H) : (Oracle.none H).Removable H :=
  ⟨⟨0, fun _ _ _ _ _ => ⟨_, IsSignedSum.one.mono (Nat.zero_le _),
    .zero (by positivity) fun _ => sub_eq_zero.2 prod_const_one.symm⟩⟩, pos, le_rfl⟩

theorem Oracle.Removable.mono (h : O.Removable scale) (le : scale ≤ scale') : O.Removable scale' :=
  ⟨h.pooled.imp fun _ pooled E large Λ _ budget => (pooled E large Λ budget).mono (Nat.mul_le_mul_right E le) le_rfl,
    h.pos, h.le.trans le⟩

/-- To permute, one type of addresses and one word length are enough. Longer words are cut into pieces. -/
theorem Permutes.of_words [Finite A] (length : len A = b) (pos : 0 < w)
    (h : Runs O N (fun (x : (A → A) × (A → Word w)) Y => moves x.1 x.2 Y) (κ * 2 ^ b * w)) :
    Permutes O N b (2 * κ) w := by
  refine .of_addresses A length fun ω _ v wide fits => ?_
  have room : len ω ≤ len (Fin (v / w + 1) → Word w) := by lengths; linarith [Nat.lt_mul_div_succ v pos]
  have input : HasCirc (fun (x : (A → A) × (A → ω)) (k : Fin (v / w + 1)) =>
      (x.1, fun i => recode (Fin (v / w + 1) → Word w) (x.2 i) k)) 0 := IsProj.hasCirc (by fun_prop)
  have output : HasCirc (fun (Y : A → ω) (k : Fin (v / w + 1)) (i : A) =>
      recode (Fin (v / w + 1) → Word w) (Y i) k) 0 := IsProj.hasCirc (by fun_prop)
  have pieces := (h.each (Fin (v / w + 1)) (dvd_mul_right N _)).substitute input output
    fun _ _ same => funext fun i => recode_injective room (funext fun k => congrFun (congrFun same k) i)
  refine pieces.finish (fun x Y => ?_) ?_
  · simp only [tensor, moves, prod_ind]
    exact ind_congr ⟨fun h k => ⟨h.1, fun i => by rw [h.2]⟩,
      fun h => ⟨(h 0).1, fun i => recode_injective room (funext fun k => (h k).2 i)⟩⟩
  · lengths
    linarith [Nat.mul_le_mul_left (κ * 2 ^ b) (Nat.add_le_add (Nat.div_mul_le_self v w) wide)]

/-- A program that permutes `n` arrays at once is a tool that works in batches of `n`. -/
theorem Permutes.of_batch [Fintype A] (length : len A = b) (pos : 0 < w)
    (h : Runs O 1 (permuteBatch (Fin n) A (Word w)) (n * (κ * 2 ^ b * w))) : Permutes O n b (2 * κ) w := by
  have input : HasCirc (fun z : Fin n → (A → A) × (A → Word w) =>
      (fun i : Fin n × A => (z i.1).1 i.2, fun i : Fin n × A => (z i.1).2 i.2)) 0 := by gates
  have output : HasCirc (fun (Y : Fin n → A → Word w) (i : Fin n × A) => Y i.1 i.2) 0 := by gates
  have copies : Runs O 1 (tensor (Fin n) fun (z : (A → A) × (A → Word w)) Y => moves z.1 z.2 Y)
      (Fintype.card (Fin n) * (κ * 2 ^ b * w)) :=
    (h.substitute input output (Equiv.curry _ _ _).symm.injective).finish (fun _ _ => tensor_moves _ _ _) (by simp)
  exact .of_words length pos (copies.apart.mono (by simp) le_rfl)

end Superlinear.Recursion
