import BlockCiphers.SchemeSecurity.Background.Arithmetic.ComparingSecurityLevels
import BlockCiphers.SchemeSecurity.Encryption.ExponentialTimeBounds
import BlockCiphers.SchemeSecurity.Encryption.ExponentialTimePrimitives
import ThreeXors.Background.Circuits.SeedGuessingBound
import ThreeXors.PublicKeys.Encryption.EncryptionFromTables
import Foundations.Bridge.Queries
import Foundations.Bridge.Written
import Foundations.Math.Diagonal

/-! Compressed tables with a sufficient saving and a generator, both drawn from random strings and secure at level
`2^(n^β)` with `β > 1`, give encryption computable in time `2^O(n)` (`ccaInTime_of_drawn`). It is correct and secure
against chosen ciphertexts at level `2^(n^β')` for any `β' < β`. -/

open scoped Classical

section
noncomputable section

namespace Pke.IndependentFactors

open Filter

/-- Factors polynomial in `n` and `2 ^ p` are absorbed by the saving. -/
theorem Saves.eventually_pow_le {p ℓ f : ℕ → ℕ} {α : ℝ} (h : Saves p ℓ) (hf : UpExp f α) (i k : ℕ) :
    ∀ᶠ n in atTop, (f n + 2 ^ (i * p n)) ^ k ≤ 2 ^ ℓ n := by
  obtain ⟨j, hj⟩ := hf.exists_eventually_le_pow
  filter_upwards [hj, h ((2 * j + i + 1) * k), tendsto_log2.eventually_ge_atTop 1] with n hj saving log
  have sum : f n + 2 ^ (i * p n) ≤ 2 ^ ((n.log2 + 1) * j + i * p n + 1) :=
    (Nat.add_le_add_right (hj.trans (pow_le_two_pow_log2 n j)) _).trans (pow_add_pow_le le_rfl ..)
  refine (pow_le_pow_mul sum k).trans (Nat.pow_le_pow_right two_pos (le_trans ?_ saving))
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right k (by nlinarith)

theorem Saves.add {p m ℓ : ℕ → ℕ} (h : Saves p ℓ) (h' : Saves m ℓ) : Saves (fun n => p n + m n) ℓ := fun k => by
  filter_upwards [h (2 * k), h' (2 * k)] with n h h'
  simp only [mul_assoc, mul_add] at h h' ⊢
  omega

/-- Subtracting a multiple of `p + 1` from a saving leaves a saving that still absorbs what it absorbed before. -/
theorem Saves.sub_of {p m ℓ : ℕ → ℕ} (h : Saves p ℓ) (h' : Saves m ℓ) (c : ℕ) :
    Saves m fun n => ℓ n - c * (p n + 1) := fun k => by
  filter_upwards [h (2 * c), h' (2 * k), tendsto_log2.eventually_ge_atTop 1] with n h h' log
  have : c * (p n + 1) ≤ c * (p n + n.log2) := by gcongr
  rw [mul_assoc] at h h'
  omega

end Pke.IndependentFactors
end
end

noncomputable section

set_option synthInstance.maxSize 4096

namespace Pke.IndependentFactors

open Pke.Keys Unif

open Filter Notions

/-- A family defined on the indices passing a test extends to every index. -/
private theorem UCca.exists_extend {α : Type} {e : α → Unif.Tree} {Q : α → Prop} (hQ : PDec e Q)
    {ω k r c : {a // Q a} → ℕ} {E : ∀ a, Cca.System (V (ω a)) (V (k a)) (V (r a)) F2 (V (c a))}
    (h : UCca (sub e Q) E) : ∃ Z, PBound e Z ∧ ExistsUCca e fun a _ _ _ _ E' => ∀ pass : Q a,
      (∀ δ, (E ⟨a, pass⟩).Correct δ → E'.Correct δ) ∧
        ∀ S S' ε, (E ⟨a, pass⟩).Secure S ε → (S' + 1) * Z a ≤ S → E'.Secure S' ε := by
  classical
  obtain ⟨i, hi⟩ := (((h.secret.addNat h.key_len).addNat h.coins).addNat h.text).pbound
  obtain ⟨B, hB, le⟩ := (((PBound.size (e := e)).add (.const 1)).pow i).exists_ptime
  obtain ⟨E', hE', same⟩ := h.exists_pad (hB.pull _ ptree_sub) fun a => (hi a).trans (le a.1)
  refine ⟨fun a => 4 * B a + 4, by ptime, B, B, B, B,
    fun a => ⟨fun x => if pass : Q a then (E' ⟨a, pass⟩).key x else 0,
      fun pk m x => if pass : Q a then (E' ⟨a, pass⟩).enc pk m x else 0,
      fun x y => if pass : Q a then (E' ⟨a, pass⟩).dec x y else 0⟩,
    ⟨hB, hB, hB, hB, .dite hQ.weaken ?_ (by ptime), .dite hQ.weaken ?_ (by ptime), .dite hQ.weaken ?_ (by ptime)⟩,
    fun a pass => by simpa only [pass, dite_true] using same ⟨a, pass⟩⟩
  · exact hE'.key.pull (fun p : {p : Σ a, V (B a) // Q p.1} => ⟨⟨p.1.1, p.2⟩, p.1.2⟩) .self
  · exact hE'.enc.pull (fun p : {p : Σ a, V (B a) × F2 × V (B a) // Q p.1} => ⟨⟨p.1.1, p.2⟩, p.1.2⟩) .self
  · exact hE'.dec.pull (fun p : {p : Σ a, V (B a) × V (B a) // Q p.1} => ⟨⟨p.1.1, p.2⟩, p.1.2⟩) .self

/-- Union bound for an event on the left part and an event on the right part of a uniform string. -/
private theorem pr_left_or_right_le {m n : ℕ} (P : V m → Prop) (P' : V n → Prop) :
    ((unif (V (m + n))).pr fun y => P (left y) ∨ P' (right y)) ≤ (unif (V m)).pr P + (unif (V n)).pr P' := by
  rw [← law_bijective (Fin.appendEquiv m n).bijective, pr_law]
  change ((unif _).pr fun y : V m × V n => P (left (Fin.append y.1 y.2)) ∨ P' (right (Fin.append y.1 y.2))) ≤ _
  simp only [left_append, right_append]
  exact (Law.pr_or_le ..).trans_eq (by rw [pr_unif_fst, pr_unif_snd])

variable {p ℓ m : ℕ → ℕ} {β β' : ℝ}

/-- Factors polynomial in `n`, `2 ^ p`, `2 ^ m` are absorbed by the saving, and the losses `2 ^ O(n)` by lowering
the exponent. The string for the tables and the string for the generator are drawn jointly. -/
theorem ccaInTime_of_drawn (tables : TablesInTimeAt p ℓ β) (steps : DrawnSteps m β)
    (hm : PTime (budget id) fun n => 2 ^ m n) (saves' : Saves m ℓ) (one : 1 < β) (lt : β' < β) : CcaInTime β' := by
  obtain ⟨w₁, Q₁, n₁, n₂, d, σ, Ω, K, K', A, R, X, saves, hw₁, hp, hQ₁, tables, good⟩ := tables
  obtain ⟨w₂, Q₂, N, c, G, hw₂, hQ₂, progs, steps⟩ := steps
  obtain ⟨j, hj⟩ := exists_nat_ge β
  have less : PTree (budget id) (budget m) := PTree.node ptime_level hm
  have hw₂' : PTime (budget id) w₂ := hw₂.pull id less
  have hw := hw₁.addNat hw₂'
  let Q (a : Σ n, V (w₁ n + w₂ n)) := Q₁ ⟨a.1, left a.2⟩ ∧ Q₂ ⟨a.1, right a.2⟩
  have first : PTree (ext (budget id) fun n => V (w₁ n + w₂ n)) fun a =>
    ext (budget id) (fun n => V (w₁ n)) ⟨a.1, left a.2⟩ := ptree_ext.node (show PTime _ _ by ptime)
  have second : PTree (ext (budget id) fun n => V (w₁ n + w₂ n)) fun a =>
    ext (budget m) (fun n => V (w₂ n)) ⟨a.1, right a.2⟩ := (less.pull _ ptree_ext).node (show PTime _ _ by ptime)
  have hQ : PDec _ Q := (hQ₁.pull _ first).and (hQ₂.pull _ second)
  let t (a : {a // Q a}) : {a // Q₁ a} := ⟨_, a.2.1⟩
  let s (a : {a // Q a}) : {a // Q₂ a} := ⟨_, a.2.2⟩
  replace tables := tables.pull (e' := sub (ext (budget id) fun n => V (w₁ n + w₂ n)) Q) t (first.pull _ ptree_sub)
  -- the small encoding
  let small (a : {a // Q a}) : Unif.Tree :=
    .node (enc (a.1.1, 2 ^ p a.1.1, n₁ (t a), n₂ (t a))) (ext (budget m) (fun n => V (w₂ n)) (s a).1)
  have code : PTime small fun a => (a.1.1, 2 ^ p a.1.1, n₁ (t a), n₂ (t a)) := PTree.self.fst
  have index : PTime small fun a => a.1.1 := code.fst
  have down : PTree (sub (ext (budget id) fun n => V (w₁ n + w₂ n)) Q) fun a => budget id a.1.1 :=
    ptree_ext.pull _ ptree_sub
  have le : PTree (sub (ext (budget id) fun n => V (w₁ n + w₂ n)) Q) small := PTree.node
    ((ptime_level.pull _ down).pair ((hp.pull _ down).pair (tables.rows.pair tables.cols))) (second.pull _ ptree_sub)
  replace progs := progs.pull (e' := small) s PTree.self.snd
  obtain ⟨Z₀, hZ₀, cca⟩ := exists_uCca_of_tables (D := fun a => 2 ^ p a.1.1) (z := fun a => a.1.1 ^ j)
    le tables code.snd.snd.fst code.snd.snd.snd progs code.snd.fst (by ptime)
  obtain ⟨k₀, hk₀⟩ := exists_le_two_pow hw hZ₀
  obtain ⟨Y, Z₁, hY, hZ₁, ω₁, κ₁, ρ₁, c₁, E₁, hE₁, system⟩ := cca (m := fun a => (k₀ + 1) * a.1.1) (by ptime)
    ((ptime_two_pow_mul _).pull _ down).pbound
  obtain ⟨Z₂, hZ₂, ω₂, κ₂, ρ₂, c₂, E₂, hE₂, extended⟩ := hE₁.exists_extend hQ
  obtain ⟨Z₃, hZ₃, ω₃, κ₃, ρ₃, c₃, E₃, hE₃, drawn⟩ := hE₂.exists_draw (.cube hw)
  obtain ⟨k₁, hk₁⟩ := exists_le_two_pow hw hZ₁
  obtain ⟨k₂, hk₂⟩ := exists_le_two_pow (Q := Q) hw (hZ₂.pull _ ptree_sub)
  obtain ⟨k₃, hk₃⟩ := exists_le_two_pow_budget hZ₃
  obtain ⟨k₄, hk₄⟩ := exists_le_two_pow hw tables.points
  obtain ⟨k₅, hk₅⟩ := exists_le_two_pow hw (progs.seed.pull id le).pbound
  -- `Y` is a factor polynomial in `n`, `2 ^ p` and `2 ^ m`
  let B (a : {a // Q a}) := a.1.1 + n₁ (t a) + n₂ (t a) + 2 + 2 ^ (p a.1.1 + m a.1.1)
  have number {f : {a // Q a} → ℕ} (le : ∀ a, f a ≤ B a := by
      intro a
      have := Nat.two_pow_pos (p a.1.1)
      have := Nat.pow_le_pow_right two_pos ((p a.1.1).le_add_right (m a.1.1))
      have := Nat.pow_le_pow_right two_pos ((m a.1.1).le_add_left (p a.1.1))
      simp only [B, id]
      omega) := ((PTime.pbound (e := fun a => enc (B a)) PTree.self).of_le le).size_enc_nat
  obtain ⟨b, hb, string⟩ := (PBound.size (e := ext (budget m) fun n => V (w₂ n))).exists_forall_le
    (PSpace.cube hw₂).bounded
  obtain ⟨i, hi⟩ := (hY.pull_of_size (e' := fun a => enc (B a)) id (PBound.size_node
    (PBound.size_node number (PBound.size_node number (PBound.size_node number number)))
    ((hb.pull_of_size (fun a : {a // Q a} => a.1.1) (PBound.size_node number number)).of_le
      fun a => string (s a).1))).exists_le_pow fun a => (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  refine ⟨ω₃, κ₃, ρ₃, c₃, E₃, hE₃, ?_⟩
  filter_upwards [good, steps, eventually_gt_atTop 0,
    (saves.add saves').eventually_pow_le ((UpExp.id.const_mul (k₄ + 1)).add_max (.const 2)) 1 i,
    eventually_pow_mul_le_level one lt 2 (8 * (k₁ + k₂ + k₃ + k₅ + 1))] with n good steps pos saving room
  have rare := (pr_left_or_right_le ..).trans (add_le_add good steps)
  obtain ⟨W, hW⟩ : ∃ W, W = 2 ^ ((k₁ + k₂ + k₃ + k₅ + 1) * n) := ⟨_, rfl⟩
  rw [mul_assoc, pow_mul', ← hW] at room
  have below {k : ℕ} (le : k ≤ k₁ + k₂ + k₃ + k₅ + 1 := by omega) : 2 ^ (k * n) ≤ W :=
    hW ▸ Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right n le)
  have two : 2 ≤ W := (Nat.le_self_pow (by omega) 2).trans (below (k := 1))
  have seed (y pass) (step : Pseudorandom (level β n) (1 / level β n) (G (s ⟨⟨n, y⟩, pass⟩))) :
      (1 : ℝ) / 2 ^ N (s ⟨⟨n, y⟩, pass⟩) ≤ 2 * (1 / level β n) := by
    have short : N (s ⟨⟨n, y⟩, pass⟩) ≤ W := (hk₅ ⟨⟨n, y⟩, pass⟩ pos).trans below
    have circ := (progs.progs.hasProgs ⟨⟨n, y⟩, pass⟩).hasCirc
    generalize s ⟨⟨n, y⟩, pass⟩ = a at step short circ ⊢
    have large : 4 * (N a + 1) ≤ W ^ 8 * (level β' n + 1) ^ 2 := by monomial_bound two
    have := BiasedNoise.step_le_two_pow ⟨circ, step⟩ (large.trans ((mul_comm ..).trans_le room))
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (Nat.cast_pos.2 (level_pos ..)), one_mul, ← pow_succ']
    exact_mod_cast this
  have list := (level_le_two_pow hj pos).2
  have high := level_pos β n
  have low := level_pos β' n
  generalize level β n = S at *
  generalize level β' n = S' at *
  have size : (((S' + 1) * W + 1) * W + 1) * W * 3 + 6 ≤ W ^ 8 * (S' + 1) := by monomial_bound two
  have room' : W ^ 8 * (S' + 1) ≤ S :=
    le_trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (Nat.le_self_pow two_ne_zero _)) room
  have small {x : ℕ} (le : x ≤ W ^ 8 * (S' + 1)) : x * (1 / S : ℝ) ≤ 1 / S' :=
    mul_one_div_le_one_div low (by exact_mod_cast le_trans (by nlinarith) room)
  have : (0 : ℝ) ≤ 1 / S := by positivity
  refine (drawn n ((S' + 1) * W) S' (4 * (1 / S))
    (((((S' + 1) * W + 1) * W + 1) * W * 3 + 2 : ℕ) * (1 / S)) _ (by positivity) (by positivity)
    (le_trans (Law.pr_mono _ fun y bad => ?_) rare)
    (Nat.mul_le_mul_left _ ((hk₃ n pos).trans below))).imp
    (fun right => right.trans (le_trans (by push_cast; linarith) (small (x := 6) (by omega))))
    fun safe τ _ A₁ A₂ q₁ q₂ => (safe τ A₁ A₂ q₁ q₂).trans (le_trans (by push_cast; linarith) (small size))
  refine not_and_or.1 fun ⟨⟨pass₁, correct, secure, point, cells⟩, pass₂, step⟩ => ?_
  have pass : Q ⟨n, y⟩ := ⟨pass₁, pass₂⟩
  have seed := seed y pass step
  have short := (Nat.pow_le_pow_iff_right one_lt_two).1 (hk₄ ⟨⟨n, y⟩, pass⟩ pos)
  have factor : Y ⟨⟨n, y⟩, pass⟩ ≤ 2 ^ ℓ n := (hi _).trans (le_trans (Nat.pow_le_pow_left (by
    simp only [B, add_mul, one_mul] at short ⊢
    omega) i) saving)
  have le := (hk₁ ⟨⟨n, y⟩, pass⟩ pos).trans below
  obtain ⟨right, safe⟩ := system ⟨⟨n, y⟩, pass⟩ (by positivity) (by simpa using correct) point
    ((hk₀ _ pos).trans_lt (Nat.pow_lt_pow_right one_lt_two (by simp [add_mul, pos])))
    (le_trans (by rw [mul_comm]; gcongr) cells) S (((S' + 1) * W + 1) * W) _ secure step
    (le_trans (Nat.mul_le_mul_left _ le) (le_trans (by omega) room'))
  dsimp only at right safe le
  obtain ⟨right', safe'⟩ := extended ⟨n, y⟩ pass
  have twice : (2 : ℝ) / 2 ^ n ^ j ≤ 2 * (1 / S) := by rw [div_eq_mul_one_div]; gcongr
  refine bad ⟨right' _ (right.trans (by linarith)), safe' _ _ _ (fun τ _ A₁ A₂ q₁ q₂ => (safe τ A₁ A₂ q₁ q₂).trans ?_)
    (Nat.mul_le_mul_left _ ((hk₂ ⟨⟨n, y⟩, pass⟩ pos).trans below))⟩
  calc _ ≤ (((((S' + 1) * W + 1) * W : ℕ) + 1) * W * (1 / S + 2 * (1 / S)) + 2 * (1 / S) : ℝ) := by gcongr
    _ = _ := by push_cast; ring

end Pke.IndependentFactors
