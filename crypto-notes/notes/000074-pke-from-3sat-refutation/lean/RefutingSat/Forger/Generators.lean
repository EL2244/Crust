import RefutingSat.Forger.Tree
import RefutingSat.Forger.Cipher
import Shared.LinearAlgebra.GrowthTactic

/-!
# Generators with very short keys (Proposition 11.19, first part)

The forger's cipher doubles its key as soon as there are more clauses per variable than turns. For quasi-polynomial
hardness, a power of `log n` is enough. The tree then stretches the key to any quasi-polynomial length.
-/

noncomputable section
namespace RefutingSat
open Complexity Cryptography Finset Filter

/-- Refutation is quasi-polynomially hard with any polylogarithmic number of clauses per variable. -/
def Stretches (k : ℕ) : Prop := ∀ c, ∀ᶠ v in atTop, PartiteHard k (2 ^ v) (v ^ c * 2 ^ v) (2 ^ v ^ c)

variable {X : Type} [Bits X] {k n m e : ℕ}

theorem HasGenerator.mono {lam N N' w L L' : ℕ} (h : HasGenerator lam N w L) (fewer : N' ≤ N) (level : L' ≤ L) :
    HasGenerator lam N' w L' :=
  have ⟨ι, finite, nonempty, G, simple, looks⟩ := h
  ⟨ι, finite, nonempty, G, simple, fun n few => (looks n (few.trans fewer)).imp fun _ h =>
    h.mono (Nat.pow_le_pow_right two_pos level) (inv_two_pow_le level)⟩

/-- Empty clauses are easy to refute. -/
theorem PartiteHard.width_pos [NeZero n] {S : ℕ} (hard : PartiteHard k n m S) (pos : 0 < m) : 0 < k := by
  refine Nat.pos_of_ne_zero fun empty => ?_
  subst empty
  have := hard (fun _ => 1) (IsProj.const _).hasCirc fun Φ x solves _ =>
    solves ⟨0, pos⟩ (fun l => l.elim0) fun l => l.elim0
  rw [Law.pr_eq_one _ fun _ => rfl] at this
  linarith

/-- The formula for a star goes through all clauses, of which there are at most `2 ^ e`. -/
theorem hasFormula_star {C : X → Clause k n} {key : X → Option (Fin k × Fin n) → F2} (hC : IsProj C)
    (hkey : ∀ a, IsProj (key · a)) (short : len (Clause k n) ≤ e) (narrow : k ≤ e) :
    HasFormula (fun x => star (C x) (key x)) (7 * (2 ^ e * 2 ^ e)) (e + 3) := by
  have lt := Nat.lt_two_pow_self (n := e)
  have equal {f : X → F2} (hf : IsProj f) (b : F2) {d} : HasFormula (fun x => f x + b + 1) 2 d :=
    ((HasFormula.proj hf).add (.proj (.const (b + 1)))).congr fun _ => add_assoc ..
  have term (C' : Clause k n) : HasFormula (fun x => (∏ j, (bit j (C x) + bit j C' + 1)) * star C' (key x))
      (2 ^ e * 2 + (2 + 2 ^ e * 2)) (e + 3) :=
    ((HasFormula.prod (d := 0) e univ (by rw [card_univ, card_idx]; omega) two_pos fun j _ =>
      equal (hC.bit j) (bit j C')).mono le_rfl (by omega)).mul
      ((((HasFormula.proj (d := e) (.const _)).mul (.proj (hkey none)))).mul
        ((HasFormula.prod (d := 0) e univ (by simp; omega) two_pos fun l _ =>
          equal (hkey (some (l, (C' l).1))) (C' l).2).mono le_rfl (by omega)))
  refine ((HasFormula.sum univ fun C' _ => term C').congr fun x => by simp [← ite_eq_prod_bits]).mono ?_ le_rfl
  have := (card_le_two_pow_len (α := Clause k n)).trans (Nat.pow_le_pow_right two_pos short)
  rw [card_univ]
  nlinarith [Nat.two_pow_pos e]

/-- A key of `2 ^ w` bits gives `2 ^ w ^ c` outputs at the level `w ^ c`. The formulas have `2 ^ √w` variables. -/
theorem Stretches.generators (hard : Stretches k) (c : ℕ) :
    ∀ᶠ w in atTop, ∀ lam ≥ 2 ^ w, HasGenerator lam (2 ^ w ^ c) w (w ^ c) := by
  obtain ⟨C, budget_le⟩ := exists_budget_le_two_pow 7
  have numbers : ∀ᶠ w : ℕ in atTop, C + 2 ^ (k + 2) + 6 ≤ w ∧ w ≤ w.sqrt ^ 3 ∧ 2 * k ^ 2 ≤ 2 ^ w.sqrt ∧
      w ^ (c + 3) ≤ 2 ^ w.sqrt ∧ w ^ (c + 3) + w ^ (c + 4) * 2 ^ w.sqrt < 2 ^ w ∧
      w ^ (c + 4) * 2 ^ w.sqrt * (k * (2 ^ w.sqrt + 1)) ≤ 2 ^ w ∧ 3 * (k * (w.sqrt + 1)) + 3 ≤ w := by growth
  have root : Tendsto (fun w : ℕ => w.sqrt) atTop atTop := by growth
  filter_upwards [numbers, root.eventually (hard (3 * (c + 4)))]
    with w ⟨large, cube, wide, few_turns, few_clauses, short, depth⟩ hard lam long
  generalize w.sqrt = v at *
  have six : 6 ≤ w := (Nat.le_add_left 6 _).trans large
  have power {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right two_pos h
  -- The cipher has the level `a`, makes `J` turns and has `m` clauses.
  obtain ⟨a, ha⟩ : ∃ a, a = w ^ (c + 2) := ⟨_, rfl⟩
  have level : 2 * w ^ c + w ≤ a := by
    have := Nat.one_le_pow c w (by omega)
    rw [ha, pow_add]
    nlinarith [Nat.mul_le_mul_left (w ^ c) (show w + 2 ≤ w ^ 2 by nlinarith)]
  replace hard := hard.mono (m' := w ^ (c + 4) * 2 ^ v) (S' := 2 ^ w ^ (c + 4))
    (by rw [pow_mul]; gcongr) (power (by rw [pow_mul]; gcongr))
  obtain ⟨J, hJ⟩ : ∃ J, J = a * w := ⟨_, rfl⟩
  rw [show w ^ (c + 4) = J * w by rw [hJ, ha]; rfl, show w ^ (c + 3) = J by rw [hJ, ha]; rfl] at *
  have turns : (C + 2 ^ (k + 2) + 6) * a ≤ J := by rw [hJ, mul_comm]; exact Nat.mul_le_mul_left a large
  rw [add_mul, add_mul] at turns
  let K := Fin J × Option (Fin k × Fin (2 ^ v))
  have room : 2 * Fintype.card K + 1 ≤ J * w * 2 ^ v := by
    have : 2 * k < 2 ^ (k + 2) := by linarith [k.lt_two_pow_self, pow_add 2 k 2]
    have : J * (2 * k + 3) * 2 ^ v ≤ J * w * 2 ^ v := by gcongr; omega
    have := Nat.le_mul_of_pos_right J (Nat.two_pow_pos v)
    simp only [K, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    linarith [show 1 ≤ J by omega]
  have cipher := (hard.mono le_rfl ((budget_le a (by omega) _ le_rfl).trans
    (power (le_trans (by omega) (Nat.le_mul_of_pos_right J (by omega)))))).isCipher (J := J) (a := a)
    (short.trans (power (by omega))) (Nat.two_pow_pos a) wide (by omega)
      (lt_of_lt_of_le (by omega) (power (a := w) (by omega)))
  generalize J * w * 2 ^ v = m at *
  have k_pos := hard.width_pos (by omega)
  obtain ⟨place⟩ : Nonempty (Option (Fin 2 × K) ↪ Fin m) := Function.Embedding.nonempty_of_card_le <| by
    rwa [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have length : len (Clause k (2 ^ v)) = k * (v + 1) := by
    rw [len_fun, len_prod, len_fin, Nat.clog_pow _ _ one_lt_two, len_F2, Fintype.card_fin]
  have : Nonempty (Idx (Fin J → Formula k (2 ^ v) m)) := ⟨⟨⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, k_pos⟩, .inr ()⟩⟩
  refine hasGenerator_of_cipher (K := K) (ε := J / (2 ^ a : ℕ) + m / 2 ^ a)
    (dec := fun (text : Fin J → Formula k (2 ^ v) m) key o => decrypt text (fun t x => key (t, x)) (place o))
    ?_ (fun o => ?_) (fun message => ?_) (by omega) long (Nat.two_pow_pos _) ?_
  · classical
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨Faithful.inj, ?_⟩
    rw [Fintype.card_fun (β := F2), card_idx, len_fun, len_fun, length]
    simp [pow_mul', pow_succ]
  · refine (HasFormula.sum univ fun t _ => hasFormula_star
      ((IsProj.apply (place o)).comp ((IsProj.apply t).comp IsProj.id.fst))
      (fun x => (IsProj.apply (t, x)).comp IsProj.id.snd) length.le (Nat.le_mul_of_pos_right k v.succ_pos)).mono
      (le_trans ?_ (power depth)) (by omega)
    have few := few_turns.trans (power (v.le_succ.trans (Nat.le_mul_of_pos_left (v + 1) k_pos)))
    generalize k * (v + 1) = e at few
    rw [card_univ, Fintype.card_fin, pow_add, pow_mul']
    linarith [Nat.mul_le_mul_right (2 ^ e * 2 ^ e) few, Nat.one_le_pow 3 _ (Nat.two_pow_pos e)]
  · obtain ⟨μ, right, looks⟩ := cipher (Function.extend place message 0)
    refine ⟨_, fun _ mem => ?_, looks.mono (power (by omega)) le_rfl⟩
    obtain ⟨c, hc, rfl⟩ := Law.mem_support_map.1 mem
    exact ⟨fun x => c.2 x.1 x.2, funext fun o => (congrFun (right c hc) _).trans (place.injective.extend_apply ..)⟩
  · refine le_trans (le_of_eq ?_) (mul_inv_two_pow_le (c := (2 ^ w ^ c * (J + m) : ℕ)) (L' := a) (w ^ c + w) ?_
      (by omega))
    · push_cast; ring
    · rw [pow_add]; exact_mod_cast Nat.mul_le_mul_left _ few_clauses.le

end RefutingSat
