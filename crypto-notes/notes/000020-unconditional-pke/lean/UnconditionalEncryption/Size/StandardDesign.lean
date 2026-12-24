import UnconditionalEncryption.Estimates
import UnconditionalEncryption.Pad
import UnconditionalEncryption.Size.Algorithms
import UnconditionalEncryption.Size.Search
import Shared.Complexity.PolyTime.Calculus.Budget

/-!
# The parameters of Table 1 exist and are computed in polynomial time

All the numbers are powers of two, so the executions can be divided into groups as soon as a group is at least one
execution and at most all of them.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Filter Matrix
set_option synthInstance.maxSize 2048
set_option exponentiation.threshold 512

private theorem dvd_of_le {x y : ℕ} (hx : x.isPowerOfTwo) (hy : y.isPowerOfTwo) (le : x ≤ y) : x ∣ y := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  exact pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right one_lt_two).1 le)

/-- What the layout for the word length `w` requires: the look-ups fill a cell, the tables fill a group, and the groups fill
the `k` executions. -/
structure Divides (k N ν g w : ℕ) : Prop where
  w_pos : 0 < w
  g_le : g ≤ w
  cell : w ∣ ν
  group : N * (ν / w) ∣ 2 ^ (w + g)
  all : 2 ^ (w + g) ∣ k

theorem Estimates.divides {n ℓ p k N ν g w : ℕ} (est : Estimates n ℓ p k N ν) (length : IsWordLength n ℓ p w)
    (k_pow : k.isPowerOfTwo) (N_pow : N.isPowerOfTwo) (ν_pow : ν.isPowerOfTwo) (ℓ_le : ℓ ≤ k) (two_le : 2 ≤ p)
    (large : 2 ^ g ≤ p) : Divides k N ν g w := by
  obtain ⟨w_pow, long, short⟩ := length
  have pos {x : ℕ} : x.isPowerOfTwo → 0 < x := Nat.pos_of_isPowerOfTwo
  have p_le : p ≤ ν := (Nat.le_self_pow (by norm_num) p).trans est.le_ν
  have table : N * ν ≤ 2 ^ w := Nat.le_of_mul_le_mul_left (c := k) (hc := pos k_pow) <|
    calc k * (N * ν) ≤ k * N * ν * Nat.clog 2 p ^ 2 :=
          (mul_assoc _ _ _).ge.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.clog_pos one_lt_two two_le)))
      _ ≤ 2 ^ w * ℓ := est.lookups_le.trans long
      _ ≤ k * 2 ^ w := by rw [mul_comm]; gcongr
  have g_le : g ≤ w := (Nat.pow_le_pow_iff_right one_lt_two).1 <|
    large.trans (p_le.trans ((Nat.le_mul_of_pos_left _ (pos N_pow)).trans table))
  have address : w + g ≤ p ^ 399 := le_trans (b := p ^ 2) (by nlinarith only [g_le, short, two_le])
    (Nat.pow_le_pow_right (by omega) (by norm_num))
  have cell := dvd_of_le w_pow ν_pow (short.trans p_le)
  refine ⟨pos w_pow, g_le, cell, ?_,
    dvd_of_le ⟨_, rfl⟩ k_pow ((Nat.pow_le_pow_right two_pos address).trans (est.le_ℓ.trans ℓ_le))⟩
  obtain ⟨i, hi⟩ := N_pow
  obtain ⟨j, hj⟩ := ν_pow
  calc N * (ν / w) ∣ N * ν := Nat.mul_dvd_mul_left _ (Nat.div_dvd_of_dvd cell)
    _ ∣ 2 ^ w := dvd_of_le ⟨i + j, by rw [hi, hj, pow_add]⟩ ⟨_, rfl⟩ table
    _ ∣ 2 ^ (w + g) := pow_dvd_pow 2 (Nat.le_add_right _ _)

/-- The layout of Definition 14.2. -/
def Divides.layout {k N ν g w : ℕ} (h : Divides k N ν g w) : Layout k where
  w := w
  v := w + g
  perCell := ν / w
  groupSize := 2 ^ (w + g) / (N * (ν / w))
  groups := k / (2 ^ (w + g) / (N * (ν / w)))
  split := Nat.div_mul_cancel ((Nat.div_dvd_of_dvd h.group).trans h.all)

variable {α : Type} {e : α → Tree}

theorem Divides.computed {k H N ν w : α → ℕ} {g : ℕ} (h : ∀ a, Divides (k a) (N a) (ν a) g (w a)) (hk : PTime e k)
    (hN : PTime e N) (hν : PTime e ν) (hw : PTime e w) (k_pos : ∀ a, 0 < k a) (sparse : ∀ a, (2 * w a) ^ 5 ≤ H a) :
    Layout.Computed e (fun a => (h a).layout) H N ν := by
  have addresses : PBound e fun a => 2 ^ (w a + g) := hk.pbound.of_le fun a => Nat.le_of_dvd (k_pos a) (h a).all
  have v : PTime e fun a => w a + g := by ptime
  have groupSize := (PTime.powNat (.const 2) v addresses).divNat (hN.mulNat (hν.divNat hw))
  have v_le (a) : w a + g ≤ 2 * w a := by have := (h a).g_le; omega
  exact
    { w := hw, v, perCell := hν.divNat hw, groups := hk.divNat groupSize, groupSize, addresses, v_le
      v_pos a := (h a).w_pos.trans_le (Nat.le_add_right _ _)
      sparse a := (Nat.pow_le_pow_left (v_le a) 5).trans (sparse a)
      perCell_eq a := Nat.div_mul_cancel (h a).cell
      groupSize_eq a := Nat.div_mul_cancel (h a).group }

/-- The word lengths are listed in polynomial time. -/
theorem exists_wordLengths {n ℓ p : α → ℕ} (hn : PTime e n) (hℓ : PTime e ℓ) (hp : PTime e p) (le : ∀ a, 2 ^ p a ≤ n a) :
    ∃ (J : α → ℕ) (w : ∀ a, Fin (J a) → ℕ), PTime e J ∧ PTime e w ∧
      ∀ a, Function.Injective (w a) ∧ ∀ x, (∃ j, w a j = x) ↔ IsWordLength (n a) (ℓ a) (p a) x := by
  have power : PTime e fun a (x : Fin (p a + 1)) => 2 ^ x.val :=
    .lam (.fin hp.succ) <| .powNat (.const 2) (by ptime) <| (hn.weaken (ι := fun a => Fin (p a + 1))).pbound.of_le
      fun x => (Nat.pow_le_pow_right two_pos x.2.is_le).trans (le x.1)
  have test : PDec (ext e fun a => Fin (p a + 1)) fun x => IsWordLength (n x.1) (ℓ x.1) (p x.1) x.2 := by
    obtain ⟨table, computed, eq⟩ : ∃ table : ∀ a, Fin (p a + 1) → ℕ, PTime e table ∧ ∀ a x, table a x = 2 ^ x.val :=
      ⟨_, power, fun _ _ => rfl⟩
    refine PDec.congr (p := fun x => (∃ i, x.2.val = table x.1 i) ∧ n x.1 ≤ table x.1 x.2 * ℓ x.1) (by ptime) fun x => ?_
    simp only [eq, IsWordLength, x.2.is_le, and_true]
    exact and_congr_left' ⟨fun ⟨i, hi⟩ => ⟨⟨i, Nat.lt_two_pow_self.trans (hi ▸ x.2.2)⟩, hi⟩, fun ⟨i, hi⟩ => ⟨i, hi⟩⟩
  classical
  have listed := Listed.subtype (p := fun a (x : Fin (p a + 1)) => IsWordLength (n a) (ℓ a) (p a) x) (.fin hp.succ) test
  obtain ⟨φ, -, back⟩ := listed.exists_equivFin
  exact ⟨_, fun a j => ((φ a).symm j).1.val, (PTime.natCard listed).congr fun _ => Nat.card_eq_fintype_card.symm,
    .lam back.listed back.unlam, fun a => ⟨Fin.val_injective.comp (Subtype.val_injective.comp (φ a).symm.injective), fun x =>
      ⟨fun ⟨j, hj⟩ => hj ▸ ((φ a).symm j).2, fun hx => ⟨φ a ⟨⟨x, Nat.lt_succ_of_le hx.2.2⟩, hx⟩, by simp⟩⟩⟩⟩

/-- For large `p`, an execution of the protocol is small beside its look-ups. -/
theorem Estimates.cube_le {n ℓ p k N ν : ℕ} (est : Estimates n ℓ p k N ν) (large : 2 ^ 159 ≤ p) : N ^ 3 ≤ p ^ 228 :=
  calc N ^ 3 ≤ (p * p ^ 75) ^ 3 := Nat.pow_le_pow_left (est.N_le.trans (Nat.mul_le_mul_right _ large)) 3
    _ = p ^ 228 := by ring

/-- **The design of Table 1 is computed in polynomial time**, for all large `p`. -/
theorem exists_design : ∃ c₀ p₀ : ℕ, ∀ (α : Type) (e : α → Tree) (n ℓ p : α → ℕ), PTime e n → PTime e ℓ → PTime e p →
    (∀ a, Regime (n a) (ℓ a) (p a) ∧ p₀ ≤ p a) → ∃ D : ∀ a, Design (ℓ a),
      (∀ a, (D a).IsStandard c₀ (n a) (p a)) ∧
      Design.Computed e D fun a => bitsPerCell (n a) (p a) (D a).k (D a).protocol.N := by
  obtain ⟨c₀, k, G, k_ptime, pad, code⟩ := exists_pad
  obtain ⟨p₀, large⟩ := eventually_atTop.1 <| (eventually_estimates c₀).and <| (eventually_ge_atTop (2 ^ 159)).and <|
    eventually_ge_atTop (2 ^ extraAddressBits c₀)
  refine ⟨c₀, p₀, fun α e n ℓ p hn hℓ hp range => ?_⟩
  choose regime p₀_le using range
  choose estimates huge address using fun a => large _ (p₀_le a)
  choose k_pow k_le resilient using fun a => code (ℓ a) (regime a).pos
  have two_le (a) : 2 ≤ p a := le_trans (by norm_num) (huge a)
  have ℓ_le (a) : ℓ a ≤ k (ℓ a) := (Nat.le_mul_of_pos_left _ three_pos).trans <|
    (resilient a 1 fun h => one_ne_zero (congrFun h ⟨0, (regime a).pos⟩)).trans
      (hammingNorm_le_card_fintype.trans (Fintype.card_fin _).le)
  have k_pos (a) : 0 < k (ℓ a) := (regime a).pos.trans_le (ℓ_le a)
  have est (a N) := estimates a _ _ _ N (regime a) (k_pos a) (k_le a)
  have le_n (a) {d : ℕ} (le : d ≤ 400) : 2 ^ p a ^ d ≤ n a :=
    (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (two_pos.trans_le (two_le a)) le)).trans (regime a).two_pow_le
  -- The puzzle systems, by exhaustive search.
  obtain ⟨P, protocol, std⟩ := exists_protocol (e := e) (h := fun a => sparsity (p a)) (by unfold sparsity; ptime) <|
    hn.pbound.of_le fun a => (Nat.pow_le_pow_right two_pos ((est a _ rfl).cube_le (huge a))).trans (le_n a (by norm_num))
  replace est := fun a => est a _ (std a).N_eq
  -- The word lengths and their layouts.
  obtain ⟨J, w, J_ptime, w_ptime, lengths⟩ := exists_wordLengths hn hℓ hp fun a => by
    simpa only [pow_one] using le_n a (d := 1) (by norm_num)
  have length (a j) := ((lengths a).2 (w a j)).1 ⟨j, rfl⟩
  have divides (a j) := (est a).divides (length a j) (k_pow a) ⟨_, (std a).N_eq⟩ ⟨_, rfl⟩ (ℓ_le a) (two_le a) (address a)
  have hk : PTime e fun a => k (ℓ a) := k_ptime.pull ℓ hℓ
  have hN : PTime e fun a => (P a).N :=
    (protocol.outer.blocks.mulNat protocol.outer.H_ptime).mulNat (protocol.inner.blocks.mulNat protocol.outer.H_ptime)
  have hν : PTime e fun a => bitsPerCell (n a) (p a) (k (ℓ a)) (P a).N :=
    PTime.pull (f := fun t => 2 ^ Nat.log 2 t) (PTree.snd ptree_budget_log) _
      (hn.divNat ((hk.mulNat hN).mulNat (((PTime.const 2).clog hp).powConst 2)))
  have padded : UCirc e (fun a (κ : Str (k (ℓ a))) => G (ℓ a) *ᵥ κ) fun a => c₀ * ℓ a :=
    (pad.pull ℓ hℓ).mono fun a => by rw [max_eq_left (regime a).pos]
  refine ⟨fun a => ⟨P a, k (ℓ a), G (ℓ a), J a, fun j => (divides a j).layout⟩, fun a => ?_, ?_⟩
  · exact
      { protocol := std a, k_pow := k_pow a, k_le := k_le a, resilient := resilient a, padCircuit := padded.hasCirc a
        w_injective := (lengths a).1, w_iff := (lengths a).2, v_eq _ := rfl
        perCell_eq j := Nat.div_mul_cancel (divides a j).cell
        groupSize_eq j := Nat.div_mul_cancel (divides a j).group }
  · exact
      { ℓ_ptime := hℓ, k := hk, lengths := J_ptime, protocol, pad := ⟨c₀, padded⟩, ℓ_le
        layout := Divides.computed (fun x : Σ a, Fin (J a) => divides x.1 x.2) hk.weaken hN.weaken hν.weaken w_ptime.unlam
          (fun x => k_pos x.1) fun x => (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (length x.1 x.2).2.2) 5).trans <|
            (le_two_pow_sparsity _).trans (std x.1).H_eq.ge
        le_ν a := ((est a).cube_le (huge a)).trans <|
          (Nat.pow_le_pow_right (two_pos.trans_le (two_le a)) (by norm_num)).trans (est a).le_ν }

end UnconditionalEncryption
