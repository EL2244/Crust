import VrfRefine.AsconRing.Proof.Tables
/-! # The orders of wires, constraints, masks, columns and products are one to one -/
noncomputable section
namespace VrfRefine.AsconRingHash
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math VrfRefine.AsconRing
open Common (Bytes)
open Refine.Mldsa (read)

theorem sel_facts : (∀ p : Σ a, Fin (c10 a), wire (.s p) < 1195 ∧ 1184 ≤ wire (.s p)) ∧
    (∀ p q : Σ a, Fin (c10 a), wire (.s p) = wire (.s q) → p = q) ∧ ∀ t < 1195, 1184 ≤ t → ∃ p, wire (.s p) = t := by decide +kernel
theorem wire_lt (w) : wire w < 1195 := by
  rcases w with j | j | j | j | ⟨g, i, j⟩ | p
  case s => exact (sel_facts.1 p).1
  all_goals first | have := j.val_lt | have := j.2
  all_goals simp only [wire]; omega
theorem wire_inj : Function.Injective wire := fun a b h => by
  rcases a with j | j | j | j | ⟨g, i, j⟩ | j <;> rcases b with k | k | k | k | ⟨g', i', k⟩ | k
  case s.s => rw [sel_facts.2.1 _ _ h]
  all_goals first | have := j.val_lt | have := sel_facts.1 j | have := j.2
  all_goals first | have := k.val_lt | have := sel_facts.1 k | have := k.2
  case state.state =>
    simp only [wire] at h
    rw [show g = g' by omega, show i = i' by omega, ZMod.val_injective 64 (show j.val = k.val by omega)]
  case k3.k3 => simp only [wire] at h; rw [show j = k by omega]
  all_goals first
    | (generalize wire (.s _) = n at *; simp only [wire] at h; omega)
    | (simp only [wire] at h; first | omega | rw [ZMod.val_injective 64 (show j.val = k.val by omega)])
theorem wire_onto {t} (h : t < 1195) : ∃ w, wire w = t := by
  have z : ∀ n : ℕ, (n : ZMod 64).val = n % 64 := ZMod.val_natCast 64
  by_cases a : t < 64; · exact ⟨.k1 t, by simp only [wire, z]; omega⟩
  by_cases a : t < 128; · exact ⟨.k2 t, by simp only [wire, z]; omega⟩
  by_cases a : t < 160; · exact ⟨.k3 ⟨t - 128, by omega⟩, by simp only [wire]; omega⟩
  by_cases a : t < 224; · exact ⟨.z (t - 160 : ℕ), by simp only [wire, z]; omega⟩
  by_cases a : t < 1184
  · exact ⟨.state ⟨(t - 224) / 320, by omega⟩ ⟨(t - 224) % 320 / 64, by omega⟩ (t - 224 : ℕ), by simp only [wire, z]; omega⟩
  exact (sel_facts.2.2 t h (by omega)).elim fun p e => ⟨_, e⟩

theorem hot_facts : (∀ p : Σ a, Fin (c10 a - 1), p.1.val < 2) ∧ ∀ p q : Σ a, Fin (c10 a - 1), p.1.val = q.1.val → p = q := by
  decide +kernel
theorem check_lt (c) : check c < 2544 := by
  rcases c with (j | ⟨g, i, j⟩ | j | j) | j
  all_goals first | have := j.val_lt | have := hot_facts.1 j | have := wire_lt j | have := j.2
  all_goals simp only [check]; omega
theorem check_inj : Function.Injective check := fun a b h => by
  rcases a with (j | ⟨g, i, j⟩ | j | j) | j <;> rcases b with (k | ⟨g', i', k⟩ | k | k) | k
  all_goals first | have := j.val_lt | have := hot_facts.1 j | have := wire_lt j | have := j.2
  all_goals first | have := k.val_lt | have := hot_facts.1 k | have := wire_lt k | have := k.2
  all_goals simp only [check] at h
  all_goals first
    | omega
    | rw [show g = g' by omega, show i = i' by omega, ZMod.val_injective 64 (show j.val = k.val by omega)]
    | rw [ZMod.val_injective 64 h]
    | rw [hot_facts.2 j k (by omega)]
    | rw [wire_inj (show wire j = wire k by omega)]
    | rw [show j = k by omega]

theorem mask_lt (m) : Code.mask m < 12 := by
  rcases m with (k | k) | k
  · exact k.2.trans (by decide)
  · exact Nat.add_lt_add_left k.2 8
  · exact k.elim
theorem mask_inj : Function.Injective Code.mask := fun a b h => by
  rcases a with (j | j) | ⟨⟨⟩⟩ <;> rcases b with (k | k) | ⟨⟨⟩⟩
  · exact congrArg (Sum.inl <| Sum.inl ·) (Fin.ext h)
  · exact absurd (show j.val = 8 + k.val from h) (j.2.trans_le (Nat.le_add_right 8 _)).ne
  · exact absurd (show 8 + j.val = k.val from h) (k.2.trans_le (Nat.le_add_right 8 _)).ne'
  · exact congrArg (Sum.inl <| Sum.inr ·) (Fin.ext (Nat.add_left_cancel h))
theorem mask_onto {t} (h : t < 12) : ∃ m, Code.mask m = t := by
  by_cases a : t < 8
  · exact ⟨.inl (.inl ⟨t, a⟩), rfl⟩
  · exact ⟨.inl (.inr ⟨t - 8, show _ < 4 by omega⟩), show 8 + (t - 8) = t by omega⟩
theorem column_lt (c) : column c < 1203 := by
  rcases c with ((⟨⟨⟩⟩ | k) | ⟨⟨⟩⟩) | k | ⟨⟨⟩⟩
  · exact (wire_lt k).trans (by decide)
  · exact Nat.add_lt_add_left k.2 1195
theorem column_inj : Function.Injective column := fun a b h => by
  rcases a with ((⟨⟨⟩⟩ | j) | ⟨⟨⟩⟩) | j | ⟨⟨⟩⟩ <;> rcases b with ((⟨⟨⟩⟩ | k) | ⟨⟨⟩⟩) | k | ⟨⟨⟩⟩
  · exact congrArg (Sum.inl <| Sum.inl <| Sum.inr ·) (wire_inj h)
  · exact absurd (show wire j = 1195 + k.val from h) ((wire_lt j).trans_le (Nat.le_add_right _ _)).ne
  · exact absurd (show 1195 + j.val = wire k from h) ((wire_lt k).trans_le (Nat.le_add_right _ _)).ne'
  · exact congrArg (Sum.inr <| Sum.inl ·) (Fin.ext (Nat.add_left_cancel h))
theorem index_inj : Function.Injective (Crt.index : G.E → ℕ) := by
  have c : Fintype.card G.E = Fintype.card (Fin 312) := by simpa using sum_index fun _ => (1 : ℕ)
  have := (Fintype.bijective_iff_surjective_and_card fun e : G.E => (⟨_, index_lt e⟩ : Fin 312)).2
    ⟨fun n => (index_onto n.2).imp fun e h => Fin.ext h, c⟩
  exact fun a b h => this.1 (Fin.ext h)
theorem radix {n a b a' b' : ℕ} (hb : b < n) (hb' : b' < n) (h : n * a + b = n * a' + b') : a = a' ∧ b = b' := by
  have e : b = b' := by simpa [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb'] using congrArg (· % n) h
  exact ⟨Nat.eq_of_mul_eq_mul_left (by omega) (show n * a = n * a' by omega), e⟩
end VrfRefine.AsconRingHash
