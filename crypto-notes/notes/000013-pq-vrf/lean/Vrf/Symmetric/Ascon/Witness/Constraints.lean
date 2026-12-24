import Vrf.Symmetric.Ascon.Proof.Frame
/-! # Valid and false statements, and constraints with a part left out -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Vole Vrf.Ascon
open Keys (Key)

/-- Each key, with any data, has a valid statement. -/
theorem valid_exists (k : Key) (d : Block × Mat × Mat) (h : Block) : ∃ s : St Unit, s.d = d ∧ s.h = h ∧ Valid s k :=
  ⟨⟨(0, T.one d.1 d.2.1 k, T.two d.1 d.2.2 k), (), fn k h, d, h, ()⟩, rfl, rfl, ⟨rfl, rfl⟩, rfl⟩
/-- Under a public key with one opening, no string meets the constraints for another value. -/
theorem other_value {In K : Type} [Field K] [Algebra F2 K] (s : St In) (k : Key) (h : ∀ k', T.Opens s.d s.pk k' → k' = k)
    (hy : s.y ≠ fn k s.h) (a w) : ¬ (rel In K).Holds (s, a) w := fun e =>
  have v := (((constraints In K).2.2.2 s a w).1 e).1
  hy (h _ v.1 ▸ v.2)
/-- Without the second gap of the value's call, each value passes. -/
theorem without_value_gap {In : Type} (s : St In) (k : Key) (h : T.Opens s.d s.pk k) :
    (∀ n, quad (witness s k) n = 0) ∧ ∀ n : Fin 1280, n.val < 320 ∨ 640 ≤ n.val → high (witness s k) s n = 0 := by
  obtain ⟨pk, x, y, d, h', e⟩ := s
  have v := (exact_bits (witness ⟨pk, x, fn k h', d, h', e⟩ k) ⟨pk, x, fn k h', d, h', e⟩).2
    (by rw [keyOf_witness]; exact ⟨⟨h, rfl⟩, rfl⟩)
  rw [show witness ⟨pk, x, y, d, h', e⟩ k = witness ⟨pk, x, fn k h', d, h', e⟩ k by unfold witness; rfl]
  generalize witness _ k = w at v ⊢
  refine ⟨v.1, fun n hn => ?_⟩
  rw [← v.2 n]; unfold high
  rcases hn with hn | hn
  · rw [if_pos (by omega), if_pos (by omega), decide_eq_false (by omega)]; simp only [gap, Bool.false_eq_true, if_false]
  · rw [if_neg (by omega), if_neg (by omega)]; unfold unmask; rfl
/-- Without the second gap of the key's call, each key passes under each public key. -/
theorem without_key_gap {In : Type} (s : St In) (k : Key) (h : s.y = fn k s.h) :
    (∀ n, quad (witness s k) n = 0) ∧ ∀ n : Fin 1280, n.val < 960 → high (witness s k) s n = 0 := by
  obtain ⟨pk, x, y, d, h', e⟩ := s
  obtain ⟨pk', o⟩ : ∃ pk', T.Opens d pk' k := ⟨(pk.1, _, _), rfl, rfl⟩
  have v := (exact_bits (witness ⟨pk', x, y, d, h', e⟩ k) ⟨pk', x, y, d, h', e⟩).2 (by rw [keyOf_witness]; exact ⟨⟨o, h⟩, rfl⟩)
  rw [show witness ⟨pk, x, y, d, h', e⟩ k = witness ⟨pk', x, y, d, h', e⟩ k by unfold witness; rfl]
  generalize witness _ k = w at v ⊢
  refine ⟨v.1, fun n hn => ?_⟩
  rw [← v.2 n]; unfold high
  split_ifs with h'
  · rfl
  · rw [decide_eq_false (by omega)]; simp only [gap, Bool.false_eq_true, if_false]
/-- The function is the permutation between two additions of the key, and the zero key adds nothing. -/
theorem fn_pin (h : Block) : (∀ k, fn k h + mask k = P (h + Keys.place k)) ∧ fn 0 h = P h := by
  refine ⟨fun k => by rw [fn, add_assoc, add_self, add_zero]; rfl, ?_⟩
  have e : Keys.place 0 = 0 := by ext i j; fin_cases i <;> simp [Keys.place]
  have m : mask 0 = 0 := by ext i j; simp [mask, lin, spread, put]
  rw [fn, e, m, add_zero, add_zero]; rfl
/-- Each of the crate's sets has orders that are one to one. -/
theorem wired_exists : ∀ s ∈ [(9, 112, 136), (14, 117, 152), (7, 109, 136)], ∃ u : Setting, u.b = s.2.1 ∧ u.Crate ∧ u.Wired := by
  intro s hs
  obtain ⟨a, b, c, -, -, -, g⟩ := crate_facts s hs
  obtain ⟨G, hG⟩ : ∃ G, G = Crt.even s.1 s.2.1 := ⟨_, rfl⟩
  have h : Nat.card G.K = 2 ^ 128 ∧ Nat.card G.E = 312 ∧ Nat.card G.Spare = 128 - s.2.1 :=
    ⟨(even_facts _ _ _ hG a b c).2.2.2.2.1, hG ▸ (Crt.exact_sets _ a).2.1, hG ▸ (Crt.exact_sets _ a).2.2.2⟩
  simp only [Nat.card_eq_fintype_card] at h
  have hk : Module.finrank F2 Cipher.Blk = Module.finrank F2 G.K := by
    have := Module.card_eq_pow_finrank (K := F2) (V := G.K)
    rw [h.1, ZMod.card] at this
    rw [← Nat.pow_right_injective le_rfl this]; simp
  have : Module.Finite F2 G.K := inferInstance
  exact ⟨⟨G, s.2.1, s.2.2, _, .ofFinrankEq _ _ hk, fun e => Fintype.equivFinOfCardEq h.2.1 e,
    fun e => (Fintype.equivFinOfCardEq h.2.2 e).castLE (by omega), fun x _ => x⟩, rfl, ⟨s, hs, hG, rfl, rfl⟩,
    fun _ _ e => (Fintype.equivFinOfCardEq h.2.1).injective (Fin.ext e), fun e => (Fin.is_lt _).trans (by norm_num),
    fun _ _ e => (Fintype.equivFinOfCardEq h.2.2).injective (Fin.ext (congrArg Fin.val e :)), fun _ _ e => congrFun e 0⟩
end Vrf.Symmetric.AsconVrf
