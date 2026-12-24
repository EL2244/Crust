import Vrf.Hash.Clock.Statement
/-! Byte strings: sizes of signatures, and distinct inputs for distinct points. -/
namespace Vrf.Hash.Clock
open Common Function
variable {s : Shape}

@[simp] theorem be_length (n a : ℕ) : (be n a).length = n := by simp [be]
theorem be_mod {n a b : ℕ} (h : be n a = be n b) : a % 256 ^ n = b % 256 ^ n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    simp only [be, List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
      List.cons.injEq] at h
    rw [Nat.mod_pow_succ, Nat.mod_pow_succ, ih h.2, show a / 256 ^ n % 256 = b / 256 ^ n % 256 from congrArg Fin.val h.1]
theorem be_inj {n a b : ℕ} (ha : a < 256 ^ n) (hb : b < 256 ^ n) (h : be n a = be n b) : a = b := by
  have := be_mod h; rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
theorem halves_length (l : List Half) : (l.map List.ofFn).flatten.length = 16 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.flatten_cons, List.length_append, ih, List.length_ofFn, List.length_cons]; omega
theorem halves_inj {l l' : List Half} (h : (l.map List.ofFn).flatten = (l'.map List.ofFn).flatten) : l = l' := by
  have e := congrArg List.length h
  rw [halves_length, halves_length] at e
  induction l generalizing l' with
  | nil => exact (List.length_eq_zero_iff.1 (by rw [List.length_nil] at e; omega)).symm
  | cons a l ih =>
    rcases l' with _ | ⟨b, l'⟩
    · simp at e
    · simp only [List.map_cons, List.flatten_cons] at h
      obtain ⟨x, y⟩ := List.append_inj h (by simp)
      rw [List.ofFn_injective x, ih y (by simp at e; omega)]
variable {n : ℕ}
theorem flat_eq (v : Fin n → Half) : flat v = ((List.ofFn v).map List.ofFn).flatten := by rw [flat, List.map_ofFn]; rfl
theorem flat_length (v : Fin n → Half) : (flat v).length = 16 * n := by rw [flat_eq, halves_length, List.length_ofFn]
theorem flat_inj {v v' : Fin n → Half} (h : flat v = flat v') : v = v' :=
  List.ofFn_injective (halves_inj (by rwa [← flat_eq, ← flat_eq]))
theorem app_str {n : ℕ} {x y : Str n} {a b : Bytes} : List.ofFn x ++ a = List.ofFn y ++ b ↔ x = y ∧ a = b :=
  ⟨fun h => (List.append_inj h (by simp)).imp_left fun e => List.ofFn_injective e, fun h => by rw [h.1, h.2]⟩
theorem app_be {n x y : ℕ} {a b : Bytes} : be n x ++ a = be n y ++ b ↔ be n x = be n y ∧ a = b :=
  ⟨fun h => List.append_inj h (by simp), fun h => by rw [h.1, h.2]⟩
theorem app_flat {x y : Fin n → Half} {a b : Bytes} : flat x ++ a = flat y ++ b ↔ x = y ∧ a = b :=
  ⟨fun h => (List.append_inj h (by simp [flat_length])).imp_left flat_inj, fun h => by rw [h.1, h.2]⟩
theorem Shape.tag (s : Shape) : s.tries * s.m = 256 ^ s.c.b := by
  rw [← pow_add, Nat.sub_add_cancel s.ha.1, pow_mul]; rfl
theorem Shape.m_le (s : Shape) : s.m ≤ 2 ^ 27 := Nat.pow_le_pow_right two_pos (s.ha.2.trans s.hg.2)
theorem Shape.tries_le (s : Shape) : s.tries ≤ 2 ^ 32 := Nat.pow_le_pow_right two_pos (by have := s.c.hb; omega)
theorem Shape.keys_le (s : Shape) : 2 ^ s.h ≤ 2 ^ 27 := Nat.pow_le_pow_right two_pos s.hg.2

theorem sizes : Sizes := by
  refine ⟨fun s σ h => ?_, rfl, fun s σ σ' h => ?_, by decide⟩
  · simp only [Sig.bytes, List.length_append, List.length_ofFn, be_length, flat_length, halves_length, h, Chains.size]
  · obtain ⟨r, c, o, v, p⟩ := σ; obtain ⟨r', c', o', v', p'⟩ := σ'
    simp only [Sig.bytes, List.append_assoc, app_str, app_be, app_flat] at h
    obtain ⟨rfl, e, rfl, f⟩ := h
    have lt : ∀ (c : Fin s.tries) (o : Fin s.m), c * s.m + o < 256 ^ s.c.b := fun c o => by
      have := s.tag; have := Nat.mul_le_mul_right s.m (Nat.succ_le_of_lt c.2); have := o.2
      rw [Nat.succ_mul] at *; omega
    have e := be_inj (lt ..) (lt ..) e
    have e1 : o = o' := Fin.ext (by simpa [Nat.mod_eq_of_lt o.2, Nat.mod_eq_of_lt o'.2] using congrArg (· % s.m) e)
    subst e1
    rw [halves_inj f, show c = c' from Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) (Nat.add_right_cancel e))]

theorem encodes : Encodes := fun s n ρ => by
  have hm := s.m_le; have ht := s.tries_le; have hk := s.keys_le; have hw := s.hw.2; have hN : s.N ≤ 2 ^ 32 := s.hN
  have hv := s.c.hv.1; have hL : s.c.L ≤ 2 ^ 16 := Nat.pow_le_pow_right two_pos s.c.hv.2.1
  have b4 : ∀ {a b : ℕ}, be 4 a = be 4 b → a < 2 ^ 32 → b < 2 ^ 32 → a = b := fun e x y => be_inj x y e
  have b2 : ∀ {a b : ℕ}, be 2 a = be 2 b → a < 2 ^ 16 → b < 2 ^ 16 → a = b := fun e x y => be_inj x y e
  refine ⟨?_, ?_, ?_⟩
  · rintro (x|⟨x,o⟩|⟨x,o⟩|⟨x,i⟩|⟨k,i,j,x⟩|⟨k,j,x⟩|⟨k,r,t,⟨p,m⟩,c⟩|⟨k,v,r⟩|⟨a,l,r⟩) hp
      (x'|⟨x',o'⟩|⟨x',o'⟩|⟨x',i'⟩|⟨k',i',j',x'⟩|⟨k',j',x'⟩|⟨k',r',t',⟨p',m'⟩,c'⟩|⟨k',v',r'⟩|⟨a',l',r'⟩) hp' h <;>
      simp only [Point.bytes, List.cons_append, List.append_assoc, List.cons.injEq, app_str, app_be, app_flat, true_and,
        List.ofFn_inj] at h <;> try exact absurd h.1 (by decide)
    · rw [h]
    · rw [h.1, Fin.ext (b4 h.2 (by omega) (by omega))]
    · rw [h.1, Fin.ext (b4 h.2 (by omega) (by omega))]
    · rw [h.1, Fin.ext (b4 h.2 (by omega) (by omega))]
    · have := b4 h.1 (by omega) (by omega)
      rw [h.2.2, Fin.ext (b2 h.2.1 (by omega) (by omega)), show k = k' from Fin.ext (by omega), show i = i' from Fin.ext (by omega)]
    · have := b4 h.1 (by omega) (by omega); omega
    · have := b4 h.1 (by omega) (by omega); omega
    · have := b4 h.1 (by omega) (by omega)
      rw [h.2.2, Fin.ext (b2 h.2.1 (by omega) (by omega)), show k = k' from Fin.ext (by omega)]
    · obtain ⟨rfl, a, rfl, b, d, f⟩ := h
      have hp : m.length + 4 < 2 ^ 64 := hp
      have hp' : m'.length + 4 < 2 ^ 64 := hp'
      have := be_inj (by omega) (by omega) b
      obtain ⟨rfl, f'⟩ := List.append_inj f (show m.length = m'.length by omega)
      rw [Fin.ext (b4 a (by omega) (by omega)), Fin.ext (b4 d (by omega) (by omega)), Fin.ext (b4 f' (by omega) (by omega))]
    · rw [Fin.ext (b4 h.1 (by omega) (by omega)), h.2.1, h.2.2]
    · rw [Fin.ext (b4 h.1 (by omega) (by omega)), h.2.1, h.2.2]
  · rintro (⟨x, r⟩|⟨x, r⟩) (⟨x', r'⟩|⟨x', r'⟩) h <;>
      simp only [Top.bytes, List.cons_append, List.cons.injEq, app_str, true_and, List.ofFn_inj] at h
    · rw [h.1, h.2]
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · rw [h.1, h.2]
  · rintro (_|_|_|_|_|_|_|_|_) (_|_) h <;> exact absurd (List.head_eq_of_cons_eq h) (by decide)
end Vrf.Hash.Clock
