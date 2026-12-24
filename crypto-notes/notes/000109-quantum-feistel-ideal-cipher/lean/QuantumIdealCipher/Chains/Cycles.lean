import QuantumIdealCipher.Chains.Network

/-! # Cycles

Fix the round functions `F`. Every vertex lies on exactly one encryption. Its `r` round entries and its cipher entry
form a cycle, which is the paper's complete chain, and the cipher entries of all the cycles make up the cipher that the
network computes. -/

noncomputable section
namespace QuantumIdealCipher
open Network (near)
variable {net : Network} {V V' : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V}

/-- One encryption under the round functions `F`. The words that play no part are zero. -/
structure Cycle (F : Oracle net.roundShape V) extends Trace net V where
  round_mem : ∀ i, toTrace.round i ∈ F.entries
  mask_eq : net.d = 2 → mask = 0
  x_eq : ∀ c, net.r + net.d ≤ c → x c = 0

/-! ## Walking from one level to another -/

theorem Network.outer_le (back : Bool) : net.outer back ≤ net.r := by
  cases back <;> simp [Network.outer]

/-- Every coordinate belongs to a vertex. -/
theorem Network.exists_level {c : ℕ} (h : c < net.r + net.d) : ∃ i ≤ net.r, i ≤ c ∧ c < i + net.d :=
  ⟨min c net.r, by have := net.bounds; omega⟩

/-- A property of levels that passes both ways across each round from `s` to `e` holds at all these levels or at
none. -/
theorem along_rounds {P : ℕ → Prop} {s e : ℕ} (he : e ≤ net.r)
    (step : ∀ j : Fin net.r, s ≤ j → j < e → (P (j + 1) ↔ P j)) {i : ℕ} (hs : s ≤ i) (hi : i ≤ e) : P i ↔ P s := by
  induction i, hs using Nat.le_induction with
  | base => rfl
  | succ i hs ih => exact (step ⟨i, by omega⟩ hs hi).trans (ih (by omega))

/-- If it passes across every round, it spreads from any level to any other. -/
theorem along_all_rounds {P : ℕ → Prop} (step : ∀ j : Fin net.r, P (j + 1) ↔ P j) {i j : ℕ} (hi : i ≤ net.r)
    (hj : j ≤ net.r) (h : P i) : P j := by
  have all {i} (hi : i ≤ net.r) : P i ↔ P 0 := along_rounds le_rfl (fun j _ _ => step j) i.zero_le hi
  exact (all hj).2 ((all hi).1 h)

namespace Trace
variable {t t' : Trace net V} {i : Fin net.r}

omit [Module F2 V] in
/-- Under given round functions, a vertex determines the entries on either side of it. -/
theorem round_eq_of_agreeAt {back : Bool} (h : t.round i ∈ F.entries) (h' : t'.round i ∈ F.entries)
    (agree : t.AgreeAt t' (near back i)) : t.round i = t'.round i := by
  rw [← Oracle.entryAt_point h back, round_point_congr agree, Oracle.entryAt_point h']

omit [Module F2 V] in
theorem agreeAt_succ_iff_of_mem (h : t.round i ∈ F.entries) (h' : t'.round i ∈ F.entries) :
    t.AgreeAt t' (i + 1) ↔ t.AgreeAt t' i :=
  ⟨fun agree => (agreeAt_succ_iff (round_eq_of_agreeAt (back := true) h h' agree)).1 agree,
    fun agree => (agreeAt_succ_iff (round_eq_of_agreeAt (back := false) h h' agree)).2 agree⟩

omit [Module F2 V] in
/-- Two encryptions that share one vertex share all their vertices. -/
theorem AgreeAt.everywhere {i j : ℕ} (agree : t.AgreeAt t' i) (h : ∀ i, t.round i ∈ F.entries)
    (h' : ∀ i, t'.round i ∈ F.entries) (hi : i ≤ net.r) (hj : j ≤ net.r) : t.AgreeAt t' j :=
  along_all_rounds (fun j => agreeAt_succ_iff_of_mem (h j) (h' j)) hi hj agree

/-- Evaluating one round sets one coordinate. -/
theorem exists_step (F : Oracle net.roundShape V) (t : Trace net V) (i : Fin net.r) (back : Bool) :
    ∃ t' : Trace net V, t'.round i ∈ F.entries ∧
      ∀ j, net.far back i < j ∨ j + net.d ≤ net.far back i → t'.AgreeAt t j := by
  let value := F.answer ((t.round i).point back) 0 + t.offset i back
  let t' : Trace net V := { t with x := Function.update t.x (net.far back i) value }
  have same (j) (_ : net.far back i < j ∨ j + net.d ≤ net.far back i) : t'.AgreeAt t j :=
    ⟨rfl, fun _ => rfl, fun c _ _ => Function.update_of_ne (by omega) _ _⟩
  have start : t'.AgreeAt t (near back i) := same _ (by cases back <;> simp [near, Network.far])
  have answer : F.answer ((t'.round i).point back) = (t'.round i).answer back := by
    funext l
    rw [round_answer, round_point_congr start, offset_congr start, Subsingleton.elim l 0]
    simp [t', value, add_add_cancel_right]
  exact ⟨t', ⟨(t'.round i).point back, by rw [Oracle.entryAt, answer, Entry.point_entry]⟩, same⟩

/-- Evaluating the rounds outwards from a vertex gives a whole encryption. -/
theorem exists_follows (F : Oracle net.roundShape V) (t : Trace net V) {level : ℕ} (h : level ≤ net.r) :
    ∃ t' : Trace net V, t'.AgreeAt t level ∧ ∀ i, t'.round i ∈ F.entries := by
  -- By induction on `n`, any `n` consecutive rounds around the vertex can be evaluated.
  suffices all : ∀ n s, s ≤ level → level ≤ s + n → s + n ≤ net.r →
      ∃ t' : Trace net V, t'.AgreeAt t level ∧ ∀ i : Fin net.r, s ≤ i → i < s + n → t'.round i ∈ F.entries by
    obtain ⟨t', agree, mem⟩ := all net.r 0 (by omega) (by omega) (by omega)
    exact ⟨t', agree, fun i => mem i (by omega) (by omega)⟩
  intro n
  induction n with
  | zero => exact fun s _ _ _ => ⟨t, .refl _ _, fun i _ _ => by omega⟩
  | succ n ih =>
    intro s _ _ _
    by_cases left : s < level
    · -- Evaluate round `s` backwards.
      obtain ⟨t₁, agree, mem⟩ := ih (s + 1) left (by omega) (by omega)
      obtain ⟨t₂, new, same⟩ := t₁.exists_step F ⟨s, by omega⟩ true
      refine ⟨t₂, (same _ (.inl left)).trans agree, fun i hs _ => ?_⟩
      rcases hs.eq_or_lt with rfl | lt
      · exact new
      · exact round_congr (same _ (.inl lt)) (same _ (.inl (Nat.lt_succ_of_lt lt))) ▸ mem i lt (by omega)
    · -- Evaluate round `s + n` forwards.
      obtain ⟨t₁, agree, mem⟩ := ih s (by omega) (by omega) (by omega)
      obtain ⟨t₂, new, same⟩ := t₁.exists_step F ⟨s + n, by omega⟩ false
      replace same (j) (hj : j ≤ s + n) := same j (.inr (Nat.add_le_add_right hj _))
      refine ⟨t₂, (same _ (by omega)).trans agree, fun i hs _ => ?_⟩
      by_cases lt : i < s + n
      · exact round_congr (same _ lt.le) (same _ lt) ▸ mem i hs lt
      · rwa [show i = ⟨s + n, by omega⟩ from Fin.ext (show i.val = s + n by omega)]

end Trace

/-! ## What determines a cycle -/

namespace Cycle
variable {Z Z' : Cycle F} {i j : Fin net.r}

/-- Every vertex lies on a cycle. -/
theorem exists_agreeAt (F : Oracle net.roundShape V) (t : Trace net V) {level : ℕ} (h : level ≤ net.r) :
    ∃ Z : Cycle F, Z.AgreeAt t level := by
  obtain ⟨t₁, agree, mem⟩ := t.exists_follows F h
  let t₂ : Trace net V := ⟨t₁.key, if net.d = 2 then 0 else t₁.mask, fun c => if net.r + net.d ≤ c then 0 else t₁.x c⟩
  have same (j) (_ : j ≤ net.r) : t₂.AgreeAt t₁ j := ⟨rfl, fun _ => ite_eq_right (by omega), fun c _ _ => ite_eq_right (by omega)⟩
  have follows (i) : t₂.round i ∈ F.entries := Trace.round_congr (same _ i.2.le) (same _ i.2) ▸ mem i
  exact ⟨⟨t₂, follows, fun h => ite_eq_left h, fun _ h => ite_eq_left h⟩, (same _ h).trans agree⟩

omit [Module F2 V] in
/-- A vertex lies on only one cycle. -/
theorem eq_of_agreeAt {level : ℕ} (h : level ≤ net.r) (agree : Z.AgreeAt Z'.toTrace level) : Z = Z' := by
  suffices same : Z.toTrace = Z'.toTrace by cases Z; cases Z'; congr
  refine Trace.ext agree.key ?_ (funext fun c => ?_)
  · exact net.d_eq.elim agree.mask fun d => (Z.mask_eq d).trans (Z'.mask_eq d).symm
  · obtain inside | beyond := Nat.lt_or_ge c (net.r + net.d)
    · obtain ⟨i, hi, low, high⟩ := net.exists_level inside
      exact (agree.everywhere Z.round_mem Z'.round_mem h hi).x c low high
    · rw [Z.x_eq c beyond, Z'.x_eq c beyond]

/-- Two cycles do not share the entries of two consecutive rounds. -/
theorem eq_of_rounds (next : j.val = i + 1 ∨ i.val = j + 1) (h : Z.round i = Z'.round i) (h' : Z.round j = Z'.round j) :
    Z = Z' :=
  next.elim (fun next => eq_of_agreeAt j.2.le (Trace.agreeAt_of_rounds next h h'))
    fun next => eq_of_agreeAt i.2.le (Trace.agreeAt_of_rounds next h' h)

theorem eq_of_all_rounds (h : ∀ i, Z.round i = Z'.round i) : Z = Z' :=
  have := net.bounds
  eq_of_rounds (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (.inl rfl) (h _) (h _)

omit [Module F2 V] in
theorem eq_of_cipher_point {back : Bool} (h : Z.cipher.point back = Z'.cipher.point back) : Z = Z' :=
  eq_of_agreeAt (net.outer_le back) (Trace.cipher_point_eq_iff.1 h)

omit [Module F2 V] in
theorem eq_of_cipher (h : Z.cipher = Z'.cipher) : Z = Z' := eq_of_cipher_point (back := false) (by rw [h])

omit [Module F2 V] in
/-- An entry has the same position on every cycle. -/
theorem position_eq (h : Z.round i = Z'.round j) : i = j := congrArg (·.tag.1) h

/-- Every query to the cipher is one end of a cycle. -/
theorem exists_cipher_point (F : Oracle net.roundShape V) (z : Point net.cipherShape V) :
    ∃ Z : Cycle F, Z.cipher.point z.back = z := by
  obtain ⟨Z, agree⟩ := exists_agreeAt F (.ofCipher (z.entry 0)) (net.outer_le z.back)
  exact ⟨Z, by rw [Trace.cipher_point_eq_iff.2 agree, Trace.cipher_ofCipher, z.entry_point]⟩

/-- Any two entries of consecutive rounds, under one key, lie on a cycle. -/
theorem exists_of_pair {w w' : net.Round V} (hw : w ∈ F.entries) (hw' : w' ∈ F.entries) (next : j.val = w.tag.1 + 1)
    (tag : w'.tag = (j, w.tag.2)) : ∃ Z : Cycle F, Z.round w.tag.1 = w ∧ Z.round j = w' := by
  obtain ⟨Z, agree⟩ := exists_agreeAt F (.ofPair w w') j.2.le
  have left : (Trace.ofPair w w').round w.tag.1 = w := Trace.round_ofPair_left rfl
  have right : (Trace.ofPair w w').round j = w' := Trace.round_ofPair_right next tag
  refine ⟨Z, .trans ?_ left, .trans ?_ right⟩
  · exact Trace.round_eq_of_agreeAt (back := true) (Z.round_mem _) (by rwa [left]) (by rwa [next] at agree)
  · exact Trace.round_eq_of_agreeAt (back := false) (Z.round_mem _) (by rwa [right]) agree

end Cycle

/-! ## The cipher -/

/-- The cipher that the network computes from the round functions `F`. -/
def Oracle.cipher (F : Oracle net.roundShape V) : Oracle net.cipherShape V where
  answer z := (Cycle.exists_cipher_point F z).choose.cipher.answer z.back
  consistent z back := by
    have spec := (Cycle.exists_cipher_point F z).choose_spec
    generalize (Cycle.exists_cipher_point F z).choose = Z at spec
    have entry : z.entry (Z.cipher.answer z.back) = Z.cipher := by simpa only [spec] using Z.cipher.point_entry z.back
    rw [entry]
    exact congrArg (fun Z : Cycle F => Z.cipher.answer back)
      (Cycle.eq_of_cipher_point (Cycle.exists_cipher_point F (Z.cipher.point back)).choose_spec)

theorem Cycle.cipher_mem (Z : Cycle F) : Z.cipher ∈ F.cipher.entries := by
  have answer : F.cipher.answer (Z.cipher.point false) = Z.cipher.answer false :=
    congrArg (fun Z' : Cycle F => Z'.cipher.answer false)
      (Cycle.eq_of_cipher_point (Cycle.exists_cipher_point F (Z.cipher.point false)).choose_spec)
  exact ⟨Z.cipher.point false, by rw [Oracle.entryAt, answer, Entry.point_entry]⟩

/-- Every entry of the cipher lies on a cycle. -/
theorem Cycle.exists_of_cipher {e : net.Cipher V} (he : e ∈ F.cipher.entries) : ∃ Z : Cycle F, Z.cipher = e := by
  obtain ⟨Z, point⟩ := Cycle.exists_cipher_point F (e.point false)
  exact ⟨Z, (Oracle.eq_entryAt Z.cipher_mem point).trans (Oracle.entryAt_point he false)⟩

/-- A trace that follows the round functions has an entry of the cipher. -/
theorem Trace.cipher_mem {t : Trace net V} (h : ∀ i, t.round i ∈ F.entries) : t.cipher ∈ F.cipher.entries := by
  obtain ⟨Z, agree⟩ := Cycle.exists_agreeAt F t net.r.zero_le
  exact Trace.cipher_eq_iff.2 ⟨agree, agree.everywhere Z.round_mem h net.r.zero_le le_rfl⟩ ▸ Z.cipher_mem

/-- So a substitution that makes the round entries of a trace true makes its cipher entry true. -/
theorem Trace.map_cipher_mem [AddCommGroup V'] [Module F2 V'] {t : Trace net V'} {φ : V' →ₗ[F2] V}
    (h : ∀ i, (t.round i).map φ ∈ F.entries) : t.cipher.map φ ∈ F.cipher.entries :=
  t.map_cipher φ ▸ Trace.cipher_mem fun i => t.map_round φ i ▸ h i

end QuantumIdealCipher
