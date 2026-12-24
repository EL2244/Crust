import Standards.Basic.Lsb
import Standards.Sp800108Second

/-! What the functions give, in terms of sequences of strings. -/
namespace Standards.Sp800108Second
variable {h : Nat}

theorem ofFnM_eq_some {α : Type} {n : Nat} (f : Fin n → Option α) (v : Vector α n) :
    Vector.ofFnM f = some v ↔ ∀ i, f i = some v[i] := by
  induction n with
  | zero => simp [Vector.eq_empty (xs := v)]
  | succ n ih =>
    rw [Vector.ofFnM_succ]
    simp only [bind, pure, Option.bind_eq_some_iff, ih, Option.some.injEq]
    constructor
    · rintro ⟨w, hw, a, ha, rfl⟩ i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [hw, ha]
    · intro hv
      refine ⟨.ofFn fun i => v[i.castSucc], fun i => by simp [hv], v[n], hv (.last n), ?_⟩
      ext i hi : 1
      by_cases e : i = n
      · subst e; simp
      · rw [Vector.getElem_push_lt (by omega)]; simp

/-- `K(1) || … || K(n)`. -/
def concat (K : Nat → Bits) (n : Nat) : Bits := (List.range n).flatMap fun i => K (i + 1)

theorem concat_succ (K : Nat → Bits) (n : Nat) : concat K (n + 1) = concat K n ++ K (n + 1) := by
  simp [concat, List.range_succ]

theorem concat_congr {K K' : Nat → Bits} {n : Nat} (e : ∀ i, 0 < i → i ≤ n → K i = K' i) :
    concat K n = concat K' n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [concat_succ, concat_succ, ih fun i a b => e i a (by omega), e _ (by omega) (by omega)]

theorem length_concat {K : Nat → Bits} {n : Nat} (e : ∀ i, 0 < i → i ≤ n → (K i).length = h) :
    (concat K n).length = n * h := by
  induction n with
  | zero => simp [concat]
  | succ n ih => simp [concat_succ, ih fun i a b => e i a (by omega), e (n + 1), Nat.succ_mul]

theorem getElem?_concat {K : Nat → Bits} {n j : Nat} (e : ∀ i, 0 < i → i ≤ n → (K i).length = h) (hj : j < n * h) :
    (concat K n)[j]? = (K (j / h + 1))[j % h]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    have l := length_concat (n := n) fun i a b => e i a (by omega)
    rw [concat_succ]
    by_cases c : j < n * h
    · rw [List.getElem?_append_left (by omega), ih (fun i a b => e i a (by omega)) c]
    · obtain ⟨k, rfl⟩ : ∃ k, j = n * h + k := ⟨j - n * h, by omega⟩
      have hk : k < h := by rw [Nat.succ_mul] at hj; omega
      rw [List.getElem?_append_right (by omega), l, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.mul_add_mod,
        Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]
      simp

/-- The first `n` blocks of `K` exist, and are the strings `B`. -/
def Sequence.Has (K : Sequence h) (n : Nat) (B : Nat → Bits) : Prop :=
  ∀ i (pos : 0 < i), i ≤ n → (K i pos).map (·.toList) = some (B i)

theorem Sequence.Has.length {K : Sequence h} {n B} (e : K.Has n B) (i) (pos : 0 < i) (hi : i ≤ n) :
    (B i).length = h := by
  obtain ⟨v, -, hv⟩ := Option.map_eq_some_iff.1 (e i pos hi)
  simp [← hv]

theorem orbit_has (G : Nat → Bits → Option (Vector Bool h)) (n : Nat) (B : Nat → Bits) :
    (orbit G (B 0)).Has n B ↔ ∀ i, 0 < i → i ≤ n → (G i (B (i - 1))).map (·.toList) = some (B i) := by
  have step (i) (e : (orbit G (B 0) (i + 1) (by omega)).map (·.toList) = some (B (i + 1))) :
      orbit G (B 0) (i + 2) (by omega) = G (i + 2) (B (i + 1)) := by
    obtain ⟨v, e, hv⟩ := Option.map_eq_some_iff.1 e
    simp [orbit, e, hv]
  constructor
  · intro e i pos hi
    match i with
    | 1 => exact e 1 pos hi
    | i + 2 => exact step i (e _ _ (by omega)) ▸ e _ pos hi
  · intro e i pos hi
    induction i with
    | zero => omega
    | succ i ih =>
      cases i with
      | zero => exact e 1 pos hi
      | succ i => rw [step i (ih (by omega) (by omega))]; exact e _ pos hi

variable [NeZero h]

theorem leftmost_of_has {L : Nat} {K : Sequence h} {B} (e : K.Has (ceilDiv L h) B) :
    (leftmost L K).map (·.toList) = some ((concat B (ceilDiv L h)).take L) := by
  have le := le_ceilDiv_mul L h
  let v : Vector (Vector Bool h) (ceilDiv L h) := .ofFn fun i =>
    first h (B (i + 1)) (Nat.le_of_eq (e.length _ (by omega) (by omega)).symm)
  have hv : Vector.ofFnM (fun i : Fin (ceilDiv L h) => K (i + 1) (by omega)) = some v := by
    refine (ofFnM_eq_some ..).2 fun i => ?_
    obtain ⟨w, e, hw⟩ := Option.map_eq_some_iff.1 (e (i + 1) (by omega) (by omega))
    simp [e, v, ← hw, ← Vector.toList_inj, List.take_of_length_le]
  simp only [leftmost, hv, Option.map_some, Option.some.injEq]
  refine List.ext_getElem? fun j => ?_
  by_cases c : j < L
  · rw [List.getElem?_take_of_lt c, getElem?_concat e.length (by omega)]
    simp [c, v]
  · simp [Nat.le_of_not_lt c, List.length_take, Nat.le_trans (Nat.min_le_left ..)]

theorem has_of_leftmost {L : Nat} {K : Sequence h} {X} (e : leftmost L K = some X) (B₀ : Bits) :
    ∃ B, B 0 = B₀ ∧ K.Has (ceilDiv L h) B := by
  obtain ⟨v, hv, -⟩ := Option.map_eq_some_iff.1 e
  refine ⟨fun | 0 => B₀ | i + 1 => if c : i < ceilDiv L h then v[i].toList else [], rfl, fun i pos hi => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  simp [(ofFnM_eq_some ..).1 hv ⟨i, hi⟩, show i < ceilDiv L h from hi]

theorem leftmost_eq_some {L : Nat} {K : Sequence h} {X} (B₀ : Bits) : leftmost L K = some X ↔
    ∃ B, B 0 = B₀ ∧ K.Has (ceilDiv L h) B ∧ X.toList = (concat B (ceilDiv L h)).take L := by
  constructor
  · intro e
    obtain ⟨B, e₀, hB⟩ := has_of_leftmost e B₀
    exact ⟨B, e₀, hB, by simpa [e] using leftmost_of_has hB⟩
  · rintro ⟨B, -, hB, e⟩
    obtain ⟨v, e', hv⟩ := Option.map_eq_some_iff.1 (leftmost_of_has hB)
    rw [e', Vector.toList_inj.1 (hv.trans e.symm)]

theorem derive_eq_ok {L most : Nat} {K : Sequence h} {X} :
    derive L most K = .ok X ↔ ceilDiv L h ≤ most ∧ leftmost L K = some X := by
  unfold derive orDomain
  split
  · simp [throw, throwThe, MonadExceptOf.throw]; omega
  · cases leftmost L K <;> simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure]; omega

/-! ## The order of bits -/

theorem opposite_opposite {n : Nat} (j : Fin n) : opposite (opposite j) = j := by
  have := j.isLt
  ext; simp only [opposite]; omega

theorem turn_turn {n : Nat} (X : Vector Bool n) : turn (turn X) = X := by
  ext; simp [turn, opposite_opposite]

@[simp] theorem length_turn' (X : Bits) : (turn' X).length = X.length := by simp [turn']

theorem turn'_toList {n : Nat} (X : Vector Bool n) : turn' X.toList = (turn X).toList := by
  refine List.ext_getElem (by simp) fun i _ _ => by simp [turn', turn, opposite]

theorem turn'_turn' (X : Bits) : turn' (turn' X) = X := by
  exact (turn'_toList (turn (first X.length X))).trans (by simp [turn_turn])

theorem turn'_bitsOfBytesMsb (X : Bytes) : turn' (bitsOfBytesMsb X) = bitsOfBytesLsb X := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp at hi
  simp only [turn', turn, Vector.getElem_toList, Vector.getElem_ofFn, Fin.getElem_fin, getElem_first, opposite,
    getElem_bitsOfBytesMsb, getElem_bitsOfBytesLsb, length_bitsOfBytesMsb]
  congr 1 <;> first | omega | (congr 1; omega)

theorem turn'_bitsOfBytesLsb (X : Bytes) : turn' (bitsOfBytesLsb X) = bitsOfBytesMsb X := by
  rw [← turn'_bitsOfBytesMsb, turn'_turn']

theorem digits_bigEndian (n T : Nat) : (Binary.bigEndian n).digits T = bitsMsb (.ofNat n T) := by
  ext j hj
  have : j < n := hj
  have : (bitsMsb (BitVec.ofNat n T))[j] = T.testBit (n - 1 - j) := by
    simp [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat]; omega
  refine .trans ?_ this.symm
  simp [Binary.digits, Binary.bigEndian, Nat.sub_sub, Nat.add_comm]

end Standards.Sp800108Second
