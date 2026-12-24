import Standards.Fips202.Lemmas
import Standards.Fips204
import Standards.Pseudocode.Lemmas

/-! When the unbounded loops of the library's FIPS 204 end, and with which value. -/
namespace Agree.MlDsa
open Standards Standards.Fips204

/-! ## Streams -/

/-- Byte `i` of the output of `X`. -/
def stream (X : XOF) (M : Bytes) (i : Nat) : Byte := (X M (i + 1))[i]

variable [F : Fips202.Functions]

theorem getElem_H (M ℓ) (i : Nat) (hi : i < ℓ) : (H M ℓ)[i] = stream H M i := by
  simp only [stream, H, SHAKE256, bytesOfBitsLsb, Vector.getElem_ofFn, Vector.getElem_cast]
  congr 4; funext j; exact (F.extend ..).2

theorem getElem_G (M ℓ) (i : Nat) (hi : i < ℓ) : (G M ℓ)[i] = stream G M i := by
  simp only [stream, G, SHAKE128, bytesOfBitsLsb, Vector.getElem_ofFn, Vector.getElem_cast]
  congr 4; funext j; exact (F.extend ..).1

theorem squeeze_H (M p ℓ) : H.Squeeze ⟨⟨M⟩, p⟩ ℓ = (⟨⟨M⟩, p + ℓ⟩, .ofFn fun i => stream H M (p + i)) := by
  simp only [H.Squeeze, Squeeze, split, Prod.mk.injEq, true_and]; ext1; simp [getElem_H]

theorem squeeze_G (M p ℓ) : G.Squeeze ⟨⟨M⟩, p⟩ ℓ = (⟨⟨M⟩, p + ℓ⟩, .ofFn fun i => stream G M (p + i)) := by
  simp only [G.Squeeze, Squeeze, split, Prod.mk.injEq, true_and]; ext1; simp [getElem_G]

/-! ## Loops that collect 256 values -/

section
omit F
variable {α : Type} (c : Nat → List (Option α))

/-- The values other than ⊥ in the first `t` turns, if turn `i` gives `c i`. -/
def accepted (t : Nat) : List α := (List.range t).flatMap fun i => (c i).filterMap id

def push (s : Vector α 256 × Nat) (o : Option α) : Vector α 256 × Nat :=
  if let some z := o then if h : s.2 < 256 then (s.1.set s.2 z, s.2 + 1) else s else s

inductive Collects (r : Vector α 256) : Nat → Vector α 256 × Nat → Prop
  | done {t j} : ¬ j < 256 → Collects r t (r, j)
  | turn {t s} : s.2 < 256 → Collects r (t + 1) ((c t).foldl push s) → Collects r t s

theorem collects_iff (r a : Vector α 256) : Collects c r 0 (a, 0) ↔ ∃ t, r.toList <+: accepted c t := by
  let Holds (s : Vector α 256 × Nat) (l : List α) := s.2 ≤ 256 ∧ s.1.toList.take s.2 = l.take 256
  have one (s l o) (h : Holds s l) : Holds (push s o) (l ++ [o].filterMap id) := by
    obtain ⟨h₁, h₂⟩ := h
    have len := congrArg List.length h₂
    simp only [List.length_take, Vector.length_toList] at len
    obtain _ | z := o
    · exact ⟨h₁, by simpa [push] using h₂⟩
    simp only [push]
    split
    next h =>
      refine ⟨h, ?_⟩
      rw [List.take_of_length_le (l := l) (by omega)] at h₂
      rw [List.take_succ_eq_append_getElem (by simpa using h), List.take_of_length_le (l := _ ++ _) (by simp; omega)]
      simp [← h₂, Vector.toList_set, List.take_set_of_le]
    next h => exact ⟨h₁, h₂.trans (List.take_append_of_le_length (by omega)).symm⟩
  have next (s t) (h : Holds s (accepted c t)) : Holds ((c t).foldl push s) (accepted c (t + 1)) := by
    rw [accepted, List.range_succ, List.flatMap_append, List.flatMap_singleton, ← accepted]
    generalize accepted c t = l at h
    induction c t generalizing s l with
    | nil => simpa using h
    | cons o L ih => simpa [← List.filterMap_append, List.append_assoc] using ih _ _ (one s l o h)
  have sound (r t s) (h : Collects c r t s) (hs : Holds s (accepted c t)) : ∃ u, r.toList <+: accepted c u := by
    induction h with
    | @done t j h =>
      refine ⟨t, ?_⟩
      rw [← List.take_of_length_le (l := r.toList) (i := j) (by simp; omega), hs.2]
      exact List.take_prefix ..
    | turn _ _ ih => exact ih (next _ _ hs)
  have ends (u t s) (h : 256 ≤ (accepted c (t + u)).length) (hs : Holds s (accepted c t)) : ∃ r, Collects c r t s := by
    induction u generalizing t s with
    | zero => exact ⟨s.1, .done (by have := congrArg List.length hs.2; simp at this h; omega)⟩
    | succ u ih =>
      by_cases e : s.2 < 256
      · exact (ih (t + 1) _ (by rwa [Nat.add_right_comm]) (next _ _ hs)).imp fun _ => .turn e
      · exact ⟨s.1, .done e⟩
  have mono {t u} (h : t ≤ u) : accepted c t <+: accepted c u := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
    simp [accepted, List.range_add]
  have zero : Holds (a, 0) (accepted c 0) := ⟨by omega, rfl⟩
  refine ⟨fun h => sound _ _ _ h zero, fun ⟨t, h⟩ => ?_⟩
  obtain ⟨r', hr⟩ := ends t 0 _ (by simpa using h.length_le) zero
  obtain ⟨u, hu⟩ := sound _ _ _ hr zero
  exact Vector.toList_inj.1 ((List.prefix_of_prefix_length_le (hu.trans (mono (Nat.le_max_left u t)))
    (h.trans (mono (Nat.le_max_right u t))) (by simp)).eq_of_length (by simp)) ▸ hr
end

/-- What turn `t` of Algorithm 30 reads. -/
def threeBytes (M : Bytes) (t : Nat) : List (Option (Z q)) :=
  [CoeffFromThreeBytes (stream G M (3 * t)) (stream G M (3 * t + 1)) (stream G M (3 * t + 2))]

theorem RejNTTPoly_iff (ρ : 𝔹 34) (r : Tq) :
    RejNTTPoly ρ = some r ↔ ∃ t, r.toList <+: accepted (threeBytes ρ) t := by
  have turn (next : Squeezing G → Tq → Nat → IfEnds Tq) (t â j) (hj : j < 256) :
      (let (ctx, s) := G.Squeeze ⟨⟨ρ⟩, 3 * t⟩ 3
        let (â, j) := if let some z := CoeffFromThreeBytes s[0] s[1] s[2] then (â.set j z, j + 1) else (â, j)
        next ctx â j) = next ⟨⟨ρ⟩, 3 * (t + 1)⟩ ((threeBytes ρ t).foldl push (â, j)).1
          ((threeBytes ρ t).foldl push (â, j)).2 := by
    simp only [squeeze_G, threeBytes, push, hj, Vector.getElem_ofFn, List.foldl, dif_pos, Nat.add_zero]
    cases CoeffFromThreeBytes .. <;> rfl
  rw [← collects_iff _ r 0]
  refine ⟨fun h => RejNTTPoly.while.partial_correctness (fun ctx â j r => ∀ t, ctx = ⟨⟨ρ⟩, 3 * t⟩ →
    Collects (threeBytes ρ) r t (â, j)) ?_ _ _ _ _ h 0 rfl, fun h => ?_⟩
  · rintro next ih _ â j r h t rfl
    split at h
    next hj => exact .turn hj (ih _ _ _ _ (turn next t â j hj ▸ h) (t + 1) rfl)
    next hj => exact Option.some.inj h ▸ .done hj
  · suffices ∀ t s, Collects (threeBytes ρ) r t s → RejNTTPoly.while ⟨⟨ρ⟩, 3 * t⟩ s.1 s.2 = some r from this 0 _ h
    intro t s h
    induction h with
    | done h => rw [RejNTTPoly.while, dif_neg h]
    | turn h _ ih => rw [RejNTTPoly.while, dif_pos h]; exact (turn _ _ _ _ h).trans ih

variable [P : ParameterSet]

/-- What turn `t` of Algorithm 31 reads. -/
def halfBytes (M : Bytes) (t : Nat) : List (Option (Range (-η) η)) :=
  [CoeffFromHalfByte ((stream H M t).toNat mod 16), CoeffFromHalfByte ⟨(stream H M t).toNat / 16, by omega⟩]

theorem RejBoundedPoly_iff (ρ : 𝔹 66) (r : Bounded) :
    RejBoundedPoly ρ = some r ↔ ∃ t, r.toList <+: accepted (halfBytes ρ) t := by
  have turn (next : Squeezing H → Bounded → Nat → IfEnds Bounded) (t a j) (hj : j < 256) :
      (let (ctx, z) := H.Squeeze ⟨⟨ρ⟩, t⟩ 1
        let z₀ := CoeffFromHalfByte (z[0].toNat mod 16)
        let z₁ := CoeffFromHalfByte ⟨z[0].toNat / 16, by omega⟩
        let (a, j) := if let some z₀ := z₀ then (a.set j z₀, j + 1) else (a, j)
        let (a, j) := if let some z₁ := z₁ then if hj : j < 256 then (a.set j z₁, j + 1) else (a, j) else (a, j)
        next ctx a j) = next ⟨⟨ρ⟩, t + 1⟩ ((halfBytes ρ t).foldl push (a, j)).1 ((halfBytes ρ t).foldl push (a, j)).2 := by
    have two (ctx) (z₀ z₁ : Option (Range (-η) η)) :
        (let (a, j) := if let some z₀ := z₀ then (a.set j z₀, j + 1) else (a, j)
          let (a, j) := if let some z₁ := z₁ then if hj : j < 256 then (a.set j z₁, j + 1) else (a, j) else (a, j)
          next ctx a j) = next ctx ([z₀, z₁].foldl push (a, j)).1 ([z₀, z₁].foldl push (a, j)).2 := by
      cases z₀ <;> cases z₁ <;> simp [push, hj]
    rw [squeeze_H]; exact two ..
  rw [← collects_iff _ r 0]
  refine ⟨fun h => RejBoundedPoly.while.partial_correctness (fun ctx a j r => ∀ t, ctx = ⟨⟨ρ⟩, t⟩ →
    Collects (halfBytes ρ) r t (a, j)) ?_ _ _ _ _ h 0 rfl, fun h => ?_⟩
  · rintro next ih _ a j r h t rfl
    split at h
    next hj => exact .turn hj (ih _ _ _ _ (turn next t a j hj ▸ h) (t + 1) rfl)
    next hj => exact Option.some.inj h ▸ .done hj
  · suffices ∀ t s, Collects (halfBytes ρ) r t s → RejBoundedPoly.while ⟨⟨ρ⟩, t⟩ s.1 s.2 = some r from this 0 _ h
    intro t s h
    induction h with
    | done h => rw [RejBoundedPoly.while, dif_neg h]
    | turn h _ ih => rw [RejBoundedPoly.while, dif_pos h]; exact (turn _ _ _ _ h).trans ih

/-! ## The signing loop -/

theorem while_iff (ŝ₁ ŝ₂ th₀ Â μ ρ'' κ) (a : Accepted) :
    ML_DSA.Sign_internal.while ŝ₁ ŝ₂ th₀ Â μ ρ'' κ none = some a ↔
      ∃ n, (∀ j < n, ML_DSA.Sign_internal.attempt ŝ₁ ŝ₂ th₀ Â μ ρ'' (κ + ℓ * j) = some none) ∧
        ML_DSA.Sign_internal.attempt ŝ₁ ŝ₂ th₀ Â μ ρ'' (κ + ℓ * n) = some (some a) := by
  refine ⟨fun h => ML_DSA.Sign_internal.while.partial_correctness ŝ₁ ŝ₂ th₀ Â μ ρ'' (fun κ zh a => zh = some a ∨
    zh = none ∧ ∃ n, (∀ j < n, ML_DSA.Sign_internal.attempt ŝ₁ ŝ₂ th₀ Â μ ρ'' (κ + ℓ * j) = some none) ∧
      ML_DSA.Sign_internal.attempt ŝ₁ ŝ₂ th₀ Â μ ρ'' (κ + ℓ * n) = some (some a)) ?_ _ _ _ h |>.elim nofun (·.2),
    fun h => ?_⟩
  · rintro next ih κ (_ | zh) a h
    · obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
      rcases ih _ _ _ h with rfl | ⟨rfl, n, h1, h2⟩
      · exact .inr ⟨rfl, 0, nofun, hx⟩
      · refine .inr ⟨rfl, n + 1, fun j hj => ?_, by rwa [Nat.mul_succ, Nat.add_comm (ℓ * n), ← Nat.add_assoc]⟩
        cases j with
        | zero => exact hx
        | succ j => rw [Nat.mul_succ, Nat.add_comm (ℓ * j), ← Nat.add_assoc]; exact h1 j (by omega)
    · exact .inl h
  · obtain ⟨n, h1, h2⟩ := h
    induction n generalizing κ with
    | zero =>
      rw [ML_DSA.Sign_internal.while]
      exact Option.bind_eq_some_iff.2 ⟨_, h2, ML_DSA.Sign_internal.while.eq_def ..⟩
    | succ n ih =>
      rw [ML_DSA.Sign_internal.while]
      refine Option.bind_eq_some_iff.2 ⟨_, h1 0 (by omega), ih _ (fun j hj => ?_)
        (by rwa [Nat.mul_succ, Nat.add_comm (ℓ * n), ← Nat.add_assoc] at h2)⟩
      have := h1 (j + 1) (by omega)
      rwa [Nat.mul_succ, Nat.add_comm (ℓ * j), ← Nat.add_assoc] at this

/-! ## Loops that fill a vector -/

omit P F in
theorem fill_iff {α : Type} {n : Nat} (g : Fin n → α → Option α) (v w : Vector α n) :
    (forIn (List.finRange n) v fun r v => do pure (.yield (v.set r (← g r v[r])))) = some w ↔
      ∀ r : Fin n, g r v[r] = some w[r] := by
  suffices ∀ L : List (Fin n), L.Nodup → ∀ v : Vector α n,
      (forIn L v fun r v => do pure (.yield (v.set r (← g r v[r])))) = some w ↔
        ∀ r : Fin n, if r ∈ L then g r v[r] = some w[r] else w[r] = v[r] by
    simpa using this _ (List.nodup_finRange n) v
  intro L hL v
  induction L generalizing v with
  | nil => simpa using ⟨fun h => by simp [h], fun h => Vector.ext fun i hi => (h ⟨i, hi⟩).symm⟩
  | cons a L ih =>
    obtain ⟨ha, hL⟩ := List.nodup_cons.1 hL
    have get (x) (r : Fin n) : (v.set a x)[r] = if r = a then x else v[r] := by
      simp [Vector.getElem_set, Fin.ext_iff, eq_comm]
    simp only [List.forIn_cons, bind_assoc, pure_bind]
    rw [Option.bind_eq_bind, Option.bind_eq_some_iff]
    simp only [ih hL, get, List.mem_cons]
    refine ⟨fun ⟨x, hx, h⟩ r => ?_, fun h => ⟨w[a], by simpa using h a, fun r => ?_⟩⟩
    all_goals have := h r; have := h a; grind

theorem ExpandA_iff (ρ : 𝔹 32) (A : Vector (Vector Tq ℓ) k) : ExpandA ρ = some A ↔
    ∀ (r : Fin k) (s : Fin ℓ), RejNTTPoly (ρ ++ IntegerToBytes s 1 ++ IntegerToBytes r 1) = some A[r][s] := by
  have row (f : Fin ℓ → Option Tq) (r : Fin k) (L : List (Fin ℓ)) (B : Vector (Vector Tq ℓ) k) :
      (forIn L B fun s B => do pure (.yield (B.set r (B[r].set s (← f s))))) =
        (forIn L B[r] fun s v => do pure (.yield (v.set s (← f s)))) >>= fun v => pure (B.set r v) := by
    induction L generalizing B with
    | nil => simp
    | cons s L ih => simp only [List.forIn_cons, bind_assoc, pure_bind, ih]; simp
  simp only [ExpandA, row, bind_pure, bind_assoc, pure_bind]
  refine (fill_iff (fun r v => forIn (List.finRange ℓ) v fun (s : Fin ℓ) v => do
    pure (.yield (v.set s (← RejNTTPoly (ρ ++ IntegerToBytes s 1 ++ IntegerToBytes r 1))))) 0 A).trans ?_
  exact forall_congr' fun r => fill_iff (fun _ _ => _) _ _

theorem ExpandS_iff (ρ : 𝔹 64) (s₁ s₂) : ExpandS ρ = some (s₁, s₂) ↔
    (∀ r : Fin ℓ, RejBoundedPoly (ρ ++ IntegerToBytes r 2) = some s₁[r]) ∧
      ∀ r : Fin k, RejBoundedPoly (ρ ++ IntegerToBytes (r + ℓ) 2) = some s₂[r] := by
  rw [← fill_iff (fun r _ => RejBoundedPoly (ρ ++ IntegerToBytes r 2)) 0,
    ← fill_iff (fun r _ => RejBoundedPoly (ρ ++ IntegerToBytes (r + ℓ) 2)) 0]
  simp only [ExpandS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq]
  exact ⟨fun ⟨_, h1, _, h2, e1, e2⟩ => ⟨e1 ▸ h1, e2 ▸ h2⟩, fun ⟨h1, h2⟩ => ⟨_, h1, _, h2, rfl, rfl⟩⟩

/-! ## SampleInBall -/

/-- What the byte `j` does to `c` and `i`: it is dropped if `j > i` or if all turns are over. -/
def place (h : Bits) (s : R × Nat) (j : Byte) : R × Nat :=
  if hi : s.2 < 256 ∧ j.toNat ≤ s.2 then
    ((s.1.set s.2 s.1[j.toNat]).set j.toNat ((-1) ^ (h.getD (s.2 + τ - 256) false).toNat), s.2 + 1)
  else s

omit P in
theorem next_iff (M : Bytes) (i p : Nat) (r) :
    SampleInBall.while i ⟨⟨M⟩, p + 1⟩ #v[stream H M p] = some r ↔ ∃ n, r = (⟨⟨M⟩, p + n + 1⟩, #v[stream H M (p + n)]) ∧
      (stream H M (p + n)).toNat ≤ i ∧ ∀ u < n, i < (stream H M (p + u)).toNat := by
  have one (p) : H.Squeeze ⟨⟨M⟩, p⟩ 1 = (⟨⟨M⟩, p + 1⟩, #v[stream H M p]) := squeeze_H ..
  refine ⟨fun h => SampleInBall.while.partial_correctness i (fun ctx j r => ∀ p, ctx = ⟨⟨M⟩, p + 1⟩ →
    j = #v[stream H M p] → ∃ n, r = (⟨⟨M⟩, p + n + 1⟩, #v[stream H M (p + n)]) ∧
      (stream H M (p + n)).toNat ≤ i ∧ ∀ u < n, i < (stream H M (p + u)).toNat) ?_ _ _ _ h p rfl rfl, ?_⟩
  · rintro next ih _ _ r h p rfl rfl
    split at h
    next c =>
      rw [one] at h
      obtain ⟨n, h1, h2, h3⟩ := ih _ _ _ h (p + 1) rfl rfl
      rw [Nat.add_right_comm p, Nat.add_assoc p] at h1 h2
      refine ⟨n + 1, h1, h2, fun u hu => ?_⟩
      cases u with
      | zero => exact c
      | succ u => simpa only [Nat.add_right_comm p 1, Nat.add_assoc p] using h3 u (by omega)
    next c => exact ⟨0, (Option.some.inj h).symm, Nat.not_lt.1 c, nofun⟩
  · rintro ⟨n, rfl, h2, h3⟩
    induction n generalizing p with
    | zero => rw [SampleInBall.while]; exact if_neg (Nat.not_lt.2 h2)
    | succ n ih =>
      rw [← Nat.add_assoc p n, Nat.add_right_comm p n] at h2 ⊢
      rw [SampleInBall.while, one]
      exact (if_pos (h3 0 (by omega))).trans <| ih _ h2 fun u hu => by simpa only [Nat.add_right_comm p 1, Nat.add_assoc p] using h3 (u + 1) (by omega)

theorem SampleInBall_iff (ρ : 𝔹 (lam / 4)) (c : R) : SampleInBall ρ = some c ↔
    ∃ n, ((List.range n).map fun t => stream H ρ (8 + t)).foldl (place (BytesToBits (H ρ 8)).toList) (0, 256 - τ) =
      (c, 256) := by
  have := P.range
  have one (p) : H.Squeeze ⟨⟨ρ⟩, p⟩ 1 = (⟨⟨ρ⟩, p + 1⟩, #v[stream H ρ p]) := squeeze_H ..
  have skip (h) (d : R) (i n) (s : Nat → Byte) (hs : ∀ u < n, 256 ≤ i ∨ i < (s u).toNat) :
      ((List.range n).map s).foldl (place h) (d, i) = (d, i) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.foldl_append, ih fun u hu => hs u (by omega)]
      exact dif_neg (by have := hs n (by omega); omega)
  have least (Q : Nat → Prop) (n) : (∀ u < n, Q u) ∨ ∃ m < n, ¬ Q m ∧ ∀ u < m, Q u := by
    induction n <;> grind
  have turns (h : Vector Bool 64) (L : List {i // 256 - τ ≤ i ∧ i ≤ 255}) (i m) (hL : L.map (·.val) = .range' i m)
      (hi : i + m = 256) (d : R) (p) : (do
        let s ← forIn L (d, (⟨⟨ρ⟩, p⟩ : Squeezing H)) fun x s => do
          let y ← SampleInBall.while x.val (H.Squeeze s.2 1).1 (H.Squeeze s.2 1).2
          pure (.yield ((s.1.set x.val s.1[y.2[0].toNat]).set y.2[0].toNat ((-1) ^ h[x.val + τ - 256].toNat), y.1))
        pure s.1) = some c ↔
      ∃ n, ((List.range n).map fun t => stream H ρ (p + t)).foldl (place h.toList) (d, i) = (c, 256) := by
    induction L generalizing i m d p with
    | nil =>
      obtain rfl : m = 0 := by simpa using congrArg List.length hL.symm
      obtain rfl : i = 256 := hi
      have z (n s) := skip h.toList d 256 n s fun _ _ => .inl (Nat.le_refl _)
      simp [z]
    | cons a L ih =>
      obtain _ | m := m
      · simp at hL
      obtain ⟨⟨i, ha⟩, rfl, hL⟩ := a, List.cons.inj hL
      have split (n k) (h1 : (stream H ρ (p + n)).toNat ≤ i) (h2 : ∀ u < n, i < (stream H ρ (p + u)).toNat) :
          ((List.range (n + 1 + k)).map fun t => stream H ρ (p + t)).foldl (place h.toList) (d, i) =
          ((List.range k).map fun t => stream H ρ (p + n + 1 + t)).foldl (place h.toList)
            ((d.set i d[(stream H ρ (p + n)).toNat]).set (stream H ρ (p + n)).toNat ((-1) ^ h[i + τ - 256].toNat),
              i + 1) := by
        rw [List.range_add, List.range_succ, List.map_append, List.map_append, List.foldl_append, List.foldl_append,
          skip _ _ _ _ _ fun u hu => .inr (h2 u hu), List.map_map]
        simp [place, show i < 256 by omega, h1, show i + τ - 256 < 64 by omega, Function.comp_def, Nat.add_assoc]
      simp only [List.forIn_cons, bind_assoc, pure_bind, one]
      rw [Option.bind_eq_bind, Option.bind_eq_some_iff]
      constructor
      · rintro ⟨_, hy, e⟩
        obtain ⟨n, rfl, h1, h2⟩ := (next_iff ..).1 hy
        obtain ⟨k, e⟩ := (ih _ _ hL (by omega) ..).1 e
        exact ⟨_, (split n k h1 h2).trans e⟩
      · rintro ⟨n, e⟩
        obtain h1 | ⟨k, hk, h1, h2⟩ := least (fun u => i < (stream H ρ (p + u)).toNat) n
        · rw [skip _ _ _ _ _ fun u hu => .inr (h1 u hu)] at e; cases e; omega
        · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hk)
          exact ⟨_, (next_iff ..).2 ⟨k, rfl, Nat.not_lt.1 h1, h2⟩,
            (ih _ _ hL (by omega) ..).2 ⟨n, (split k n (Nat.not_lt.1 h1) h2).symm.trans e⟩⟩
  have eight : (H.Squeeze ⟨⟨ρ⟩, 0⟩ 8).2 = H ρ 8 := by rw [squeeze_H]; ext1; simp [getElem_H]
  have := turns ((BytesToBits (H.Squeeze ⟨⟨ρ⟩, 0⟩ 8).2).cast (by simp)) (between (256 - τ) 255) (256 - τ) τ
    (List.ext_getElem (by simp [between]; omega) (by simp [between])) (by omega) 0 8
  rw [Vector.toList_cast, congrArg (fun s : 𝔹 8 => (BytesToBits s).toList) eight] at this
  exact this

end Agree.MlDsa
