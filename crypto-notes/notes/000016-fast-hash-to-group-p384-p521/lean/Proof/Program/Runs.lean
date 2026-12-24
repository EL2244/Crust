import Proof.Program.Loop
import Proof.Program.WordsShared
/-! # Runs of squarings and pairs, in terms of the field routines -/
namespace HashToGroup.Program
open Standards HashToGroup HashToGroup.Code Isa NistP.Shell

variable {p : ℕ} [NeZero p] {B : Build} {F : Calls}

/-- Two elements one after the other. -/
def side (G : Fits B p) : Pairs p where
  mag i x := B.mag i (sub x 0 B.n) ∧ B.mag i (sub x B.n B.n)
  mono h k := ⟨G.mono h.1 k, G.mono h.2 k⟩
  value x := (B.fe p (sub x 0 B.n), B.fe p (sub x B.n B.n))

/-- The routines of runs.c as expressions in a squaring, a product and a reduction of n words. -/
structure RunText (B : Build) (F : Calls) (n : ℕ) (sq : List W → List W) (mul : List W → List W → List W)
    (tight : List W → List W) : Prop where
  sqr : ∀ x, 0 < (word x n).toNat → (word x n).toNat ≤ 1024 →
    sub (B.own F "run_sqr" x) 0 n = sq^[(word x n).toNat] (sub x 0 n)
  load : ∀ x, sub (B.own F "pair_load" x) 0 (n + n) = tight (sub x 0 n) ++ tight (sub x n n)
  store : ∀ x, sub (B.own F "pair_store" x) 0 (n + n) = sub x 0 (n + n)
  mul : ∀ x, sub (B.own F "pair_mul" x) 0 (n + n) =
    mul (sub x 0 n) (sub x B.pair n) ++ mul (sub x n n) (sub x (B.pair + n) n)
  sqr2 : ∀ x, 0 < (word x B.pair).toNat → (word x B.pair).toNat ≤ 1024 → sub (B.own F "pair_run_sqr" x) 0 (n + n) =
    sq^[(word x B.pair).toNat] (sub x 0 n) ++ sq^[(word x B.pair).toNat] (sub x n n)

theorem halves {y a b : List W} {n m : ℕ} (h : sub y 0 (n + n) = a ++ b) (ha : a.length = n) (hb : b.length = n)
    (hm : n + n ≤ m) : sub (sub y 0 m) 0 n = a ∧ sub (sub y 0 m) n n = b := by
  have e1 := sub_left ha (y := b); have e2 := (sub_right ha).trans (sub_self hb)
  rw [← h] at e1 e2
  simp (disch := omega) only [sub_sub] at e1 e2 ⊢
  exact ⟨e1, e2⟩

variable (G : Fits B p) {sq : List W → List W} {mul : List W → List W → List W} {tight : List W → List W}

include G in
theorem is_iterate (hs : ∀ a, B.loose a → a.length = B.n → B.Is 1 (sq a) (B.fe p a ^ 2) ∧ (sq a).length = B.n) {a}
    (h : B.mag 1 a) (l : a.length = B.n) (k : ℕ) : B.Is 1 (sq^[k] a) (B.fe p a ^ 2 ^ k) ∧ (sq^[k] a).length = B.n := by
  induction k with
  | zero => exact ⟨⟨h, GF.toZMod_injective (by simp [GF.toZMod_pow])⟩, l⟩
  | succ k ih =>
    have := hs _ (G.loose (G.mono ih.1.1 (by decide))) ih.2
    rw [ih.1.2, show (B.fe p a ^ 2 ^ k) ^ 2 = B.fe p a ^ 2 ^ (k + 1) from
      GF.toZMod_injective (by simp only [GF.toZMod_pow, ← pow_mul, Nat.pow_succ])] at this
    rwa [Function.iterate_succ_apply']

theorem runs_of (T : RunText B F B.n sq mul tight) (hp : B.n + B.n ≤ B.pair)
    (hs : ∀ a, B.loose a → a.length = B.n → B.Is 1 (sq a) (B.fe p a ^ 2) ∧ (sq a).length = B.n)
    (hm : ∀ a b, B.loose a → B.loose b → a.length = B.n → b.length = B.n →
      B.Is 1 (mul a b) (B.fe p a * B.fe p b) ∧ (mul a b).length = B.n)
    (ht : ∀ a, B.loose a → a.length = B.n → B.Is 1 (tight a) (B.fe p a) ∧ (tight a).length = B.n) : Runs B F (side G) := by
  have loose : ∀ {a}, B.mag 3 a → B.loose a := fun h => G.loose (G.mono h (by decide))
  have three : ∀ {a}, B.mag 1 a → B.mag 3 a := fun h => G.mono h (by decide)
  constructor <;> intro x <;> (try simp only [side]) <;> parts
  · rintro _ h rfl k k'
    have := (is_iterate G hs h (length_sub ..) (word x B.n).toNat).1
    exact T.sqr x k k' ▸ ⟨three this.1, this.2⟩
  · intro a b
    have a := ht _ a (length_sub ..); have b := ht _ b (length_sub ..)
    have e := halves (T.load x) a.2 b.2 hp
    rw [e.1, e.2, a.1.2, b.1.2]
    exact ⟨⟨a.1.1, b.1.1⟩, rfl⟩
  · have e := T.store x
    have e1 := congrArg (sub · 0 B.n) e; have e2 := congrArg (sub · B.n B.n) e
    simp (disch := omega) only [sub_sub, Nat.zero_add] at e1 e2 ⊢
    rw [e1, e2]
    exact fun h => ⟨⟨h.1, rfl⟩, h.2, rfl⟩
  · simp (disch := omega) only [sub_sub (x := x), Nat.zero_add, Nat.add_zero]
    intro u v
    have a := hm _ _ (loose u.1) (loose v.1) (length_sub ..) (length_sub ..)
    have b := hm _ _ (loose u.2) (loose v.2) (length_sub ..) (length_sub ..)
    have e := halves (T.mul x) a.2 b.2 hp
    rw [e.1, e.2, a.1.2, b.1.2]
    exact ⟨⟨a.1.1, b.1.1⟩, rfl⟩
  · simp (disch := omega) only [sub_sub (x := x), Nat.zero_add, Nat.add_zero]
    rintro _ h rfl k k'
    have a := is_iterate G hs h.1 (length_sub ..) (word x B.pair).toNat
    have b := is_iterate G hs h.2 (length_sub ..) (word x B.pair).toNat
    have e := halves (T.sqr2 x k k') a.2 b.2 hp
    rw [e.1, e.2, a.1.2, b.1.2]
    exact ⟨⟨three a.1.1, three b.1.1⟩, rfl⟩

/-! ## The portable text -/

def both (n : ℕ) (f : List W → List W) (r : List W) : List W := f (sub r 0 n) ++ f (sub r n n)

theorem both_iterate {n : ℕ} {f : List W → List W} (len : ∀ r, (f r).length = n) (x : List W) (k : ℕ) :
    (both n f)^[k] (sub x 0 (n + n)) = f^[k] (sub x 0 n) ++ f^[k] (sub x n n) ∧
      (f^[k] (sub x 0 n)).length = n ∧ (f^[k] (sub x n n)).length = n := by
  induction k with
  | zero => exact ⟨by simpa [sub] using seg_append (x.getD · 0) 0 n n, length_sub .., length_sub ..⟩
  | succ k ih =>
    simp only [Function.iterate_succ_apply', len, and_true]
    rw [ih.1, both, sub_left ih.2.1, sub_right ih.2.1, sub_self ih.2.2]

def call1 (R : Build) (H : Calls) (f : String) (a : List W) : List W := sub (R.lib H f a) 0 R.n

/-- A function with the counted loop, whose step `one` acts on w words. -/
structure Counted (R : Build) (H : Calls) (name : String) (f : Fn) (w : ℕ) (one : List W → List W) : Prop where
  text : ∀ x, R.own H name x = f.eval H x
  loop : isLoop f (R.names.idxOf s!"p{R.curve}_{name ++ "_turn1"}") w
  turn : ∀ x, R.own H (name ++ "_turn1") x =
    mux (Op.eval .ltu (word x (w + 1)) (word x w) 0) (one (one (sub x 0 w))) (sub x 0 w)
  first : ∀ x, (start f).eval H x =
    mux (word x w &&& 1) (one (sub x 0 w)) (one (one (sub x 0 w))) ++ [(word x w - 1) >>> 1]

structure PortableText (R : Build) (H : Calls) (f g : Fn) : Prop where
  pair : R.pair = R.n + R.n
  sqr : Counted R H "run_sqr" f R.n (call1 R H "fe_sqr")
  sqr2 : Counted R H "pair_run_sqr" g (R.n + R.n) (both R.n (call1 R H "fe_sqr"))
  load : ∀ x, R.own H "pair_load" x = call1 R H "fe_tighten" (sub x 0 R.n) ++ call1 R H "fe_tighten" (sub x R.n R.n)
  store : ∀ x, R.own H "pair_store" x = sub x 0 (R.n + R.n)
  mul : ∀ x, R.own H "pair_mul" x = call1 R H "fe_mul" (sub x 0 R.n ++ sub x R.pair R.n) ++
    call1 R H "fe_mul" (sub x R.n R.n ++ sub x (R.pair + R.n) R.n)

theorem PortableText.runText {R : Build} {H : Calls} {f g : Fn} (T : PortableText R H f g) :
    RunText R H R.n (call1 R H "fe_sqr") (fun a b => call1 R H "fe_mul" (a ++ b)) (call1 R H "fe_tighten") := by
  have len : ∀ f a, (call1 R H f a).length = R.n := fun _ _ => length_sub ..
  refine ⟨fun x a b => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x a b => ?_⟩
  · rw [T.sqr.text, run_eq (len _) T.sqr.loop T.sqr.turn T.sqr.first x a b, sub_self (both_iterate (len _) x _).2.1]
  · rw [T.load, sub_self (by simp [len])]
  · rw [T.store, sub_again]
  · rw [T.mul, sub_self (by simp [len])]
  · rw [T.pair] at *
    have i := both_iterate (len "fe_sqr") x (word x (R.n + R.n)).toNat
    rw [T.sqr2.text, run_eq (by simp [both, len]) T.sqr2.loop T.sqr2.turn T.sqr2.first x a b, i.1,
      sub_self (by simp [i.2])]

end HashToGroup.Program
