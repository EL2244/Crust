import Proof.Program.Words
/-! # The operations of field.h whose text is the same on both curves -/
namespace HashToGroup.Program
open Standards HashToGroup HashToGroup.Code Isa NistP.Word Isa.Word NistP.Shell
open Rfc8017 (OS2IP I2OSP)
open Rfc9380 (CMOV)

variable {p : ℕ} [NeZero p]

/-- What the proofs need of a format. -/
structure Fits (B : Build) (p : ℕ) : Prop where
  mono : ∀ {i j a}, B.mag i a → i ≤ j → B.mag j a
  loose : ∀ {a}, B.mag 8 a → B.loose a
  plain : ∀ {a}, val 64 a < p → B.plain a
  zero : B.mag 0 (.replicate B.n 0)
  pos : 0 < B.L
  bytes : p ≤ 256 ^ B.L

theorem upTo_eq {i o ms ms' : List ℕ} : upTo i o ms = some ms' ↔
    (ms.length = i.length ∧ (ms.zip i).all (fun x => x.1 ≤ x.2)) ∧ ms' = o := by
  simp only [upTo, Option.ite_none_right_eq_some, Option.some.injEq, @eq_comm _ o]

theorem word_one (x : List W) (o : ℕ) : word (sub x o 1) 0 = word x o := rfl
theorem word_cons (a : W) (x : List W) : word (a :: x) 0 = a := rfl
theorem sub_canon (B : Build) (F : Calls) (a : List W) : sub (canon B F a) 0 B.n = canon B F a := sub_self (length_sub ..)
theorem sub_again (x : List W) (o k : ℕ) : sub (sub x o k) 0 k = sub x o k := sub_self (length_sub ..)

/-- Unfolds formats, and reads operands off the lists that are passed. -/
macro "parts" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp (disch := simp [canon]) only [fmt, Fmt.Holds,
  Fmt.holds, Fmt.width, Fmt.views, Fmt.view, Val.fe, Val.pair, Val.mask, Val.num, Val.str, Build.at, Build.at2, Nat.zero_mul,
  Nat.one_mul, Nat.zero_add, word_one, word_cons, sub_again, sub_canon, sub_left, sub_right, word_right, isMask, and_true] $[$loc]?)

set_option hygiene false in
/-- Opens `Meets` with the text `t` of the operation: words `x` whose parts have magnitudes `i, j, k` by `hx`, which are admitted by `hm`.  The goal is the
conjunction of the bound and the value. -/
macro "open_op " t:term : tactic => `(tactic| (
  intro s e x ms ms' hx hm
  obtain rfl := Option.some.inj e
  dsimp only at hx hm ⊢
  rcases ms with _ | ⟨i, _ | ⟨j, _ | ⟨k, _ | ⟨_, _⟩⟩⟩⟩ <;> simp only [Fmt.Holds, and_false] at hx
  simp [upTo_eq, one, two, cmovMag] at hm
  obtain ⟨hm, rfl⟩ := hm
  refine And.imp_right (fun h => ?_) (?_ : _ ∧ ?v)
  · constructor <;> (repeat intro (_ : Val _)) <;> rintro ⟨⟨⟩, a, b⟩
    simp only [Fmt.views, List.cons.injEq, and_true] at a b
    repeat (obtain ⟨e, a⟩ : _ ∧ _ := a; subst e)
    repeat (obtain ⟨e, b⟩ : _ ∧ _ := b; subst e)
    subst a b
    exact h
  try simp only [$t:term]
  parts at hx ⊢))

/-- A contract at the words that are passed. -/
macro "call " c:ident " := " t:term : tactic => `(tactic| (have $c := $t; parts at $c:ident))

variable {B : Build} {F : Calls} {op : Key → List W → List W} {wide : ℕ} {Q : Pairs p}
  (G : Fits B p) (T : Text B F op B.n (canon B F)) (Lb : Library B F p) (S : Symbols B F p) (R : Runs B F Q)

local notation "Does" k => Meets (Build.L B) (fmt B wide (Fits.mono G) Q) (op k) k

macro "masks" : tactic => `(tactic| exact ⟨isMask.1 (by decide), by decide⟩)

theorem pick_mask (c : Bool) (a b : W) : pick (mask c) a b = CMOV b a c := by
  cases c
  · exact sel_zero rfl rfl
  · exact sel_ones rfl rfl

theorem zip_pick (c : Bool) {a b : List W} (h : a.length = b.length) : .zipWith (pick (mask c)) a b = CMOV b a c := by
  cases c <;> refine List.ext_getElem (by simp [CMOV, h]) fun _ _ _ => by simp [pick_mask, CMOV]

/-- 0 - b for a bit b. -/
theorem neg_bit {b : W} {c : Bool} (h : b.toNat = c.toNat) : 0 - b = mask c := by
  rw [BitVec.eq_of_toNat_eq (x := b) (y := .ofNat 64 c.toNat) (by cases c <;> exact h)]
  cases c <;> decide

theorem canon_num (Lb : Library B F p) (G : Fits B p) {x o i} (h : B.mag i (sub x o B.n)) (hi : i ≤ 8) :
    IsNum (canon B F (sub x o B.n)) (B.fe p (sub x o B.n)) := by
  call c := Lb.to_words (sub x o B.n)
  exact c (G.loose (G.mono h hi))

theorem from_num (Lb : Library B F p) (G : Fits B p) {y} {v : GF p} (h : IsNum (sub y 0 B.n) v) :
    B.Is 1 (sub (B.lib F "fe_from_words" (sub y 0 B.n)) 0 B.n) v := by
  call c := Lb.from_words (sub y 0 B.n)
  exact h.cut ▸ c (G.plain h.lt)

theorem read_bytes (Lb : Library B F p) {x o} (h : IsBytes (sub x o B.L)) :
    val 64 (sub (B.lib F "words_from_bytes" (sub x o B.L)) 0 B.n) = number x o B.L := by
  call c := Lb.from_bytes (sub x o B.L)
  exact c _ (words_octets h).symm

section
include T

theorem mask_not : Does .mask_not := by
  open_op T.mask_not
  obtain ⟨a, h⟩ := hx
  rw [h]; cases a <;> masks

theorem mask_and : Does .mask_and := by
  open_op T.mask_and
  obtain ⟨⟨a, h⟩, b, g⟩ := hx
  rw [h, g]; cases a <;> cases b <;> masks

theorem mask_or : Does .mask_or := by
  open_op T.mask_or
  obtain ⟨⟨a, h⟩, b, g⟩ := hx
  rw [h, g]; cases a <;> cases b <;> masks

theorem mask_xor : Does .mask_xor := by
  open_op T.mask_xor
  obtain ⟨⟨a, h⟩, b, g⟩ := hx
  rw [h, g]; cases a <;> cases b <;> masks

theorem mask_select : Does .mask_select := by
  open_op T.mask_select
  obtain ⟨⟨a, h⟩, ⟨b, g⟩, c, f⟩ := hx
  rw [h, g, f, pick_mask]; cases a <;> cases b <;> cases c <;> masks

theorem put_words : Does .put_words := by
  open_op T.put_words
  exact hx

theorem cmov : Does .fe_cmov := by
  open_op T.cmov
  obtain ⟨h, g, c, f⟩ := hx
  rw [f, zip_pick c (by simp), mask_view]
  cases c <;> simp only [CMOV, reduceIte, reduceCtorEq, sub_again, and_true]
  exacts [G.mono h (le_max_left ..), G.mono g (le_max_right ..)]

theorem top_bit : Does .top_bit := by
  open_op T.top_bit
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero G.pos.ne'
  rw [e] at hx ⊢
  have b : (word x 0).toNat ≤ 255 := hx.1
  rw [neg_bit (c := ((word x 0).setWidth 8).msb), mask_view]
  · exact ⟨⟨_, rfl⟩, rfl⟩
  · simp only [catEval, catNat, Atom.eval, BitVec.msb_eq_decide, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
    by_cases h : 128 ≤ (word x 0).toNat % 256 <;> simp [h] <;> omega

section
include R

theorem sqrn : Does .fe_sqrn := by
  open_op T.sqrn
  call c := R.sqr (sub x 0 B.n ++ [word x B.n])
  exact c _ (G.mono hx.1 hm.1) rfl hx.2.1 (hx.2.2.trans hm.2)

theorem load2 : Does .fe2_load := by
  open_op T.load2
  call c := R.load (sub x 0 B.n ++ sub x B.n B.n)
  simpa only [Prod.ext_iff] using c (G.loose (G.mono hx.1 hm.1)) (G.loose (G.mono hx.2 hm.2))

theorem store2 : Does .fe2_store := by
  open_op T.store2
  call c := R.store (sub x 0 B.pair)
  rw [sub_sub (by omega), sub_sub (by omega), Nat.zero_add, Nat.zero_add]
  have c := c (Q.mono hx hm)
  exact ⟨⟨c.1.1, c.2.1⟩, c.1.2, c.2.2⟩

theorem mul2 : Does .fe2_mul := by
  open_op T.mul2
  call c := R.mul (sub x 0 B.pair ++ sub x B.pair B.pair)
  simpa only [Prod.ext_iff] using c (Q.mono hx.1 hm.1) (Q.mono hx.2 hm.2)

theorem sqrn2 : Does .fe2_sqrn := by
  open_op T.sqrn2
  call c := R.sqr2 (sub x 0 B.pair ++ [word x B.pair])
  simpa only [Prod.ext_iff] using c _ (Q.mono hx.1 hm.1) rfl hx.2.1 (hx.2.2.trans hm.2)
end

include Lb

theorem mul : Does .fe_mul := by
  open_op T.mul
  call c := Lb.mul (sub x 0 B.n ++ sub x B.n B.n)
  exact c (G.loose (G.mono hx.1 hm.1)) (G.loose (G.mono hx.2 hm.2))

theorem sqr : Does .fe_sqr := by
  open_op T.sqr
  call c := Lb.sqr (sub x 0 B.n)
  exact c (G.loose (G.mono hx hm))

theorem add : Does .fe_add := by
  open_op T.add
  call c := Lb.add (sub x 0 B.n ++ sub x B.n B.n)
  exact c _ _ hx.1 hx.2 (by omega)

theorem diff : Does .fe_sub := by
  open_op T.diff
  call c := Lb.diff (sub x 0 B.n ++ sub x B.n B.n)
  exact c _ hx.1 (G.mono hx.2 hm.2) (by omega)

theorem neg : Does .fe_neg := by
  open_op T.neg
  call c := Lb.diff (.replicate B.n 0 ++ sub x 0 B.n)
  have c := c 0 G.zero (G.mono hx hm) (by omega)
  rw [Build.fe, val_zeros] at c
  exact c

theorem is_zero : Does .fe_is_zero := by
  open_op T.is_zero
  call c := Lb.is_zero (sub x 0 B.n)
  rw [c (G.loose (G.mono hx hm)), mask_view]
  exact ⟨⟨_, rfl⟩, rfl⟩

theorem is_odd : Does .fe_is_odd := by
  open_op T.is_odd
  have c := canon_num Lb G hx hm
  rw [neg_bit (c := odd (B.fe p (sub x 0 B.n))), mask_view]
  · exact ⟨⟨_, rfl⟩, rfl⟩
  rw [and_one, odd, Rfc9380.sgn0_m_eq_1, ← c, val_parity]
  rcases Nat.mod_two_eq_zero_or_one _ with h | h <;> rw [h] <;> rfl

theorem to_bytes : Does .fe_to_bytes := by
  open_op T.to_bytes
  have a := canon_num Lb G hx hm
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (mt Rfc8017.I2OSP_eq_none.1 (a.lt.trans_le G.bytes).not_ge)
  call c := Lb.to_bytes (canon B F (sub x 0 B.n) ++ [mask true])
  rw [c b hb trivial, ← a, hb]
  exact ⟨isBytes_words _, congrArg some (octets_words _).symm⟩

include S

theorem is_square : Does .fe_is_square := by
  open_op T.is_square
  have a := canon_num Lb G hx hm
  call c := S.one (canon B F (sub x 0 B.n))
  obtain ⟨c, h, g⟩ := c a.lt
  rw [h, mask_view]
  exact ⟨⟨_, rfl⟩, a.num ▸ g⟩

theorem is_square2 : Does .fe_is_square2 := by
  open_op T.is_square2
  have a := canon_num Lb G hx.1 hm.1
  have b := canon_num Lb G hx.2 hm.2
  have c := S.two (canon B F (sub x 0 B.n) ++ canon B F (sub x B.n B.n))
  call c0 := (c · · 0 (by decide))
  call c1 := (c · · 1 (by decide))
  obtain ⟨u, h, g⟩ := c0 a.lt b.lt
  obtain ⟨v, h', g'⟩ := c1 a.lt b.lt
  rw [word_sub (by decide), word_sub (by decide), h, h', mask_view, mask_view]
  exact ⟨⟨⟨_, rfl⟩, _, rfl⟩, a.num ▸ g, b.num ▸ g'⟩

theorem inv : Does .fe_inv := by
  open_op T.inv
  have a := canon_num Lb G hx hm
  call c := S.inv (canon B F (sub x 0 B.n))
  obtain ⟨_, v, -, g, f⟩ := c a.lt
  have r := from_num Lb G g
  exact ⟨r.1, fun z => r.2.trans ((a.num ▸ f) z).2⟩

theorem inv_is_square : Does .fe_inv_is_square := by
  open_op T.inv_is_square
  have a := canon_num Lb G hx hm
  call c := S.inv (canon B F (sub x 0 B.n))
  obtain ⟨u, v, h, g, f⟩ := c a.lt
  have r := from_num Lb G g
  rw [h, mask_view, r.2]
  exact ⟨⟨r.1, _, rfl⟩, fun z => (a.num ▸ f) z |>.symm⟩

/-- With the four operations whose text depends on the curve, these are all. -/
theorem all_meet (R : Runs B F Q) (h1 : Does .fe_carry) (h2 : Does .fe_mul_small) (h3 : Does .fe_from_bytes)
    (h4 : Does .fe_from_wide) : ∀ e ∈ sigs, Does e.1 := by
  simp only [sigs, List.forall_mem_cons]
  exact ⟨mask_not G T, mask_and G T, mask_or G T, mask_xor G T, mask_select G T, mul G T Lb, sqr G T Lb, sqrn G T R,
    add G T Lb, diff G T Lb, neg G T Lb, cmov G T, h1, h2, is_zero G T Lb, is_odd G T Lb, is_square G T Lb S,
    is_square2 G T Lb S, inv G T Lb S, inv_is_square G T Lb S, h3, h4, top_bit G T, to_bytes G T Lb, load2 G T R,
    store2 G T R, mul2 G T R, sqrn2 G T R, put_words G T, fun _ h => nomatch h⟩
end

end HashToGroup.Program
