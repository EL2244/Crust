import Proof.Program.Format
import Proof.Field.Tactic
import Theorems.Rfc8017.Primitives
/-!
# The operations of field.h on words: what the two curves share

`Text` writes most operations as expressions in the open routines; each curve confirms it by evaluation in the kernel.
-/
namespace HashToGroup.Program
open Standards HashToGroup HashToGroup.Code Isa NistP.Word Isa.Word NistP.Shell
open Rfc8017 (OS2IP I2OSP)

variable {p : ℕ} [NeZero p]

/-! ## From single operations to `Prims` -/

def only {K : Type} (k : Key) (xs ys : List (Val K)) : Key → Rel K := fun k' xs' ys' => k' = k ∧ xs' = xs ∧ ys' = ys

/-- `f` keeps the magnitudes and does the work of the operation `k`. -/
def Meets (L : ℕ) (M : Fmt (GF p)) (f : List W → List W) (k : Key) : Prop :=
  ∀ s, sigs.lookup k = some s → ∀ x ms ms', M.Holds s.ins ms x 0 → s.mag ms = some ms' →
    M.Holds s.outs ms' (f x) 0 ∧ Prims L (only k (M.views s.ins x 0) (M.views s.outs (f x) 0))

def idOf (s : List Shape) (k : Key) : ℕ := ((s.lookup k).map (·.1)).getD 0

theorem lookup_sigs : ∀ e ∈ sigs, sigs.lookup e.1 = some e.2 := by
  simp only [sigs, List.forall_mem_cons]
  and_intros <;> first | rfl | exact fun _ h => nomatch h

theorem mem_of_lookup' {k : Key} {b : Sig} : ∀ {l : List (Key × Sig)}, l.lookup k = some b → (k, b) ∈ l
  | [], h => nomatch h
  | (j, c) :: r, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e
      rw [eq_of_beq e, Option.some.inj h]; simp
    · exact List.mem_cons_of_mem _ (mem_of_lookup' h)

theorem words_of_meets {L : ℕ} {M : Fmt (GF p)} {F : Calls} {s : List Shape} {es : List (ℕ × Key × Sig)}
    (hn : ((prims s ++ es).map (·.2.1)).Nodup) (hs : sigs.all (fun e => (s.lookup e.1).isSome) = true)
    (h : ∀ e ∈ sigs, Meets L M (F.fn (idOf s e.1)) e.1) :
    (∀ e ∈ prims s, Bounds M (F.fn e.1) e.2.2) ∧ Prims L (seen M F (prims s ++ es)) := by
  refine ⟨fun e he x ms ms' a b => ?_, ?_⟩
  · obtain ⟨c, hc, q⟩ := List.mem_filterMap.1 he
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 q
    have := h c hc _ (lookup_sigs c hc) x ms ms' a b
    rw [idOf, hy] at this
    exact this.1
  have key : ∀ {k xs ys}, seen M F (prims s ++ es) k xs ys → (sigs.lookup k).isSome = true → Prims L (only k xs ys) := by
    rintro k _ _ ⟨i, g, hi, x, ms, ms', a, b, rfl, rfl⟩ hk
    obtain ⟨g', hg⟩ := Option.isSome_iff_exists.1 hk
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hs _ (mem_of_lookup' hg))
    have m : (y.1, k, g') ∈ prims s := List.mem_filterMap.2 ⟨_, mem_of_lookup' hg, by simp [hy]⟩
    obtain ⟨rfl, -, rfl⟩ : i = y.1 ∧ k = k ∧ g = g' := by
      simpa using eq_of_nodup hn (mem_of_lookup hi) (List.mem_append_left _ m) rfl
    have := h _ (mem_of_lookup' hg) _ hg x ms ms' a b
    rw [idOf, hy] at this
    exact this.2
  constructor <;> intros <;> rename seen _ _ _ _ _ _ => h <;> have := key h rfl <;> cases this <;>
    solve_by_elim [And.intro rfl (And.intro rfl rfl)]

/-! ## Lists of words -/

theorem word_sub {x : List W} {o k j : ℕ} (h : j < k) : word (sub x o k) j = word x (o + j) := seg_getD h

theorem sub_sub {x : List W} {a m o k : ℕ} (h : o + k ≤ m) : sub (sub x a m) o k = sub x (a + o) k :=
  seg_congr fun j hj => (word_sub (by omega)).trans (by rw [Nat.add_assoc]; rfl)

theorem sub_left {a y : List W} {k : ℕ} (h : a.length = k) : sub (a ++ y) 0 k = a := by
  have := sub_append [] (a ++ y) k (by simp [h])
  simpa [h] using this

theorem sub_self {a : List W} {k : ℕ} (h : a.length = k) : sub a 0 k = a := by simpa using sub_left (y := []) h

theorem word_right {a y : List W} {k : ℕ} (h : a.length = k) : word (a ++ y) k = word y 0 := by
  simp [word, ← h, List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem sub_right {a y : List W} {k m : ℕ} (h : a.length = k) : sub (a ++ y) k m = sub y 0 m :=
  seg_congr fun j _ => by simp [← h, List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem isBytes_sub {x : List W} {k : ℕ} (h : IsBytes (sub x 0 k)) (o l : ℕ) (hl : o + l ≤ k) : IsBytes (sub x o l) :=
  h.part o l (by omega)

theorem val_zeros (r n : ℕ) : val r (List.replicate n 0) = 0 := by
  induction n <;> simp_all [List.replicate, val]

theorem val_parity (l : List W) : val 64 l % 2 = (word l 0).toNat % 2 := by
  cases l <;> simp [val, word]; omega

theorem isMask {w : W} : w = 0 ∨ w = .allOnes 64 ↔ ∃ c, w = mask c :=
  ⟨fun h => h.elim (⟨false, ·⟩) (⟨true, ·⟩), fun ⟨c, h⟩ => by cases c <;> simp [h, mask]⟩

theorem mask_view (c : Bool) : (mask c == .allOnes 64) = c := by cases c <;> decide

abbrev octets (l : List W) : Bytes := l.map (·.setWidth 8)

theorem words_octets : ∀ {l : List W}, IsBytes l → words (octets l) = l
  | [], _ => rfl
  | a :: _, h => List.cons_eq_cons.2 ⟨BitVec.eq_of_toNat_eq (by have := h.1; simp; omega), words_octets h.2⟩

theorem octets_words (b : Bytes) : octets (words b) = b := by simp [words, Function.comp_def]

theorem isBytes_words : ∀ b : Bytes, IsBytes (words b)
  | [] => trivial
  | a :: r => ⟨by have := a.isLt; simp; omega, isBytes_words r⟩

theorem OS2IP_append (a b : Bytes) : OS2IP (a ++ b) = OS2IP a * 256 ^ b.length + OS2IP b := by
  induction a with
  | nil => simp [OS2IP, natOfBytesBE, natOfBytesLE]
  | cons x a ih => simp only [List.cons_append, Rfc8017.OS2IP_cons, ih, List.length_append]; ring

/-- The number of the bytes from `o` on. -/
abbrev number (x : List W) (o k : ℕ) : ℕ := OS2IP (octets (sub x o k))

theorem number_lt (x : List W) (o k : ℕ) : number x o k < 256 ^ k := by
  simpa using Rfc8017.OS2IP_lt (octets (sub x o k))

theorem number_add (x : List W) (o k l : ℕ) : number x o (k + l) = number x o k * 256 ^ l + number x (o + k) l := by
  simp only [number, sub, seg_append, List.map_append, OS2IP_append, List.length_map, length_seg]

theorem _root_.HashToGroup.Code.IsNum.lt {w : List W} {v : GF p} (h : IsNum w v) : val 64 w < p := h ▸ v.val_lt
theorem _root_.HashToGroup.Code.IsNum.num {w : List W} {v : GF p} (h : IsNum w v) : num p w = v :=
  GF.ext (by rw [Code.num, GF.val_ofNat, h, Nat.mod_eq_of_lt v.val_lt])
theorem _root_.HashToGroup.Code.IsNum.cut {w : List W} {v : GF p} (h : IsNum w v) : GF.ofNat p (val 64 w % 2 ^ Sec1.clog2 p) = v := by
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h.lt (Sec1.le_two_pow_clog2 p))]; exact h.num

/-- Congruent numbers stand for one element. -/
theorem ofNat_eq {a b : ℕ} (h : (p : ℤ) ∣ (a : ℤ) - (b : ℤ)) : GF.ofNat p a = GF.ofNat p b :=
  GF.ext (by rw [GF.val_ofNat, GF.val_ofNat]; exact (Nat.modEq_iff_dvd.2 h).symm)
theorem ofNat_add (a b : ℕ) : GF.ofNat p (a + b) = GF.ofNat p a + GF.ofNat p b := GF.toZMod_injective (by simp [GF.toZMod_add])
theorem ofNat_mul (a b : ℕ) : GF.ofNat p (a * b) = GF.ofNat p a * GF.ofNat p b := GF.toZMod_injective (by simp [GF.toZMod_mul])

/-! ## The text -/

abbrev pick (c a b : W) : W := Op.eval (.tern 202) c a b

/-- The operations, by their numbers `s`, in terms of the open routines. -/
structure Text (B : Build) (F : Calls) (op : Key → List W → List W) (n : ℕ) (canon : List W → List W) : Prop where
  mask_not : ∀ x, op .mask_not x = [word x 0 ^^^ .allOnes 64]
  mask_and : ∀ x, op .mask_and x = [word x 0 &&& word x 1]
  mask_or : ∀ x, op .mask_or x = [word x 0 ||| word x 1]
  mask_xor : ∀ x, op .mask_xor x = [word x 0 ^^^ word x 1]
  mask_select : ∀ x, op .mask_select x = [pick (word x 2) (word x 1) (word x 0)]
  mul : ∀ x, op .fe_mul x = sub (B.lib F "fe_mul" (sub x 0 n ++ sub x n n)) 0 n
  sqr : ∀ x, op .fe_sqr x = sub (B.lib F "fe_sqr" (sub x 0 n)) 0 n
  sqrn : ∀ x, op .fe_sqrn x = sub (B.own F "run_sqr" (sub x 0 n ++ [word x n])) 0 n
  add : ∀ x, op .fe_add x = sub (B.lib F "fe_add" (sub x 0 n ++ sub x n n)) 0 n
  diff : ∀ x, op .fe_sub x = sub (B.lib F "fe_sub" (sub x 0 n ++ sub x n n)) 0 n
  neg : ∀ x, op .fe_neg x = sub (B.lib F "fe_sub" (.replicate n 0 ++ sub x 0 n)) 0 n
  cmov : ∀ x, op .fe_cmov x = .zipWith (pick (word x (n + n))) (sub x n n) (sub x 0 n)
  is_zero : ∀ x, op .fe_is_zero x = [word (B.lib F "fe_is_zero" (sub x 0 n)) 0]
  is_odd : ∀ x, op .fe_is_odd x = [0 - (word (canon (sub x 0 n)) 0 &&& 1)]
  is_square : ∀ x, op .fe_is_square x = [word (B.own F "is_square" (canon (sub x 0 n))) 0]
  is_square2 : ∀ x, op .fe_is_square2 x = sub (B.own F "is_square2" (canon (sub x 0 n) ++ canon (sub x n n))) 0 2
  inv : ∀ x, op .fe_inv x = sub (B.lib F "fe_from_words" (sub (B.own F "invert_is_square" (canon (sub x 0 n))) 0 n)) 0 n
  inv_is_square : ∀ x, op .fe_inv_is_square x =
    sub (B.lib F "fe_from_words" (sub (B.own F "invert_is_square" (canon (sub x 0 n))) 0 n)) 0 n ++
      [word (B.own F "invert_is_square" (canon (sub x 0 n))) n]
  top_bit : ∀ x, op .top_bit x = [(0 : W) - (catEval (word x) [⟨.n 0, 0, 8⟩] >>> 7)]
  to_bytes : ∀ x, op .fe_to_bytes x = sub (B.lib F "words_to_bytes" (canon (sub x 0 n) ++ [mask true])) 0 B.L
  load2 : ∀ x, op .fe2_load x = sub (B.own F "pair_load" (sub x 0 n ++ sub x n n)) 0 B.pair
  store2 : ∀ x, op .fe2_store x = sub (B.own F "pair_store" (sub x 0 B.pair)) 0 (n + n)
  mul2 : ∀ x, op .fe2_mul x = sub (B.own F "pair_mul" (sub x 0 B.pair ++ sub x B.pair B.pair)) 0 B.pair
  sqrn2 : ∀ x, op .fe2_sqrn x = sub (B.own F "pair_run_sqr" (sub x 0 B.pair ++ [word x B.pair])) 0 B.pair
  put_words : ∀ x, op .put_words x = sub x 0 n

/-- The representative in 64-bit words. -/
def canon (B : Build) (F : Calls) (a : List W) : List W :=
  sub (B.lib F (if B.radix = 64 then "fe_tighten" else "fe_to_words") a) 0 B.n

theorem Implements.at {F : Calls} {t : Table} (I : Implements F t) {i : ℕ} (h : t[i]?.join.isSome = true) (x : List W) :
    F.fn i x = (t[i]?.join.get h).eval F x :=
  (I i _ (Option.join_eq_some_iff.1 (Option.some_get h).symm) x).1

open Lean Elab Tactic Meta in
/-- Reflexivity, left to the kernel. -/
elab "kernel_rfl" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (_, a, _) := t.eq? | throwError "not an equation"
  g.assign (← mkAuxTheorem t (← mkEqRefl a) (zetaDelta := true))

/-- Confirms an equation between a function of the table and an expression. -/
macro "read " I:term : tactic => `(tactic| (intro x; refine (Implements.at $I (by decide +kernel) x).trans ?_; kernel_rfl))

end HashToGroup.Program
