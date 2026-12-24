import MerklePuzzles.Cost.Tactic

/-! # Arithmetic and logic are local -/

noncomputable section
namespace MerklePuzzles.Local
open Words

variable [Scale] [Model] {X Y Z : ℕ → Type} [∀ N, Stored (X N)] [∀ N, Stored (Y N)] [∀ N, Stored (Z N)]
  {u v : ∀ N, X N → ℕ} {c d : ∀ N, X N → Prop} {f g : ∀ N, X N → Y N}

attribute [locality] pair fst snd mod subtype_val fin_val fin_mk le Local.dite

/-! ## Natural numbers -/

@[locality] theorem add (hu : Local u) (hv : Local v) : Local fun N x => u N x + v N x := hu.op .add hv
@[locality] theorem sub (hu : Local u) (hv : Local v) : Local fun N x => u N x - v N x := hu.op .sub hv
@[locality] theorem mul (hu : Local u) (hv : Local v) : Local fun N x => u N x * v N x := hu.op .mul hv
@[locality] theorem div (hu : Local u) (hv : Local v) : Local fun N x => u N x / v N x := hu.op .div hv
@[locality] theorem lt (hu : Local u) (hv : Local v) : Local fun N x => u N x < v N x :=
  (hu.add (param fun _ => 1)).le hv

@[locality] protected theorem min (hu : Local u) (hv : Local v) : Local fun N x => min (u N x) (v N x) :=
  (hu.sub (hu.sub hv)).of_eq fun _ _ => by omega

@[locality] protected theorem max (hu : Local u) (hv : Local v) : Local fun N x => max (u N x) (v N x) :=
  (hv.add (hu.sub hv)).of_eq fun _ _ => by omega

@[locality] theorem unit : Local fun N (_ : X N) => () := (param fun _ => 0).recode fun _ _ => rfl

@[locality] theorem subtype_mk {p : ∀ N, Y N → Prop} {mem : ∀ N x, p N (f N x)} (h : Local f) :
    Local fun N x => Subtype.mk (f N x) (mem N x) := h.recode fun _ _ => rfl

section
variable {m : ℕ → ℕ} {i j : ∀ N, X N → Fin (m N)}

@[locality] theorem fin_le (hi : Local i) (hj : Local j) : Local fun N x => i N x ≤ j N x := hi.fin_val.le hj.fin_val
@[locality] theorem fin_lt (hi : Local i) (hj : Local j) : Local fun N x => i N x < j N x := hi.fin_val.lt hj.fin_val

@[locality] theorem fin_ofNat [Param m] [∀ N, NeZero (m N)] (hu : Local u) : Local fun N x => Fin.ofNat (m N) (u N x) :=
  (hu.mod (param m)).recode fun _ _ => rfl

@[locality] theorem fin_numeral [Param m] [∀ N, NeZero (m N)] (k : ℕ) :
    Local fun N (_ : X N) => (OfNat.ofNat k : Fin (m N)) := (param fun _ => k).fin_ofNat

end

/-! ## Logic -/

@[locality] protected theorem ite {dec : ∀ N x, Decidable (c N x)} (hc : Local c) (hf : Local f) (hg : Local g) :
    Local fun N x => @ite _ (c N x) (dec N x) (f N x) (g N x) :=
  Local.dite (dec := dec) (f := fun N x _ => f N x) (g := fun N x _ => g N x) hc
    (hf.comp Local.id.subtype_val) (hg.comp Local.id.subtype_val)

theorem of_iff (h : Local c) (iff : ∀ N x, c N x ↔ d N x) : Local d := h.of_eq fun N x => propext (iff N x)

theorem const_prop (p : Prop) : Local fun N (_ : X N) => p :=
  open Classical in (param fun _ => if p then 1 else 0).recode fun _ _ => rfl

@[locality] theorem imp (hc : Local c) (hd : Local d) : Local fun N x => c N x → d N x :=
  (hc.ite (dec := fun _ _ => Classical.propDecidable _) hd (const_prop True)).of_iff fun N x => by
    by_cases c N x <;> simp [*]

@[locality] protected theorem not (hc : Local c) : Local fun N x => ¬ c N x := hc.imp (const_prop False)

@[locality] protected theorem or (hc : Local c) (hd : Local d) : Local fun N x => c N x ∨ d N x :=
  (hc.not.imp hd).of_iff fun _ _ => by tauto

@[locality] protected theorem and (hc : Local c) (hd : Local d) : Local fun N x => c N x ∧ d N x :=
  (hc.imp hd.not).not.of_iff fun _ _ => by tauto

@[locality] theorem iff (hc : Local c) (hd : Local d) : Local fun N x => c N x ↔ d N x :=
  ((hc.imp hd).and (hd.imp hc)).of_iff fun _ _ => iff_iff_implies_and_implies.symm

@[locality] theorem eq (hu : Local u) (hv : Local v) : Local fun N x => u N x = v N x :=
  ((hu.le hv).and (hv.le hu)).of_iff fun _ _ => by omega

omit [∀ N, Stored (Y N)] in
@[locality] theorem ne (h : Local fun N x => f N x = g N x) : Local fun N x => f N x ≠ g N x := h.not

@[locality] protected theorem decide {dec : ∀ N x, Decidable (c N x)} (hc : Local c) :
    Local fun N x => @decide (c N x) (dec N x) :=
  hc.recode fun N x => congrArg single (by by_cases c N x <;> simp [*])

section
variable {b b' : ∀ N, X N → Bool}

@[locality] theorem bool_toNat (h : Local b) : Local fun N x => (b N x).toNat := h.recode fun _ _ => rfl
@[locality] theorem bool_true : Local fun N (_ : X N) => true := (param fun _ => 1).recode fun _ _ => rfl
@[locality] theorem bool_false : Local fun N (_ : X N) => false := (param fun _ => 0).recode fun _ _ => rfl

@[locality] theorem bool_eq (h : Local b) (h' : Local b') : Local fun N x => b N x = b' N x :=
  (h.bool_toNat.eq h'.bool_toNat).of_iff fun N x => by cases b N x <;> cases b' N x <;> simp

@[locality] theorem bool_xor (h : Local b) (h' : Local b') : Local fun N x => b N x ^^ b' N x :=
  ((h.bool_toNat.add h'.bool_toNat).mod (param fun _ => 2)).recode fun N x => by cases b N x <;> cases b' N x <;> rfl

end

/-! ## Residues -/

section
variable {q : ℕ → ℕ} {y z : ∀ N, X N → ZMod (q N)}

@[locality] theorem zmod_val (h : Local z) : Local fun N x => (z N x).val := h.recode fun _ _ => rfl

variable [Param q]

@[locality] theorem zmod_cast (hu : Local u) : Local fun N x => (u N x : ZMod (q N)) :=
  (hu.mod (param q)).recode fun _ _ => congrArg single (ZMod.val_natCast ..).symm

@[locality] theorem zmod_zero : Local fun N (_ : X N) => (0 : ZMod (q N)) :=
  (zmod_cast (param fun _ => 0)).of_eq fun _ _ => Nat.cast_zero

@[locality] theorem zmod_one : Local fun N (_ : X N) => (1 : ZMod (q N)) :=
  (zmod_cast (param fun _ => 1)).of_eq fun _ _ => Nat.cast_one

variable [∀ N, NeZero (q N)]

@[locality] theorem zmod_add (hy : Local y) (hz : Local z) : Local fun N x => y N x + z N x :=
  (zmod_cast (hy.zmod_val.add hz.zmod_val)).of_eq fun _ _ => by simp only [Nat.cast_add, ZMod.natCast_zmod_val]

@[locality] theorem zmod_mul (hy : Local y) (hz : Local z) : Local fun N x => y N x * z N x :=
  (zmod_cast (hy.zmod_val.mul hz.zmod_val)).of_eq fun _ _ => by simp only [Nat.cast_mul, ZMod.natCast_zmod_val]

@[locality] theorem zmod_neg (hz : Local z) : Local fun N x => -z N x :=
  (zmod_cast ((param q).sub hz.zmod_val)).of_eq fun _ _ => by
    rw [Nat.cast_sub (ZMod.val_lt _).le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]

@[locality] theorem zmod_sub (hy : Local y) (hz : Local z) : Local fun N x => y N x - z N x :=
  (hy.zmod_add hz.zmod_neg).of_eq fun _ _ => (sub_eq_add_neg ..).symm

@[locality] theorem zmod_smul (hy : Local y) (hz : Local z) : Local fun N x => y N x • z N x := hy.zmod_mul hz

end

/-! ## Integers -/

section
variable {y z : ∀ N, X N → ℤ}

theorem int_parts (h : Local z) : Local fun N x => ((z N x).toNat, (-z N x).toNat) := h.recode fun _ _ => rfl

theorem int_difference (hu : Local u) (hv : Local v) (eq : ∀ N x, (u N x : ℤ) - v N x = z N x) : Local z :=
  ((hu.sub hv).pair (hv.sub hu)).recode fun N x =>
    congrArg (word : ℕ × ℕ → Words) (by have := eq N x; exact Prod.ext (by dsimp only; omega) (by dsimp only; omega))

@[locality] theorem int_toNat (h : Local z) : Local fun N x => (z N x).toNat := h.int_parts.fst

@[locality] theorem int_cast (hu : Local u) : Local fun N x => (u N x : ℤ) :=
  int_difference hu (param fun _ => 0) fun _ _ => by omega

@[locality] theorem int_numeral (k : ℕ) : Local fun N (_ : X N) => (OfNat.ofNat k : ℤ) := (param fun _ => k).int_cast

@[locality] theorem int_neg (h : Local z) : Local fun N x => -z N x :=
  int_difference h.int_parts.snd h.int_toNat fun _ _ => by dsimp only; omega

@[locality] theorem int_add (hy : Local y) (hz : Local z) : Local fun N x => y N x + z N x :=
  int_difference (hy.int_toNat.add hz.int_toNat) (hy.int_neg.int_toNat.add hz.int_neg.int_toNat) fun _ _ => by omega

@[locality] theorem int_sub (hy : Local y) (hz : Local z) : Local fun N x => y N x - z N x := hy.int_add hz.int_neg

@[locality] theorem int_le (hy : Local y) (hz : Local z) : Local fun N x => y N x ≤ z N x :=
  ((hy.int_sub hz).int_toNat.eq (param fun _ => 0)).of_iff fun _ _ => by omega

@[locality] theorem int_lt (hy : Local y) (hz : Local z) : Local fun N x => y N x < z N x :=
  (hz.int_le hy).not.of_iff fun _ _ => not_le

@[locality] theorem int_eq (hy : Local y) (hz : Local z) : Local fun N x => y N x = z N x :=
  ((hy.int_le hz).and (hz.int_le hy)).of_iff fun _ _ => by omega

@[locality] theorem int_abs (h : Local z) : Local fun N x => |z N x| :=
  (h.int_toNat.add h.int_neg.int_toNat).int_cast.of_eq fun N x => by rcases abs_cases (z N x) with h | h <;> omega

@[locality] theorem bounded_mk {W : ℕ → ℕ} {le : ∀ N x, |z N x| ≤ W N} (h : Local z) :
    Local fun N x => (⟨z N x, le N x⟩ : {y : ℤ // |y| ≤ W N}) := h.recode fun _ _ => rfl

end

/-! ## Optional values -/

section
variable {o : ∀ N, X N → Option (Y N)}

@[locality] protected theorem some (h : Local f) : Local fun N x => some (f N x) :=
  (bool_true.pair h).recode fun _ _ => rfl

@[locality] protected theorem none : Local fun N (_ : X N) => (none : Option (Y N)) :=
  (bool_false.pair unit).recode fun _ _ => rfl

/-- An array is its own layout. -/
local instance raw : Stored Words := ⟨id⟩

private theorem option_parts (h : Local o) : Local fun N x => ((o N x).isSome, (o N x).elim (single 0) word) :=
  h.recode fun _ _ => rfl

@[locality] theorem isSome (h : Local o) : Local fun N x => (o N x).isSome := (option_parts h).fst

@[locality] protected theorem get {present : ∀ N x, (o N x).isSome} (h : Local o) :
    Local fun N x => (o N x).get (present N x) :=
  (option_parts h).snd.recode fun N x => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (present N x)
    simp only [hy]; rfl

@[locality] protected theorem elim {z : ∀ N, X N → Z N} {k : ∀ N, X N → Y N → Z N} (h : Local o) (hz : Local z)
    (hk : Local fun N (p : X N × Y N) => k N p.1 p.2) : Local fun N x => (o N x).elim (z N x) (k N x) :=
  have x : Local fun N (x : {x // (o N x).isSome = true}) => x.val := Local.id.subtype_val
  (Local.dite (dec := fun _ _ => inferInstance) (f := fun N x present => k N x ((o N x).get present))
    (g := fun N x _ => z N x) (h.isSome.bool_eq bool_true)
    (hk.comp (x.pair ((h.comp x).get (present := fun _ x => x.2)))) (hz.comp Local.id.subtype_val)).of_eq
    fun N x => by cases o N x <;> simp

@[locality] theorem getD (h : Local o) (hf : Local f) : Local fun N x => (o N x).getD (f N x) :=
  (h.elim (k := fun _ _ y => y) hf Local.id.snd).of_eq fun N x => by cases o N x <;> rfl

@[locality] theorem option_bind {k : ∀ N, X N → Y N → Option (Z N)} (h : Local o)
    (hk : Local fun N (p : X N × Y N) => k N p.1 p.2) : Local fun N x => (o N x).bind (k N x) :=
  (h.elim Local.none hk).of_eq fun N x => by cases o N x <;> rfl

@[locality] theorem option_map {k : ∀ N, X N → Y N → Z N} (h : Local o)
    (hk : Local fun N (p : X N × Y N) => k N p.1 p.2) : Local fun N x => (o N x).map (k N x) :=
  (h.option_bind (k := fun N x y => some (k N x y)) hk.some).of_eq fun N x => by cases o N x <;> rfl

end

end MerklePuzzles.Local
