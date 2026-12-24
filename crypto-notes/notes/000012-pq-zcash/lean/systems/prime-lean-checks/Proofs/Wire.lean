import Proofs.Ids
import HostPrograms.Serialiser
/-! The wire, writer's side; parse reads back what enc wrote. -/
set_option linter.deprecated false
namespace PrimeDesign.Wire
variable {α β : Type}
def Reads (f : Rd α) (s : Str) (a : α) : Prop := ∀ t, f (s ++ t) = some (a, t)
theorem Reads.bind {f : Rd α} {g : α → Rd β} {s s' : Str} {a : α} {b : β} (h1 : Reads f s a) (h2 : Reads (g a) s' b) : Reads (f >>= g) (s ++ s') b := fun t => by
  show (f (s ++ s' ++ t)).bind _ = _
  rw [List.append_assoc, h1]; exact h2 t
theorem reads_pure {a : α} : Reads (pure a) [] a := fun _ => rfl
theorem Reads.last {f : Rd α} {g : α → β} {s : Str} {a : α} (h1 : Reads f s a) : Reads (f >>= fun x => pure (g x)) s (g a) := by
  simpa using h1.bind (g := fun x => pure (g x)) reads_pure
theorem Reads.map {f : Rd α} {g : α → β} {s : Str} {a : α} (h1 : Reads f s a) : Reads (g <$> f) s (g a) := fun t => by
  show (f (s ++ t)).bind _ = _
  rw [h1]; rfl
theorem r_bytes {s : Str} {n : Nat} (h1 : s.length = n) : Reads (bytes n) s s := fun t => by subst h1; simp [bytes]
@[simp] theorem le_len : ∀ k n, (le k n).length = k | 0, _ => rfl | k + 1, n => by simp [le, le_len k]
theorem val_le : ∀ k n, n < 256 ^ k → val (le k n) = n
  | 0, n, h => by simp at h; subst h; rfl
  | k + 1, n, h => by
    have : val (le (k + 1) n) = (UInt8.ofNat (n % 256)).toNat + 256 * val (le k (n / 256)) := rfl
    rw [this, val_le k _ (by rw [Nat.pow_succ] at h; omega), UInt8.toNat_ofNat']; omega
theorem r_nat {k n : Nat} (h1 : n < 256 ^ k) : Reads (nat k) (le k n) n := by
  have := (r_bytes (le_len k n)).map (g := val); rwa [val_le k n h1] at this
@[simp] theorem be_len (w : W) : (be w).length = 32 := by simp [be]
theorem r_word (w : W) : Reads word (be w) w := by
  have := (r_bytes (be_len w)).map (g := fun s : Str => num (val s.reverse))
  rwa [show num (val (be w).reverse) = w by rw [be, List.reverse_reverse, val_le _ _ w.isLt]; simp [num]] at this
theorem r_size {n : Nat} (h1 : n < 2 ^ 32) : Reads size (compact n) n := by
  unfold compact size; split
  · rename_i h
    have := (r_nat (k := 1) (n := n) (by omega)).bind (g := fun b => nat (if b < 253 then 0 else if b = 253 then 2 else 4) >>= fun n =>
      if b < 253 then pure b else if b = 253 ∧ 253 ≤ n ∨ b = 254 ∧ 65536 ≤ n then pure n else failure) (s' := []) (b := n)
      (by simp only [h, ite_true]; exact (r_nat (k := 0) (n := 0) (by decide)).last (g := fun _ => n))
    simpa using this
  · split
    · refine (r_nat (by decide)).bind ?_
      have := (r_nat (k := 2) (n := n) (by omega)).bind (g := fun n => if 253 < 253 then pure 253 else
        if 253 = 253 ∧ 253 ≤ n ∨ 253 = 254 ∧ 65536 ≤ n then pure n else failure) (s' := []) (b := n)
        (by rw [if_neg (by decide), if_pos (.inl ⟨rfl, by omega⟩)]; exact reads_pure)
      rw [List.append_nil] at this; exact this
    · refine (r_nat (by decide)).bind ?_
      have := (r_nat (k := 4) (n := n) (by omega)).bind (g := fun n => if 254 < 253 then pure 254 else
        if 254 = 253 ∧ 253 ≤ n ∨ 254 = 254 ∧ 65536 ≤ n then pure n else failure) (s' := []) (b := n)
        (by rw [if_neg (by decide), if_pos (.inr ⟨rfl, by omega⟩)]; exact reads_pure)
      rw [List.append_nil] at this; exact this
theorem r_blob {s : Str} (h1 : s.length < 2 ^ 32) : Reads blob (blobE s) s := (r_size h1).bind (r_bytes rfl)
theorem r_many {f : Rd α} {e : α → Str} : ∀ {l : List α}, (∀ a ∈ l, Reads f (e a) a) → Reads (many f l.length) (l.flatMap e) l
  | [], _ => reads_pure
  | a :: _, h => (h a List.mem_cons_self).bind (r_many fun b hb => h b (List.mem_cons_of_mem _ hb)).last
theorem r_list {f : Rd α} {e : α → Str} {l : List α} (h1 : l.length < 2 ^ 32) (h2 : ∀ a ∈ l, Reads f (e a) a) : Reads (size >>= many f) (listE e l) l :=
  (r_size h1).bind (r_many h2)
/-- What the encoder asks of a transaction. -/
structure Fits (t : Tx) : Prop where
  on : t.body.eff.on = false → t = ⟨⟨{ t.body.eff with vb := 0, rks := [], fcw := 0, memo := [] }, [], 0, 0⟩, t.sigs, none⟩
  sigs : t.sigs.length = t.body.eff.ins.length
  pairs : t.body.pairs.length = t.body.eff.rks.length
  vb : t.body.eff.vb.natAbs ≤ MAX
  fee : t.body.fee ≤ MAX
  ins : ∀ i ∈ t.body.eff.ins, i.amt ≤ MAX ∧ i.alg < 256
  outs : ∀ o ∈ t.body.eff.outs, o.2 ≤ MAX
  exp : t.body.eff.exp < 2 ^ 32
  len : (encTx t).length < 2 ^ 32
theorem mem_len {f : α → Str} {l : List α} {a : α} (h1 : a ∈ l) : (f a).length ≤ (l.flatMap f).length := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h1
  simp only [List.flatMap_append, List.flatMap_cons, List.length_append]; omega
theorem flat_ge {f : α → Str} (h1 : ∀ a, 1 ≤ (f a).length) : ∀ l : List α, l.length ≤ (l.flatMap f).length
  | [] => Nat.le_refl _
  | a :: l => by have := h1 a; have := flat_ge h1 l; simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
theorem r_tx {t : Tx} (F : Fits t) : Reads readTx (encTx t) t := by
  obtain ⟨⟨⟨ins, outs, rest, exp, on, vb, rks, fcw, memo⟩, pairs, fee, chg⟩, sigs, st⟩ := t
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f9, f8⟩ := F
  simp only at f1 f2 f3 f4 f5 f6 f7 f9
  have mx : MAX < 2 ^ 63 := by decide
  have l1 := flat_ge (f := inE) (fun a => by simp only [inE, List.length_append, be_len]; omega) (ins.zip sigs)
  have l2 := flat_ge (f := outE) (fun a => by simp only [outE, List.length_append, be_len]; omega) outs
  have l3 := fun l => flat_ge (f := be) (fun a => by simp) l
  have l4 := l3 rks
  simp only [encTx, listE, blobE, List.length_append] at f8
  unfold encTx; dsimp only
  refine (r_list (by omega) fun a ha => ?_).bind ((r_list (by omega) fun a ha => ?_).bind ((r_blob (by omega)).bind
    ((r_nat (by omega)).bind ?_)))
  · have := mem_len (f := inE) ha
    have g := f6 a.1 (List.of_mem_zip ha).1
    simp only [inE, blobE, List.length_append] at this
    exact (r_word _).bind ((r_nat (by omega)).bind ((r_nat (by omega)).bind ((r_blob (by omega)).bind (r_blob (by omega)).last)))
  · have := f7 a ha; exact (r_word _).bind (r_nat (by omega)).last
  rw [List.map_fst_zip (by omega), List.map_snd_zip (by omega)]
  cases on
  · cases f1 rfl
    exact List.append_nil _ ▸ (r_nat (k := 1) (n := 0) (by decide)).bind reads_pure
  simp only [ite_true, List.length_append] at f8 ⊢
  refine (r_nat (by split <;> decide)).bind ?_
  rw [if_neg (by split <;> decide)]
  refine (r_nat (by omega)).bind ((r_list (by omega) fun a _ => r_word a).bind ((r_word _).bind ((r_blob (by omega)).bind
    (Reads.bind (a := pairs) (f3 ▸ r_many fun a _ => (r_word _).bind (r_word _).last) ((r_nat (by omega)).bind ((r_word _).bind ?_))))))
  have e : Int.bmod ((vb % 2 ^ 64).toNat : Int) (2 ^ 64) = vb := by simp only [Int.bmod]; split <;> omega
  simp only [e]
  cases st with
  | none => exact reads_pure
  | some s =>
    have := l3 s.guests
    simp only [trE, listE, blobE, List.length_append] at f8
    exact (r_word _).bind ((r_word _).bind ((r_list (by omega) fun a _ => r_word a).bind (r_blob (by omega)).last))
theorem parse_enc {l : List Tx} (h1 : l.length < 2 ^ 32) (h2 : ∀ t ∈ l, Fits t) : parse (enc l) = some l := by
  have := r_list h1 (fun t ht => r_tx (h2 t ht)) []
  rw [List.append_nil] at this
  rw [parse, enc, this]
theorem compact_len (n : Nat) : (compact n).length ≤ 5 := by unfold compact; split; simp; split <;> simp
theorem flat_const {f : α → Str} {k : Nat} (h1 : ∀ a, (f a).length = k) : ∀ l : List α, (l.flatMap f).length = k * l.length
  | [] => rfl
  | a :: l => by simp only [List.flatMap_cons, List.length_append, List.length_cons, h1, flat_const h1 l, Nat.mul_succ]; omega
theorem ins_len : ∀ (l : List TIn) (g : List Str), ((l.zip g).flatMap inE).length ≤ 51 * l.length + (l.flatMap TIn.key).length + g.flatten.length
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: l, b :: g => by
    have := ins_len l g; have := compact_len a.key.length; have := compact_len b.length
    simp only [List.zip_cons_cons, List.flatMap_cons, List.flatten_cons, List.length_append, List.length_cons, inE, blobE, be_len, le_len]; omega
theorem app_le {s t : Str} {a b : Nat} (h1 : s.length ≤ a) (h2 : t.length ≤ b) : (s ++ t).length ≤ a + b := List.length_append ▸ Nat.add_le_add h1 h2
theorem blob_len (s : Str) : (blobE s).length ≤ 5 + s.length := app_le (compact_len _) (Nat.le_refl _)
theorem list_le {f : α → Str} {l : List α} {n : Nat} (h1 : (l.flatMap f).length ≤ n) : (listE f l).length ≤ 5 + n := app_le (compact_len _) h1
theorem ite_le {p : Prop} [Decidable p] {s t : Str} {a : Nat} (h1 : s.length ≤ 1 + a) (h2 : t.length = 1) : (if p then s else t).length ≤ 1 + a := by split <;> omega
theorem tr_len {a n : W} {guests : List W} {pf : Str} : (trE (some ⟨a, n, guests, pf⟩)).length ≤ 74 + 32 * guests.length + pf.length := by
  refine Nat.le_trans (app_le (Nat.le_of_eq (be_len _)) (app_le (Nat.le_of_eq (be_len _)) (app_le (list_le (Nat.le_of_eq (flat_const be_len _))) (blob_len _)))) ?_
  dsimp only; omega
/-- The size of a transaction. -/
theorem tx_len {b : Body} {sg : List Str} {st : Option StampPart} (hp : b.pairs.length = b.eff.rks.length) : (encTx ⟨b, sg, st⟩).length ≤
    (b.eff.rest ++ b.eff.memo ++ b.eff.ins.flatMap TIn.key ++ sg.flatten).length + 96 * (b.eff.rks.length + b.eff.ins.length + b.eff.outs.length) + (trE st).length + 125 := by
  have be := fun w => Nat.le_of_eq (be_len w)
  have le := fun k n => Nat.le_of_eq (le_len k n)
  refine Nat.le_trans (app_le (list_le (ins_len _ _)) (app_le (list_le (Nat.le_of_eq (flat_const (k := 40) (fun a => by simp [outE]) _))) (app_le (blob_len _)
    (app_le (le _ _) (ite_le (app_le (le _ _) (app_le (le _ _) (app_le (list_le (Nat.le_of_eq (flat_const be_len _))) (app_le (be _) (app_le (blob_len _)
    (app_le (Nat.le_of_eq (flat_const (k := 64) (fun a => by simp [pairE]) _)) (app_le (le _ _) (app_le (be _) (Nat.le_refl _))))))))) (le_len _ _)))))) ?_
  simp only [List.length_append]; omega
theorem enc_len {b : Body} {sg : List Str} {a n : W} {pf : Str} (hp : b.pairs.length = b.eff.rks.length) : (encTx ⟨b, sg, some ⟨a, n, [], pf⟩⟩).length ≤
    (b.eff.rest ++ b.eff.memo ++ b.eff.ins.flatMap TIn.key ++ sg.flatten).length + 96 * (b.eff.rks.length + b.eff.ins.length + b.eff.outs.length) + pf.length + 199 := by
  have := tx_len (sg := sg) (st := some ⟨a, n, [], pf⟩) hp; have := tr_len (a := a) (n := n) (guests := []) (pf := pf); simp only [List.length_nil] at this; omega
theorem ser_len (t : Tx) : (ser t).length ≤ 5 + (encTx t).length := list_le (by simp)
/-- f eats at least g bytes. -/
def Eats (f : Rd α) (g : α → Nat) : Prop := ∀ s a t, f s = some (a, t) → t.length + g a ≤ s.length
theorem Eats.take {f : Rd α} {k : α → Rd β} {g1 : α → Nat} {g : β → Nat} (h1 : Eats f g1) (h2 : ∀ a, Eats (k a) fun b => g b - g1 a) : Eats (f >>= k) g :=
  fun s b t h => by
    obtain ⟨⟨a, u⟩, h3, h4⟩ := Option.bind_eq_some_iff.mp (show (f s).bind _ = _ from h)
    have := h1 _ _ _ h3; have := h2 a u b t h4; simp only at *; omega
theorem Eats.zero {f : Rd α} {g : α → Nat} (h1 : Eats f g) : Eats f fun _ => 0 := fun s a t h => Nat.le_trans (Nat.le_add_right _ _) (h1 s a t h)
theorem Eats.skip {f : Rd α} {k : α → Rd β} {g1 : α → Nat} {g : β → Nat} (h1 : Eats f g1) (h2 : ∀ a, Eats (k a) g) : Eats (f >>= k) g := h1.zero.take h2
theorem e_pure {a : α} {g : α → Nat} (h1 : g a = 0) : Eats (pure a) g := fun s b t h => by cases h; omega
theorem e_fail {g : α → Nat} : Eats (failure : Rd α) g := fun s b t h => by cases h
theorem e_ite {p : Prop} [Decidable p] {x y : Rd α} {g : α → Nat} (h1 : Eats x g) (h2 : Eats y g) : Eats (if p then x else y) g := by split <;> assumption
theorem e_bytes (n : Nat) : Eats (bytes n) fun _ => n := fun s a t h => by
  simp only [bytes] at h; split at h
  · cases h; simp only [List.length_take, List.length_drop] at *; omega
  · cases h
theorem Eats.map {f : Rd α} {k : α → β} {n : Nat} (h1 : Eats f fun _ => n) : Eats (k <$> f) fun _ => n :=
  h1.take (k := fun a => pure (k a)) fun _ => e_pure (Nat.sub_self _)
theorem e_nat (n : Nat) : Eats (nat n) fun _ => n := (e_bytes n).map
theorem e_word : Eats word fun _ => 32 := (e_bytes 32).map
theorem e_size : Eats size fun _ => 0 := (e_nat 1).skip fun _ => (e_nat _).skip fun _ => e_ite (e_pure rfl) (e_ite (e_pure rfl) e_fail)
theorem e_blob : Eats blob fun _ => 0 := e_size.skip fun n => (e_bytes n).zero
theorem e_many {f : Rd α} {g : α → Nat} (h1 : Eats f g) : ∀ n, Eats (many f n) fun l => (l.map g).sum
  | 0 => e_pure rfl
  | n + 1 => h1.take fun _ => (e_many h1 n).take fun _ => e_pure (by simp)
theorem e_list {f : Rd α} {g : α → Nat} (h1 : Eats f g) : Eats (size >>= many f) fun l => (l.map g).sum := e_size.skip (e_many h1)
theorem words_len : ∀ l : List (W × W), 2 * (l.flatMap fun p => [p.1, p.2]).length ≤ (l.map fun _ => 32).sum
  | [] => Nat.le_refl _
  | _ :: l => by have := words_len l; simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, List.map_cons, List.sum_cons]; omega
theorem e_tx : Eats readTx fun t => t.body.words.length + t.body.words.length := by
  refine (e_list (g := fun _ => 0) (e_word.skip fun _ => (e_nat _).skip fun _ => (e_nat _).skip fun _ => e_blob.skip fun _ => e_blob.skip fun _ => e_pure rfl)).skip
    fun _ => (e_list (g := fun _ => 0) (e_word.skip fun _ => (e_nat _).skip fun _ => e_pure rfl)).skip fun _ => e_blob.skip fun _ => (e_nat 4).take fun _ => (e_nat 1).skip fun _ =>
    e_ite (e_pure rfl) ((e_nat _).skip fun _ => (e_list e_word).skip fun _ => e_word.skip fun _ => e_blob.skip fun _ =>
    (e_many (g := fun _ => 32) (e_word.take fun _ => e_word.skip fun _ => e_pure rfl) _).take fun l => (e_nat _).skip fun _ => e_word.skip fun _ =>
    e_ite (e_pure ?_) (e_ite (e_word.skip fun _ => e_word.skip fun _ => (e_list e_word).skip fun _ => e_blob.skip fun _ => e_pure ?_) e_fail))
  all_goals have := words_len l; simp only [Body.words, List.length_cons]; omega
theorem parse_len {s : Str} {l : List Tx} (h1 : parse s = some l) : (l.map fun t => t.body.words.length + t.body.words.length).sum ≤ s.length := by
  unfold parse at h1; split at h1
  · cases h1; exact Nat.le_trans (Nat.le_add_left _ _) (e_list e_tx _ _ _ ‹_›)
  · cases h1
end PrimeDesign.Wire
