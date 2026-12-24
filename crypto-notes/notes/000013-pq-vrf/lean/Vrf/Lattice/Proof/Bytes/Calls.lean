import Vrf.Lattice.Proof.Bytes.Hash
import Vrf.Lattice.Statement.Unique
import Common.Tools.Calls
/-! # The calls of the algorithms: no draws, and counts in total and by class -/
noncomputable section
namespace Vrf.Lattice
open Classical Common

section Pays
variable {Q α β : Type} {R : Q → Type} {S : Q → Prop} {w : Q → ℕ}
/-- The program draws nothing, each call meets `S`, and the weights `w` of the calls on a path sum to at most `n`. -/
def Pays (S : Q → Prop) (w : Q → ℕ) : Prog Q R α → ℕ → Prop
  | .ret _, _ => True
  | .draw .., _ => False
  | .ask x k, n => S x ∧ w x ≤ n ∧ ∀ r, Pays S w (k r) (n - w x)
/-- The call meets `S` and weighs at most `m`. -/
def Fee (S : Q → Prop) (w : Q → ℕ) (x : Q) (m : ℕ) : Prop := S x ∧ w x ≤ m
namespace Pays
theorem mono {p : Prog Q R α} {a b : ℕ} (h : Pays S w p a) (l : a ≤ b) : Pays S w p b := by
  induction p generalizing a b with
  | ret => trivial
  | draw => exact h
  | ask x k ih => exact ⟨h.1, h.2.1.trans l, fun r => ih r (h.2.2 r) (by omega)⟩
theorem pure (a : α) (m : ℕ) : Pays S w (Pure.pure a : Prog Q R α) m := trivial
theorem bind {p : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ} (hp : Pays S w p a) (hf : ∀ x, Pays S w (f x) b) :
    Pays S w (p >>= f) (a + b) := by
  induction p generalizing a with
  | ret x => exact (hf x).mono (by omega)
  | draw => exact hp
  | ask x k ih => exact ⟨hp.1, by have := hp.2.1; omega, fun r => (ih r (hp.2.2 r)).mono (by have := hp.2.1; omega)⟩
theorem bind_le {p : Prog Q R α} {f : α → Prog Q R β} {a b c : ℕ} (hp : Pays S w p a) (hf : ∀ x, Pays S w (f x) b)
    (l : a + b ≤ c) : Pays S w (p >>= f) c := (hp.bind hf).mono l
theorem map {p : Prog Q R α} {f : α → β} {a : ℕ} (hp : Pays S w p a) : Pays S w (f <$> p) a :=
  bind (b := 0) (f := fun x => Pure.pure (f x)) hp fun _ => trivial
theorem call {x : Q} {m : ℕ} (h : Fee S w x m) : Pays S w (Common.call x : Prog Q R (R x)) m := ⟨h.1, h.2, fun _ => trivial⟩
theorem each {n a : ℕ} {f : Fin n → Prog Q R α} (hf : ∀ i, Pays S w (f i) a) : Pays S w (Common.each n f) (n * a) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (hf 0).bind_le (fun _ => (ih fun i => hf i.succ).bind (b := 0) fun _ => trivial) (by ring_nf; rfl)
theorem noDraw {p : Prog Q R α} {a : ℕ} (h : Pays S w p a) : NoDraw p := by
  induction p generalizing a with
  | ret => trivial
  | draw => exact h
  | ask x k ih => exact fun r => ih r (h.2.2 r)
theorem calls {o : Q → Bool} {p : Prog Q R α} {a : ℕ} (h : Pays S (fun x => (o x).toNat) p a) : p.Calls o a := by
  induction p generalizing a with
  | ret => trivial
  | draw => exact h.elim
  | ask x k ih => exact ⟨h.2.1, fun r => ih r (h.2.2 r)⟩
theorem lawCalls {o : Q → Bool} {p : Prog Q R α} {a : ℕ} (h : Pays S (fun x => (o x).toNat) p a) : Law.Calls o p a := h.calls.law
theorem plain {o : Q → Bool} {p : Prog Q R α} {a : ℕ} (h : Pays (o ·) (fun _ => 1) p a) : Law.Plain o p a := by
  induction p generalizing a with
  | ret => trivial
  | draw => exact h
  | ask x k ih => exact ⟨h.1, h.2.1, fun r => ih r (h.2.2 r)⟩
theorem untilBody {P : Params} {f : ℕ → Prog Q R (Verdict P)} {a : ℕ} (hf : ∀ i, Pays S w (f i) a) (l : List ℕ) :
    Pays S w (Lattice.untilBody f l) (l.length * a) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    refine ((hf i).bind (b := l.length * a) fun v => ?_).mono (by rw [List.length_cons]; ring_nf; rfl)
    split_ifs
    exacts [trivial, ih.map]
end Pays
theorem Fee.one {o : Q → Bool} (x : Q) : Fee (fun _ => True) (fun x => (o x).toNat) x 1 := ⟨trivial, Bool.toNat_le _⟩
end Pays

/-! ## Any condition and any weights -/
variable {P : Params} {S : Bytes → Prop} {w : Bytes → ℕ} {m s b h0 h1 h2 h3 : ℕ} {pk : Bytes} {x : Input}
theorem shared_pays (hm : ∀ i : Fin 6, Fee S w (xofIn P 0 [Fin.ofNat 256 (i.val + 1)]) m) : Pays S w (shared P) (6 * m) :=
  Pays.map (Pays.each (f := fun _ => xof P 0 _) fun i => .call (hm i))
theorem expandSeed_pays {seed : Seed} (hm : ∀ i : Fin 6, Fee S w (xofIn P 0 [Fin.ofNat 256 (i.val + 1)]) m)
    (hs : Fee S w (xofIn P 1 (List.ofFn seed)) s) (hb : ∀ d, Fee S w (xofIn P 2 d) b) : Pays S w (expandSeed P seed) (6 * m + s + b) :=
  (Pays.call hs).bind_le (fun _ => (shared_pays hm).bind fun _ => (Pays.call (hb _)).bind (b := 0) fun _ => trivial) (by omega)
theorem out_pays (H2 : ∀ d, Fee S w (hashIn P pk x 2 d) h2) (v : Fin P.m → ℤ) : Pays S w (out P pk x v) h2 := (Pays.call (H2 _)).map
theorem evaluate_pays {k : SecretKey P} (H0 : Fee S w (hashIn P k.pk x 0 []) h0) (H2 : ∀ d, Fee S w (hashIn P k.pk x 2 d) h2) :
    Pays S w (evaluate P k x) (h0 + h2) := (Pays.call H0).bind fun _ => out_pays H2 _
/-- The premises are needed for keys of the right length alone. -/
theorem verify_pays (hm : ∀ i : Fin 6, Fee S w (xofIn P 0 [Fin.ofNat 256 (i.val + 1)]) m)
    (hb : Fee S w (xofIn P 2 (pk.take (P.offset 6))) b) (H : pk.length = P.offset 7 → Fee S w (hashIn P pk x 0 []) h0 ∧
      (∀ d, Fee S w (hashIn P pk x 1 d) h1) ∧ ∀ d, Fee S w (hashIn P pk x 2 d) h2) (proof : Bytes) :
    Pays S w (verify P pk x proof) (6 * m + b + h0 + h1 + h2) := by
  unfold verify
  dsimp only
  split_ifs with ok
  swap; · trivial
  obtain ⟨H0, H1, H2⟩ := H ok.1.1
  refine ((shared_pays hm).bind (b := b + (h0 + (h1 + h2))) fun A => ?_).mono (by omega)
  generalize decode P.tables (Head.read P A pk) (proof.take P.body) = r
  obtain ⟨⟨c, _, z⟩, M⟩ := r
  dsimp only
  split_ifs
  swap; · trivial
  refine (Pays.call hb).bind fun _ => (Pays.call H0).bind fun _ => (Pays.call (H1 _)).bind fun _ => ?_
  split_ifs
  exacts [(out_pays H2 _).map, trivial]
theorem attempt_pays {k : SecretKey P} (H1 : ∀ d, Fee S w (hashIn P k.pk x 1 d) h1) (H3 : ∀ d, Fee S w (hashIn P k.pk x 3 d) h3)
    (rule : Rule) (rnd : Seed) (v : Vec P.n6) (claim : Bytes) (a : ℕ) : Pays S w (attempt rule k x rnd v claim a) (h1 + h3) :=
  (Pays.call (H3 _)).bind_le (fun _ => (Pays.call (H1 _)).bind (b := 0) fun _ => trivial) (by omega)
theorem prove_pays {k : SecretKey P} (H0 : Fee S w (hashIn P k.pk x 0 []) h0) (H1 : ∀ d, Fee S w (hashIn P k.pk x 1 d) h1)
    (H3 : ∀ d, Fee S w (hashIn P k.pk x 3 d) h3) (rule : Rule) (rnd : Seed) :
    Pays S w (prove rule k x rnd) (h0 + 4096 * (h1 + h3)) := by
  unfold prove
  have e : (List.range 4096).length = 4096 := List.length_range
  generalize List.range 4096 = l at e ⊢
  refine (Pays.call H0).bind fun t => ?_
  dsimp only
  split
  · trivial
  · exact e ▸ (Pays.untilBody (attempt_pays H1 H3 rule rnd (inputVec P t) _) l).bind (b := 0) fun _ => trivial
theorem trueDigits_pays (hm : ∀ i : Fin 6, Fee S w (xofIn P 0 [Fin.ofNat 256 (i.val + 1)]) m)
    (hb : Fee S w (xofIn P 2 (pk.take (P.offset 6))) b) (H0 : Fee S w (hashIn P pk x 0 []) h0) :
    Pays S w (trueDigits P pk x) (6 * m + b + h0) :=
  (shared_pays hm).bind_le (fun _ => (Pays.call hb).bind fun _ => (Pays.call H0).bind (b := 0) fun _ => trivial) (by omega)
theorem trueOutput_pays (hm : ∀ i : Fin 6, Fee S w (xofIn P 0 [Fin.ofNat 256 (i.val + 1)]) m)
    (hb : Fee S w (xofIn P 2 (pk.take (P.offset 6))) b)
    (H : pk.length = P.offset 7 → Fee S w (hashIn P pk x 0 []) h0 ∧ ∀ d, Fee S w (hashIn P pk x 2 d) h2) :
    Pays S w (trueOutput P pk x) (6 * m + b + h0 + h2) := by
  unfold trueOutput
  split_ifs with ok
  exacts [(trueDigits_pays hm hb (H ok).1).bind fun _ => (Pays.call ((H ok).2 _)).map.map, trivial]

/-! ## In total: no draw, and at most so many calls -/
section Total
variable (P pk x) (k : SecretKey P) (seed rnd : Seed) (rule : Rule) (proof : Bytes)
/-- The three forms of a total count. -/
structure Total {α : Type} (p : Hashing P α) (n : ℕ) : Prop where
  noDraw : NoDraw p
  plain : Law.Plain (fun _ => true) p n
  calls : ∀ o, p.Calls o n
  law : ∀ o, Law.Calls o p n
theorem Total.of {α : Type} {p : Hashing P α} {n : ℕ} (h : ∀ S w, (∀ y, Fee S w y 1) → Pays S w p n) : Total P p n :=
  ⟨(h _ _ (Fee.one (o := fun _ => true))).noDraw, (h _ _ fun _ => ⟨rfl, le_rfl⟩).plain, fun _ => (h _ _ Fee.one).calls,
    fun _ => (h _ _ Fee.one).lawCalls⟩
theorem shared_total : Total P (shared P) 6 :=
  .of P fun _ _ F => shared_pays fun _ => (F _)
theorem expandSeed_total : Total P (expandSeed P seed) 8 :=
  .of P fun _ _ F => expandSeed_pays (fun _ => (F _)) (F _) fun _ => (F _)
theorem evaluate_total : Total P (evaluate P k x) 2 :=
  .of P fun _ _ F => evaluate_pays (F _) fun _ => (F _)
theorem verify_total : Total P (verify P pk x proof) 10 :=
  .of P fun _ _ F => verify_pays (fun _ => (F _)) (F _) (fun _ => ⟨(F _), fun _ => (F _), fun _ => (F _)⟩) proof
theorem prove_total : Total P (prove rule k x rnd) 8193 :=
  .of P fun _ _ F => prove_pays (F _) (fun _ => (F _)) (fun _ => (F _)) rule rnd
theorem trueDigits_total : Total P (trueDigits P pk x) 8 :=
  .of P fun _ _ F => trueDigits_pays (fun _ => (F _)) (F _) (F _)
theorem trueOutput_total : Total P (trueOutput P pk x) 9 :=
  .of P fun _ _ F => trueOutput_pays (fun _ => (F _)) (F _) fun _ => ⟨(F _), fun _ => (F _)⟩
theorem shared_noDraw : NoDraw (shared P) := (shared_total ..).noDraw
theorem evaluate_noDraw : NoDraw (evaluate P k x) := (evaluate_total ..).noDraw
theorem verify_noDraw : NoDraw (verify P pk x proof) := (verify_total ..).noDraw
theorem prove_noDraw : NoDraw (prove rule k x rnd) := (prove_total ..).noDraw
theorem trueDigits_noDraw : NoDraw (trueDigits P pk x) := (trueDigits_total ..).noDraw
theorem trueOutput_noDraw : NoDraw (trueOutput P pk x) := (trueOutput_total ..).noDraw
theorem keygen_calls (o : Bytes → Bool) : (keygen P).Calls o 8 :=
  fun seed => ((expandSeed_total P seed).calls o).bind (b := 0) fun _ => trivial
end Total

/-! ## By class: `f` marks classes, and each bound names a kind of call that the program makes -/
section Classes
variable (f : Asked → Bool) {k : SecretKey P} (rule : Rule) (rnd : Seed)
/-- The calls of the marked classes. -/
abbrev marks (P : Params) (f : Asked → Bool) : Bytes → Bool := fun y => f (parse P y)
theorem fee_matrix (h : ∀ i, (f (.matrix i)).toNat ≤ m) (i : Fin 6) :
    Fee (fun _ => True) (fun y => (marks P f y).toNat) (xofIn P 0 [Fin.ofNat 256 (i.val + 1)]) m := ⟨trivial, by simp only [marks, parse_matrix]; exact h i⟩
theorem fee_seed {d : Bytes} (h : (f (.seed d)).toNat ≤ m) : Fee (fun _ => True) (fun y => (marks P f y).toNat) (xofIn P 1 d) m :=
  ⟨trivial, by simp only [marks, parse_seed]; exact h⟩
theorem fee_bind {d : Bytes} (h : (f (.bind d)).toNat ≤ m) : Fee (fun _ => True) (fun y => (marks P f y).toNat) (xofIn P 2 d) m :=
  ⟨trivial, by simp only [marks, parse_bind]; exact h⟩
theorem fee_hash {d : Bytes} {t : Fin 256} (l : pk.length = P.offset 7) (h : (f (.hash pk x t d)).toNat ≤ m) :
    Fee (fun _ => True) (fun y => (marks P f y).toNat) (hashIn P pk x t d) m := ⟨trivial, by simp only [marks, parse_hash l]; exact h⟩
theorem expandSeed_marks {seed : Seed} (hm : ∀ i, (f (.matrix i)).toNat ≤ m) (hs : (f (.seed (List.ofFn seed))).toNat ≤ s)
    (hb : ∀ d, (f (.bind d)).toNat ≤ b) : (expandSeed P seed).Calls (marks P f) (6 * m + s + b) :=
  (expandSeed_pays (fee_matrix f hm) (fee_seed f hs) fun d => fee_bind f (hb d)).calls
theorem prove_marks (l : k.pk.length = P.offset 7) (H0 : (f (.hash k.pk x 0 [])).toNat ≤ h0)
    (H1 : ∀ d, (f (.hash k.pk x 1 d)).toNat ≤ h1) (H3 : ∀ d, (f (.hash k.pk x 3 d)).toNat ≤ h3) :
    (prove rule k x rnd).Calls (marks P f) (h0 + 4096 * (h1 + h3)) :=
  (prove_pays (fee_hash f l H0) (fun d => fee_hash f l (H1 d)) (fun d => fee_hash f l (H3 d)) rule rnd).calls
theorem trueDigits_marks (l : pk.length = P.offset 7) (hm : ∀ i, (f (.matrix i)).toNat ≤ m)
    (hb : (f (.bind (pk.take (P.offset 6)))).toNat ≤ b) (H0 : (f (.hash pk x 0 [])).toNat ≤ h0) :
    (trueDigits P pk x).Calls (marks P f) (6 * m + b + h0) :=
  (trueDigits_pays (fee_matrix f hm) (fee_bind f hb) (fee_hash f l H0)).calls
theorem trueOutput_marks (hm : ∀ i, (f (.matrix i)).toNat ≤ m) (hb : (f (.bind (pk.take (P.offset 6)))).toNat ≤ b)
    (H0 : (f (.hash pk x 0 [])).toNat ≤ h0) (H2 : ∀ d, (f (.hash pk x 2 d)).toNat ≤ h2) :
    (trueOutput P pk x).Calls (marks P f) (6 * m + b + h0 + h2) :=
  (trueOutput_pays (fee_matrix f hm) (fee_bind f hb) fun l => ⟨fee_hash f l H0, fun d => fee_hash f l (H2 d)⟩).calls
end Classes

/-! ## By kind -/
section Kinds
variable (f : Kind → Bool) {k : SecretKey P} (rule : Rule) (seed rnd : Seed) (pk x) (proof : Bytes)
theorem trueDigits_kinds (l : pk.length = P.offset 7) :
    Law.Calls (fun y => f (kind P y)) (trueDigits P pk x) (6 * (f .matrix).toNat + (f .bind).toNat + (f (.hash 0)).toNat) :=
  (trueDigits_marks (f ·.kind) l (fun _ => le_rfl) le_rfl le_rfl).law
theorem trueOutput_kinds : Law.Calls (fun y => f (kind P y)) (trueOutput P pk x)
    (6 * (f .matrix).toNat + (f .bind).toNat + (f (.hash 0)).toNat + (f (.hash 2)).toNat) :=
  (trueOutput_marks (f ·.kind) (fun _ => le_rfl) le_rfl le_rfl fun _ => le_rfl).law
end Kinds
end Vrf.Lattice
