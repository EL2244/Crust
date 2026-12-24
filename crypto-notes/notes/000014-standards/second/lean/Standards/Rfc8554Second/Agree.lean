import Standards.Basic.Lemmas
import Standards.Rfc8554
import Standards.Rfc8554Second

/-! The two texts of RFC 8554 define the same functions. Each theorem has the name of the definition in the second
text, which is on the left. The texts have their own types of parameter sets and keys, and the functions `ots`, `lms`,
`otsKey`, `lmsKey`, `level`, `prv` and `hssKey` take the values of the first text to those of the second, field by field.
The first text asks that messages be shorter than `Rfc8554.limit`, where the second refuses those that are too long. -/
namespace Standards.Rfc8554Second.Agree
open Rfc8554 (limit)

theorem u8str : @Rfc8554Second.u8str = @Rfc8554.u8str := rfl
theorem u16str : @Rfc8554Second.u16str = @Rfc8554.u16str := rfl
theorem u32str : @Rfc8554Second.u32str = @Rfc8554.u32str := rfl

theorem strTou32 : Rfc8554Second.strTou32 = Rfc8554.strTou32 := by
  funext S; have := (Rfc8554Second.strTou32 S).isLt
  apply Fin.ext; simp only [Rfc8554Second.strTou32, Rfc8554.strTou32, val_mod] at *; omega

theorem byte : @Rfc8554Second.byte = @Rfc8554.byte := rfl
theorem bytes : @Rfc8554Second.bytes = @Rfc8554.bytes := rfl
theorem coef (S i w h) : Rfc8554Second.coef S i w h = (Rfc8554.coef S i w h).val := rfl

theorem D : LMOTS.D_PBLC = Rfc8554.D_PBLC.val ∧ LMOTS.D_MESG = Rfc8554.D_MESG.val ∧
    LMS.D_LEAF = Rfc8554.D_LEAF.val ∧ LMS.D_INTR = Rfc8554.D_INTR.val := by decide

theorem B (n w) [NeZero w] : B.u n w = Rfc8554.LMOTS.B.u n w ∧ B.v n w = Rfc8554.LMOTS.B.v n w ∧
    B.ls n w = Rfc8554.LMOTS.B.ls n w ∧ B.p n w = Rfc8554.LMOTS.B.p n w := ⟨rfl, rfl, rfl, rfl⟩

theorem bytes_zero (S h h') : Rfc8554Second.bytes S 0 3 h = first 4 S h' := rfl

theorem ofFnM_map {α β : Type} {k : Nat} (f : Fin k → Option α) (g : α → β) :
    Vector.ofFnM (fun i => (f i).map g) = (Vector.ofFnM f).map (·.map g) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Vector.ofFnM_succ, ih]
    cases Vector.ofFnM fun i : Fin k => f i.castSucc <;> cases f (Fin.last k) <;> simp

theorem ofFnM_none {α : Type} {k : Nat} (h : 0 < k) : Vector.ofFnM (fun _ : Fin k => (none : Option α)) = none := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp [Vector.ofFnM_succ]

/-- A check that both texts make. -/
theorem check {α : Type} {c : Prop} [Decidable c] {a : ¬c → Option α} {b : ¬c → Bool} (h : ∀ h, (a h).isSome = b h) :
    (dite c (fun _ => none) a).isSome = dite c (fun _ => false) b := by
  split
  · rfl
  · exact h _

/-! ## 4 -/

@[reducible] def ots (P : Rfc8554.LMOTS.ParameterSet) : LMOTS.Params where
  type := P.type
  hash := P.hash
  n := P.n
  w := P.w
  p := P.p
  ls := P.ls
  positive := P.positive
  range := by have := P.valid; unfold limit at this; exact ⟨this.1.symm, by omega, this.2.2⟩

theorem Table1 : LMOTS.Table1 = Rfc8554.LMOTS.Table1.map ots := rfl

theorem LMOTS.lookup (table : List Rfc8554.LMOTS.ParameterSet) (t) :
    Rfc8554Second.LMOTS.lookup (table.map ots) t = (table.find? (·.type = t)).map ots := List.find?_map ..

section
variable [P : Rfc8554.LMOTS.ParameterSet]
@[reducible] local instance : LMOTS.Params := ots P

def otsKey (sk : Rfc8554.LMOTS.PrivateKey) : LMOTS.PrivateKey := ⟨sk.I, sk.q, sk.x⟩

theorem otsKey_bijective (key : LMOTS.PrivateKey) : ∃ sk, otsKey sk = key ∧ ∀ sk', otsKey sk' = key → sk' = sk :=
  ⟨⟨key.I, key.q, key.x⟩, rfl, fun _ e => by subst e; rfl⟩

theorem LMOTS.H (M h h') : Rfc8554Second.LMOTS.H M h' = Rfc8554.LMOTS.H M h := rfl

theorem LMOTS.privateKey (I q random) :
    Rfc8554Second.LMOTS.privateKey I q random = (Rfc8554.LMOTS.generatePrivateKey I q random).map otsKey := by
  unfold Rfc8554Second.LMOTS.privateKey Rfc8554.LMOTS.generatePrivateKey
  cases Vector.ofFnM random <;> rfl

theorem LMOTS.string (sk : Rfc8554.LMOTS.PrivateKey) : (otsKey sk).string = sk.encode := rfl
theorem LMOTS.K (sk) : Rfc8554Second.LMOTS.K (otsKey sk) = Rfc8554.LMOTS.K sk := rfl
theorem LMOTS.publicKey (sk) : Rfc8554Second.LMOTS.publicKey (otsKey sk) = Rfc8554.LMOTS.publicKey sk := rfl
theorem LMOTS.Cksm (S) : Rfc8554Second.LMOTS.Cksm S = Rfc8554.LMOTS.Cksm S := rfl

theorem fits {message : Bytes} (h : message.length < limit) : LMOTS.Fits message := by
  have := P.valid; show 22 + P.n + _ < P.hash.max; omega

theorem LMOTS.sign (sk message C h) :
    Rfc8554Second.LMOTS.sign (otsKey sk) message C = Rfc8554.LMOTS.sign sk message C h := by
  unfold Rfc8554Second.LMOTS.sign
  rw [dif_no (fun e => e (fits h))]; rfl

theorem LMOTS.candidate (signature message I q h) :
    Rfc8554Second.LMOTS.candidate signature message I q = Rfc8554.LMOTS.candidate signature message I q h := by
  unfold Rfc8554Second.LMOTS.candidate
  rw [dif_no (fun e => e (fits h)), strTou32]; rfl

end

/-- The last two steps of Algorithms 4a and 6. -/
theorem verdict {α : Type} [DecidableEq α] (o : Option α) (K : α) : (o.bind fun Kc => guard (Kc = K)).isSome =
    match o with | some Kc => if Kc = K then true else false | _ => false := by
  cases o <;> simp only [guard, Option.bind]; rfl; split <;> rfl

theorem LMOTS.verify (table publicKey message signature h) :
    Rfc8554Second.LMOTS.verify (List.map ots table) publicKey message signature =
      Rfc8554.LMOTS.verify table publicKey signature message h := by
  unfold Rfc8554Second.LMOTS.verify Rfc8554.LMOTS.verify
  split
  · rfl
  rw [bytes_zero (h' := by omega), strTou32]; dsimp only; rw [LMOTS.lookup]
  generalize List.find? _ table = o
  rcases o with _ | P
  · rfl
  refine check fun _ => (verdict ..).trans ?_
  rw [LMOTS.candidate (h := h)]; unfold Rfc8554Second.bytes
  generalize Rfc8554.LMOTS.candidate .. = o
  cases o <;> rfl

/-! ## 5, A, C and D -/

@[reducible] def lms (P : Rfc8554.LMS.ParameterSet) : LMS.Params where
  type := P.type
  hash := P.hash
  m := P.m
  h := P.h
  range := by have := P.valid; unfold limit at this; omega

theorem Table2 : LMS.Table2 = Rfc8554.LMS.Table2.map lms := rfl

theorem LMS.lookup (table : List Rfc8554.LMS.ParameterSet) (t) :
    Rfc8554Second.LMS.lookup (table.map lms) t = (table.find? (·.type = t)).map lms := List.find?_map ..

section
variable [P : Rfc8554.LMS.ParameterSet]
@[reducible] local instance : LMS.Params := lms P

theorem LMS.H (M h h') : Rfc8554Second.LMS.H M h' = Rfc8554.LMS.H M h := rfl

theorem LMS.candidate.while (I path node_num tmp i h) : Rfc8554Second.LMS.candidate.while I path node_num tmp i h =
    Rfc8554.LMS.candidate.while I path node_num i tmp h := by
  fun_induction Rfc8554.LMS.candidate.while I path node_num i tmp h with
  | case1 => rw [Rfc8554Second.LMS.candidate.while, dif_yes ‹_›]; assumption
  | case2 => rw [Rfc8554Second.LMS.candidate.while, dif_no ‹_›]

theorem LMS.candidate (table1 signature message I ots_typecode h) :
    Rfc8554Second.LMS.candidate (List.map ots table1) signature message I ots_typecode =
      Rfc8554.LMS.candidate table1 signature message I ots_typecode h := by
  unfold Rfc8554Second.LMS.candidate Rfc8554.LMS.candidate
  simp only [LMOTS.lookup, strTou32, Rfc8554Second.bytes, Rfc8554.bytes, List.drop_zero]
  split
  · rfl
  split
  · rfl
  generalize List.find? _ table1 = o
  rcases o with _ | O
  · rfl
  simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, LMOTS.candidate (h := h), LMS.candidate.while]
  rfl

theorem C.combine (I r j temp stack h) :
    Rfc8554Second.C.combine I r j temp stack h = Rfc8554.LMS.iterative.while I r j temp stack h := by
  fun_induction Rfc8554Second.C.combine I r j temp stack h with
  | case1 r j temp stack h hj _ _ _ ih =>
    rw [Rfc8554.LMS.iterative.while, dif_yes hj]
    cases stack
    · rfl
    · exact ih ..
  | case2 => rw [Rfc8554.LMS.iterative.while, dif_no ‹_›]

variable [O : Rfc8554.LMOTS.ParameterSet]
@[reducible] local instance : LMOTS.Params := ots O

def lmsKey (sk : Rfc8554.LMS.PrivateKey) : LMS.PrivateKey := ⟨sk.I, sk.OTS_PRIV.map otsKey, sk.q⟩

theorem lmsKey_bijective (key : LMS.PrivateKey) : ∃ sk, lmsKey sk = key ∧ ∀ sk', lmsKey sk' = key → sk' = sk := by
  refine ⟨⟨key.I, key.OTS_PRIV.map fun k => ⟨k.I, k.q, k.x⟩, key.q⟩, ?_, fun _ e => ?_⟩
  · simp only [lmsKey, Vector.map_map]; exact congrArg (LMS.PrivateKey.mk _ · _) (Vector.map_id _)
  · subst e; simp only [lmsKey, Vector.map_map]; exact congrArg (Rfc8554.LMS.PrivateKey.mk _ · _) (Vector.map_id _).symm

theorem LMS.privateKey (random : Rfc8554.LMS.Random) :
    Rfc8554Second.LMS.privateKey random.I random.x = (Rfc8554.LMS.generatePrivateKey random).map lmsKey := by
  unfold Rfc8554Second.LMS.privateKey Rfc8554.LMS.generatePrivateKey
  cases random.I
  · rfl
  simp only [LMOTS.privateKey, ofFnM_map, Option.bind_eq_bind, Option.bind_some]
  generalize Vector.ofFnM (m := Option) _ = o
  cases o <;> rfl

theorem LMS.OTS_PUB_HASH (sk) :
    Rfc8554Second.LMS.OTS_PUB_HASH (lmsKey sk) = .ofFn (Rfc8554.LMS.OTS_PUB_HASH sk) := by
  ext1; simp [Rfc8554Second.LMS.OTS_PUB_HASH, lmsKey, LMOTS.K, Rfc8554.LMS.OTS_PUB_HASH]

theorem LMS.T (I OTS_PUB_HASH r h) :
    Rfc8554Second.LMS.T I (.ofFn OTS_PUB_HASH) r h = Rfc8554.LMS.T I OTS_PUB_HASH r h := by
  fun_induction Rfc8554.LMS.T I OTS_PUB_HASH r h with
  | case1 => rw [Rfc8554Second.LMS.T, dif_yes ‹_›]; simp only [Vector.getElem_ofFn]; rfl
  | case2 r h _ _ hl left right ih₁ ih₂ => rw [Rfc8554Second.LMS.T]; refine (dif_no hl ..).trans ?_; simp only [ih₁, ih₂]; rfl

theorem LMS.publicKey (sk) : Rfc8554Second.LMS.publicKey (lmsKey sk) = Rfc8554.LMS.publicKey sk := by
  unfold Rfc8554Second.LMS.publicKey
  simp only [LMS.OTS_PUB_HASH, LMS.T]; rfl

theorem LMS.sign (sk message C h) : Rfc8554Second.LMS.sign (lmsKey sk) message C =
    (Rfc8554.LMS.sign sk message C h).map fun (S, next) => (S, lmsKey next) := by
  unfold Rfc8554Second.LMS.sign Rfc8554.LMS.sign
  by_cases hq : sk.q.val < 2 ^ P.h
  · have : ¬ (lmsKey sk).q.val = 2 ^ P.h := Nat.ne_of_lt hq
    refine (dif_no this ..).trans ?_
    simp only [dif_yes hq, LMS.OTS_PUB_HASH, LMS.T]
    simp only [lmsKey, Vector.getElem_map, LMOTS.sign (h := h), Fin.getElem_fin]
    cases Rfc8554.LMOTS.sign .. <;> rfl
  · have : (lmsKey sk).q.val = 2 ^ P.h := by have := sk.q.isLt; show sk.q.val = _; omega
    refine (dif_yes this ..).trans ?_
    simp only [dif_no hq]; rfl

theorem A.x (I SEED q i) : Rfc8554Second.A.x I SEED q i = Rfc8554.LMS.x SEED I q i := rfl

theorem A.privateKey (I SEED) : Rfc8554Second.A.privateKey I SEED =
    (Rfc8554.LMS.generatePrivateKey (Rfc8554.LMS.pseudorandom SEED I)).map lmsKey := by
  rw [← LMS.privateKey]
  cases SEED <;> cases I <;> try rfl
  have hp : 0 < O.p := by
    have := O.valid; have := @Rfc8554.LMOTS.bounds O
    simp only [Rfc8554.LMOTS.B.p, Rfc8554.LMOTS.B.u, ceilDiv] at *; grind
  simp [Rfc8554Second.A.privateKey, Rfc8554Second.LMS.privateKey, Rfc8554Second.LMOTS.privateKey, Rfc8554.LMS.pseudorandom,
    ofFnM_none hp, ofFnM_none (Nat.two_pow_pos _)]

theorem C.public_key (I OTS_PUB_HASH) :
    Rfc8554Second.C.public_key I (.ofFn OTS_PUB_HASH) = Rfc8554.LMS.iterative I OTS_PUB_HASH := by
  unfold Rfc8554Second.C.public_key Rfc8554.LMS.iterative
  simp only [C.combine, Fin.getElem_fin, Vector.getElem_ofFn]
  congr 1
  funext stack; cases stack <;> rfl

end

theorem LMS.verify (table1 table2 publicKey message signature h) :
    Rfc8554Second.LMS.verify (List.map ots table1) (List.map lms table2) publicKey message signature =
      Rfc8554.LMS.verify table1 table2 publicKey signature message h := by
  unfold Rfc8554Second.LMS.verify Rfc8554.LMS.verify
  split
  · rfl
  rw [bytes_zero (h' := by omega), strTou32]; dsimp only; rw [LMS.lookup]
  generalize List.find? _ table2 = o
  rcases o with _ | P
  · rfl
  refine check fun _ => (verdict ..).trans ?_
  rw [LMS.candidate (h := h)]; unfold Rfc8554Second.bytes
  generalize Rfc8554.LMS.candidate .. = o
  cases o <;> rfl

/-! ## 6 -/

@[reducible] def level (P : Rfc8554.HSS.Level) : HSS.Params := ⟨ots P.ots, lms P.lms⟩
@[reducible] def prv (k : Rfc8554.HSS.Prv) : HSS.Prv := ⟨level k.toLevel, @lmsKey k.lms k.ots k.key⟩
def hssKey {L : Nat} (sk : Rfc8554.HSS.PrivateKey L) : HSS.PrivateKey L := ⟨sk.prv.map prv, sk.pub, sk.sig⟩

/-- The draws that a key pair with the parameter sets `P` takes. -/
def draws (P : Rfc8554.HSS.Level) (random : HSS.KeyDraws) : P.Random :=
  @Rfc8554.LMS.Random.mk P.lms P.ots random.I fun q i => random.x q i _

theorem draws_surjective (P : Rfc8554.HSS.Level) (r : P.Random) : ∃ random, draws P random = r := by
  obtain ⟨I, x⟩ := r
  exact ⟨⟨I, fun q i k => if h : q < 2 ^ P.lms.h ∧ i < P.ots.p ∧ P.ots.n = k then h.2.2 ▸ x ⟨q, h.1⟩ ⟨i, h.2.1⟩ else none⟩,
    by simp [draws]⟩

theorem HSS.Exhausted (k : Rfc8554.HSS.Prv) : (prv k).Exhausted ↔ k.Exhausted := .rfl

theorem HSS.lms_key_pair (P random) : Rfc8554Second.HSS.lms_key_pair (level P) random =
    (Rfc8554.HSS.generate P (draws P random)).map fun (k, pub) => (prv k, pub.toList) := by
  unfold Rfc8554Second.HSS.lms_key_pair Rfc8554.HSS.generate
  have := @LMS.privateKey P.lms P.ots (draws P random)
  refine (congrArg (· >>= _) this).trans ?_
  cases @Rfc8554.LMS.generatePrivateKey P.lms P.ots _ <;> simp [LMS.publicKey]

theorem HSS.lms_signature (msg k C h) : Rfc8554Second.HSS.lms_signature msg (prv k) C =
    (Rfc8554.HSS.lms_signature msg k C h).map fun (S, next) => (S, prv next) := by
  unfold Rfc8554Second.HSS.lms_signature Rfc8554.HSS.lms_signature
  simp only [@LMS.sign k.lms k.ots (h := h)]
  cases @Rfc8554.LMS.sign k.lms k.ots k.key msg (C k.ots.n) h <;> rfl

/-- Two loops, each followed by the rest of its algorithm, agree if their parts do on the states with a property `I`
that the second loop keeps. -/
theorem forIn_bind {ι σ τ α β : Type} (φ : τ → σ) (I : τ → Prop) {f : ι → σ → Option (ForInStep σ)}
    {g : ι → τ → Option τ} {k : σ → Option α} {k' : τ → Option β} {ψ : β → α} (l : List ι) (t : τ) (h : I t)
    (step : ∀ i t, I t → f i (φ t) = (g i t).map fun t => .yield (φ t)) (keep : ∀ i t t', I t → g i t = some t' → I t')
    (last : ∀ t, I t → k (φ t) = (k' t).map ψ) :
    (forIn l (φ t) f).bind k = ((forIn l t fun i t => (g i t).bind fun t => pure (.yield t)).bind k').map ψ := by
  induction l generalizing t with
  | nil => exact last t h
  | cons i l ih =>
    rw [List.forIn_cons, List.forIn_cons, step i t h]
    cases e : g i t
    · rfl
    · exact ih _ (keep _ _ _ h e)

variable {L : Nat}

/-- The body of the loops in Algorithms 7 and 8. -/
theorem update {β : Type} (sk : Rfc8554.HSS.PrivateKey L) (i P random C h)
    (k : Vector HSS.Prv L → Vector Bytes L → Vector Bytes (L - 1) → β) :
    (do let (prvᵢ, pubᵢ) ← Rfc8554Second.HSS.lms_key_pair (level P) random
        let (S, next) ← Rfc8554Second.HSS.lms_signature (sk.pub.set i pubᵢ)[i] ((sk.prv.map prv).set i prvᵢ)[i - 1] C
        pure (k (((sk.prv.map prv).set i prvᵢ).set (i - 1) next) (sk.pub.set i pubᵢ) (sk.sig.set (i - 1) S))) =
      (sk.update i P (draws P random) C h).map fun t => k (t.prv.map prv) t.pub t.sig := by
  unfold Rfc8554.HSS.PrivateKey.update
  rw [HSS.lms_key_pair]
  rcases Rfc8554.HSS.generate P _ with _ | ⟨prvᵢ, pubᵢ⟩
  · rfl
  have hl : pubᵢ.toList.length < limit := by have := @Rfc8554.LMS.bounds P.lms; simp [limit]; omega
  simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, Vector.getElem_set_self,
    Vector.getElem_set_ne _ _ (show i ≠ i - 1 by omega), Vector.getElem_map, HSS.lms_signature (h := hl)]
  cases Rfc8554.HSS.lms_signature .. <;> simp [Vector.map_set]

/-- What the body leaves: the other public keys, and the parameter sets of the other levels. -/
theorem update_keeps {sk t : Rfc8554.HSS.PrivateKey L} {i P random C h} (e : sk.update i P random C h = some t)
    (j : Nat) (hj : j < L) :
    t.prv[j].toLevel = (if j = i then P else sk.prv[j].toLevel) ∧ (j ≠ i → t.pub[j] = sk.pub[j]) := by
  simp only [Rfc8554.HSS.PrivateKey.update, Rfc8554.HSS.generate, Rfc8554.HSS.lms_signature, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨_, ⟨_, -, rfl⟩, _, ⟨_, -, rfl⟩, rfl⟩ := e
  simp only [Vector.getElem_set]; grind

/-- The state of the loops of the second text. -/
abbrev state (sk : Rfc8554.HSS.PrivateKey L) := (sk.prv.map prv, sk.pub, sk.sig)

theorem HSS.keyPair [HSS.Levels L] (P : Vector Rfc8554.HSS.Level L) (random) (C : Nat → HSS.Draw) (h) :
    Rfc8554Second.HSS.keyPair (P.map level) random (fun i => C i) =
      (Rfc8554.HSS.generateKeyPair P (fun i => draws P[i] (random i)) C h).map fun (pub, sk) => (pub.toList, hssKey sk) := by
  unfold Rfc8554Second.HSS.keyPair Rfc8554.HSS.generateKeyPair
  simp only [Vector.getElem_map, Fin.getElem_fin]
  rw [HSS.lms_key_pair]
  rcases Rfc8554.HSS.generate P[0] _ with _ | ⟨prv₀, pub₀⟩
  · rfl
  simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
  rw [← Vector.map_replicate]
  refine forIn_bind state (·.pub[0] = pub₀.toList) _ ⟨_, _, _, h⟩ (by simp) (fun i t _ => update t i _ _ _ _
    fun a b c => ForInStep.yield (a, b, c)) (fun i t t' ht e => ?_) fun t ht => ?_
  · rw [(update_keeps e 0 (by omega)).2 (by omega), ht]
  · simp [ht, hssKey, u32str, Vector.toList_cast]

theorem HSS.sign.while (K : Vector Rfc8554.HSS.Prv L) (d h) : Rfc8554Second.HSS.sign.while (K.map prv) d h =
    (Rfc8554.HSS.sign.while K d h).map fun d => ⟨d.1, d.2.1⟩ := by
  fun_induction Rfc8554.HSS.sign.while K d h <;> rw [Rfc8554Second.HSS.sign.while]
  · rw [Vector.getElem_map, if_yes ((HSS.Exhausted _).2 ‹_›), dif_yes ‹_›]; rfl
  · rw [Vector.getElem_map, if_yes ((HSS.Exhausted _).2 ‹_›), dif_no ‹_›]; assumption
  · rw [Vector.getElem_map, if_no (mt (HSS.Exhausted _).1 ‹_›)]; rfl

theorem HSS.sign [HSS.Levels L] (sk : Rfc8554.HSS.PrivateKey L) (msg random) (C : Nat → HSS.Draw) (h) :
    Rfc8554Second.HSS.sign (hssKey sk) msg random (fun i => C i) =
      (Rfc8554.HSS.sign sk msg (fun i => draws sk.prv[i].toLevel (random i)) C h).map fun (S, next) => (S, hssKey next) := by
  unfold Rfc8554Second.HSS.sign Rfc8554.HSS.sign
  simp only [hssKey, HSS.sign.while]
  rcases Rfc8554.HSS.sign.while .. with _ | ⟨d, hd⟩
  · rfl
  simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
  refine forIn_bind state (fun t => ∀ j (hj : j < L), t.prv[j].toLevel = sk.prv[j].toLevel) _ sk (fun _ _ => rfl)
    (fun i t ht => ?_) (fun i t t' ht e j hj => ?_) fun t _ => ?_
  · have : (t.prv.map prv)[i.val].toParams = level sk.prv[i.val].toLevel := by rw [Vector.getElem_map, ← ht]
    simp only [this]
    exact update t i _ _ _ _ fun a b c => ForInStep.yield (a, b, c)
  · rw [(update_keeps e j hj).1]; split <;> simp [*]
  · simp only [Vector.getElem_map, HSS.lms_signature (h := h)]
    cases Rfc8554.HSS.lms_signature .. <;> simp [Vector.map_set, u32str]

theorem HSS.interface [HSS.Levels L] (sk : Rfc8554.HSS.PrivateKey L) (msg random) (C : Nat → HSS.Draw) (h) :
    Rfc8554Second.HSS.interface (hssKey sk) msg random (fun i => C i) =
      (Rfc8554.HSS.interface sk msg (fun i => draws sk.prv[i].toLevel (random i)) C h).map fun (S, next) =>
        (S, next.map hssKey) := by
  unfold Rfc8554Second.HSS.interface Rfc8554.HSS.interface
  rw [HSS.sign (h := h)]
  cases Rfc8554.HSS.sign .. <;> simp [hssKey, HSS.Exhausted, apply_ite (Option.map _)]

theorem next_bind {α : Type} (k : Nat) (f : Vector Byte k → HSS.Parser α) (S : Bytes) :
    (HSS.next k >>= f) S = if h : S.length < k then none else f (first k S) (S.drop k) := by
  show (HSS.next k S).bind _ = _
  unfold HSS.next; split <;> simp [*, Nat.not_lt.2, Nat.not_le.1]

theorem lift_bind {α β : Type} (o : Option α) (f : α → HSS.Parser β) (S : Bytes) :
    ((liftM o : HSS.Parser α) >>= f) S = o.bind (f · S) := by cases o <;> rfl

theorem pure_apply {α : Type} (a : α) (S : Bytes) : (pure a : HSS.Parser α) S = some (a, S) := rfl

variable (table1 : List Rfc8554.LMOTS.ParameterSet) (table2 : List Rfc8554.LMS.ParameterSet)

theorem HSS.XDR.lms_public_key (S) : Rfc8554Second.HSS.XDR.lms_public_key (table2.map lms) S =
    (Rfc8554.HSS.parsePublicKey table2 S).map fun (pub, rest) => (pub.val, rest) := by
  unfold Rfc8554Second.HSS.XDR.lms_public_key Rfc8554.HSS.parsePublicKey
  simp only [next_bind, lift_bind, pure_apply, strTou32, LMS.lookup]
  split
  · rfl
  generalize List.find? _ table2 = o
  rcases o with _ | P
  · rfl
  simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, List.length_drop, List.drop_drop, toList_first]
  simp only [show (lms P).m = P.m from rfl]
  by_cases hl : S.length < 24 + P.m
  · rw [dif_yes hl]; repeat' split
    all_goals first | rfl | omega
  · rw [dif_no hl, dif_no (by omega), dif_no (by omega), dif_no (by omega)]
    simp [← List.take_add]

theorem HSS.XDR.lms_signature (S) : Rfc8554Second.HSS.XDR.lms_signature (table1.map ots) (table2.map lms) S =
    Rfc8554.HSS.parseSignature table1 table2 S := by
  unfold Rfc8554Second.HSS.XDR.lms_signature Rfc8554Second.HSS.XDR.lmots_signature Rfc8554Second.HSS.XDR.lms_path
    Rfc8554.HSS.parseSignature
  simp only [bind_assoc, pure_bind, next_bind, lift_bind, pure_apply, strTou32, LMS.lookup, LMOTS.lookup, Rfc8554.bytes,
    List.length_drop, List.drop_drop, toList_first]
  by_cases h8 : S.length < 8
  · rw [dif_yes h8]; repeat' split
    all_goals first | rfl | omega
  rw [dif_no h8, dif_no (by omega), dif_no (by omega)]
  rw [Option.bind_map]
  refine congrArg (Option.bind _) (funext fun O => ?_)
  simp only [Function.comp, show (ots O).n = O.n from rfl,
    show (ots O).p = O.p from rfl, show 4 + 4 + O.n + O.n * O.p = 8 + O.n * (O.p + 1) by rw [Nat.mul_succ]; omega]
  have : O.n * (O.p + 1) = O.n * O.p + O.n := rfl
  by_cases hl : S.length < 12 + O.n * (O.p + 1)
  · rw [dif_yes hl]; repeat' split
    all_goals first | rfl | omega
  rw [dif_no hl, dif_no (by omega), dif_no (by omega), dif_no (by omega)]
  rw [Option.bind_map]
  refine congrArg (Option.bind _) (funext fun P => ?_)
  simp only [Function.comp, show (lms P).m = P.m from rfl, show (lms P).h = P.h from rfl]
  by_cases hl : S.length < 12 + O.n * (O.p + 1) + P.m * P.h
  · rw [dif_yes hl, dif_yes (by omega)]
  rw [dif_no hl, dif_no (by omega), ← List.append_assoc, ← List.append_assoc, ← List.append_assoc, ← List.take_add,
    ← List.take_add, ← List.take_add, show 4 + 4 + O.n + O.n * O.p = 8 + O.n * (O.p + 1) by omega, ← List.take_add,
    ← List.take_add, show 8 + O.n * (O.p + 1) + 4 = 12 + O.n * (O.p + 1) by omega]
  rfl

/-- A signature and the public key that it signs, as the first text holds them. -/
abbrev Signed := Bytes × {pub : Bytes // pub.length < limit}

def parseOne (S : Bytes) : Option (Signed × Bytes) := do
  let (sig, S) ← Rfc8554.HSS.parseSignature table1 table2 S
  let (pub, S) ← Rfc8554.HSS.parsePublicKey table2 S
  return ((sig, pub), S)

def parse : Nat → Bytes → Option (List Signed × Bytes)
  | 0, S => some ([], S)
  | k + 1, S => do
    let (x, S) ← parseOne table1 table2 S
    let (xs, S) ← parse k S
    return (x :: xs, S)

theorem HSS.XDR.signed_public_key (S) : Rfc8554Second.HSS.XDR.signed_public_key (table1.map ots) (table2.map lms) S =
    (parseOne table1 table2 S).map fun (x, rest) => ((x.1, x.2.val), rest) := by
  show (Rfc8554Second.HSS.XDR.lms_signature _ _ S).bind _ = _
  rw [HSS.XDR.lms_signature, parseOne]
  rcases Rfc8554.HSS.parseSignature .. with _ | ⟨sig, S⟩
  · rfl
  show (Rfc8554Second.HSS.XDR.lms_public_key _ S).bind _ = Option.map _ ((Rfc8554.HSS.parsePublicKey _ S).bind _)
  rw [HSS.XDR.lms_public_key]
  cases Rfc8554.HSS.parsePublicKey .. <;> rfl

theorem parse_second (k S) :
    ((Vector.ofFnM fun _ : Fin k => Rfc8554Second.HSS.XDR.signed_public_key (table1.map ots) (table2.map lms)) S).map
      (fun (v, rest) => (v.toList, rest)) =
    (parse table1 table2 k S).map fun (xs, rest) => (xs.map fun x => (x.1, x.2.val), rest) := by
  induction k generalizing S with
  | zero => rw [Vector.ofFnM_zero]; rfl
  | succ k ih =>
    rw [Vector.ofFnM_succ', parse]
    show Option.map _ ((Rfc8554Second.HSS.XDR.signed_public_key _ _ S).bind _) = _
    rw [HSS.XDR.signed_public_key]
    rcases parseOne table1 table2 S with _ | ⟨x, S⟩
    · rfl
    have := ih S
    show Option.map _ (Option.bind (Vector.ofFnM (m := HSS.Parser) _ S) _) = Option.map _ ((parse _ _ k S).bind _)
    revert this
    cases Vector.ofFnM (m := HSS.Parser) _ S <;> cases parse table1 table2 k S <;>
      simp +contextual [pure_apply, Vector.toList_cast]

theorem parse_first {ι : Type} {f : ι → _ → Id (ForInStep (Option Bool × Bytes × List Signed))} {k : _ → Id Bool}
    (step : ∀ i S xs, f i (none, S, xs) = match parseOne table1 table2 S with
      | some (x, rest) => pure (.yield (none, rest, xs ++ [x])) | none => pure (.done (some false, S, xs)))
    (stop : ∀ s, k (some false, s) = false) (l : List ι) (S xs) :
    forIn l (none, S, xs) f >>= k = (parse table1 table2 l.length S).elim false fun (ys, rest) => k (none, rest, xs ++ ys) := by
  induction l generalizing S xs with
  | nil => simp [parse]
  | cons i l ih =>
    rw [List.forIn_cons, step, List.length_cons, parse]
    rcases parseOne table1 table2 S with _ | ⟨x, S⟩
    · exact stop _
    refine (ih S _).trans ?_
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases parse table1 table2 l.length S <;> simp

theorem chain (V : Bytes → Signed → Bool) (W : Bytes → Bool) {k : _ → Id Bool}
    (stop : ∀ s, k (some false, s) = false) (last : ∀ s, k (none, s) = W s) (xs : List Signed) (key : Bytes) :
    ((forIn xs key fun x key => if !V key x then none else some (.yield x.2.val)) >>= fun key => guard (W key = true)).isSome =
      (forIn xs (none, key) fun x s => if V s.2 x ≠ true then pure (.done (some false, s.2))
        else pure (.yield (none, x.2.val))) >>= k := by
  induction xs generalizing key with
  | nil => show _ = k (none, key); rw [last]; cases h : W key <;> simp [guard, h] <;> rfl
  | cons x xs ih =>
    rw [List.forIn_cons, List.forIn_cons]
    cases V key x
    · exact (stop _).symm
    · exact ih _

theorem forIn_finRange {α σ : Type} {k : Nat} (v : Vector α k) (s : σ) (f : α → σ → Option (ForInStep σ)) :
    (forIn (List.finRange k) s fun i s => f v[i] s) = forIn v.toList s f := by
  rw [show v.toList = (List.finRange k).map (v[·]) from List.ext_getElem (by simp) (by simp), List.forIn_map]

theorem HSS.verify (pub message S h) : Rfc8554Second.HSS.verify (table1.map ots) (table2.map lms) pub message S =
    Rfc8554.HSS.verify table1 table2 pub S message h := by
  unfold Rfc8554Second.HSS.verify Rfc8554.HSS.verify HSS.next
  rw [← strTou32]
  by_cases hp : 4 ≤ pub.length
  case neg => rw [dif_no hp, dif_yes (c := _ ∨ _) (by omega)]; rfl
  by_cases hS : 4 ≤ S.length
  case neg => rw [dif_no hS, dif_yes hp, dif_yes (c := _ ∨ _) (by omega)]; simp [Id.run, pure]
  rw [dif_yes hp, dif_yes hS, dif_no (by omega)]
  simp only [Option.bind_eq_bind, Option.bind_some]
  obtain ⟨L, eL⟩ : ∃ L, L = Rfc8554Second.strTou32 (first 4 pub) := ⟨_, rfl⟩
  obtain ⟨Nspk, eN⟩ : ∃ N, N = Rfc8554Second.strTou32 (first 4 S) := ⟨_, rfl⟩
  have : (Nspk.val + 1 ≠ L.val ∨ Nspk > 7) ↔ L.val > 8 ∨ Nspk.val + 1 ≠ L.val := by
    show (_ ∨ Nspk.val > 7) ↔ _; omega
  by_cases hL : Nspk.val + 1 ≠ L.val ∨ Nspk > 7
  · subst eL eN
    rw [if_yes hL]; have := this.1 hL
    repeat' split
    all_goals first | rfl | omega
  have := mt this.2 hL
  subst eL eN
  rw [if_no hL, if_no (by omega), if_no (by omega), Id.run, parse_first table1 table2 ?_ fun _ => rfl, List.length_finRange]
  · have := parse_second table1 table2 (Rfc8554Second.strTou32 (first 4 S)) (S.drop 4)
    revert this
    rcases Vector.ofFnM (m := HSS.Parser) _ _ with _ | ⟨v, rest⟩ <;> rcases parse table1 table2 .. with _ | ⟨xs, rest'⟩ <;>
      simp only [Option.map_none, Option.map_some, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_imp_iff]
    · exact fun _ => rfl
    rintro ⟨e, rfl⟩
    simp only [Option.bind_some, Option.elim, HSS.XDR.lms_signature, List.nil_append]
    rcases Rfc8554.HSS.parseSignature .. with _ | ⟨last, _ | _⟩ <;> try rfl
    refine .trans ?_ (chain (fun key x => Rfc8554.LMS.verify table1 table2 key x.1 x.2 x.2.2)
      (fun key => Rfc8554.LMS.verify table1 table2 key last message h) (fun _ => rfl) (fun _ => rfl) xs _)
    simp only [Option.bind_some, Fin.getElem_fin, Vector.getElem_map, ne_eq, not_true, ↓reduceIte, LMS.verify (h := h)]
    have := forIn_finRange v (pub.drop 4) fun x key => if !Rfc8554Second.LMS.verify (table1.map ots) (table2.map lms) key x.2 x.1
      then none else some (.yield x.2)
    rw [e, List.forIn_map] at this
    simp only [fun key (x : Signed) => LMS.verify table1 table2 key x.2.val x.1 x.2.2] at this
    rw [← this]; rfl
  · intro _ S xs
    unfold parseOne
    rcases Rfc8554.HSS.parseSignature table1 table2 S with _ | ⟨sig, S⟩
    · rfl
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases Rfc8554.HSS.parsePublicKey table2 S <;> rfl

end Standards.Rfc8554Second.Agree
