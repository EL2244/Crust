import Theorems.Rfc8554.Hierarchy

/-! What the verifiers accept. -/
namespace Standards.Rfc8554
open LMOTS (n p)
open LMS (m h)

/-- `S` has the typecode `t` at byte `i`. -/
def HasType (S : Bytes) (i : Nat) (t : Typecode) : Prop := (S.drop i).take 4 = u32str t

private theorem hasType {S : Bytes} {i t h} (e : strTou32 (first 4 (S.drop i) h) = t) : HasType S i t := by
  subst e; rw [HasType, u32str_strTou32]; rfl

theorem LMOTS.verify_valid {table1 pub S message hm} (h : LMOTS.verify table1 pub S message hm = VALID) :
    ∃ O, table1.find? (·.type = O.type) = some O ∧ HasType pub 0 O.type ∧ pub.length = 24 + O.n ∧ HasType S 0 O.type ∧
      S.length = 4 + O.n * (O.p + 1) := by
  simp only [LMOTS.verify, Id.run, LMOTS.candidate_eq] at h
  repeat' split at h
  all_goals try cases h
  rename_i O hO _ _ _ hS _
  repeat' split at hS
  all_goals try cases hS
  exact ⟨O, (find?_type hO).symm ▸ hO, hasType (find?_type hO).symm, by omega, hasType ‹_›, ‹_›⟩

theorem LMS.verify_valid {table1 table2 pub S message hm} (hv : LMS.verify table1 table2 pub S message hm = VALID) :
    ∃ P O, HSS.Level.Registered table1 table2 ⟨P, O⟩ ∧ HasType pub 0 P.type ∧ HasType pub 4 O.type ∧ pub.length = 24 + P.m ∧
      HasType S 4 O.type ∧ HasType S (8 + O.n * (O.p + 1)) P.type ∧
      S.length = 12 + O.n * (O.p + 1) + P.m * P.h ∧ natOfBytesBE (S.take 4) < 2 ^ P.h := by
  simp only [LMS.verify, Id.run] at hv
  repeat' split at hv
  all_goals try cases hv
  rename_i P hP _ _ _ hS _
  simp only [LMS.candidate, Option.bind_eq_bind] at hS
  split at hS; · cases hS
  split at hS; · cases hS
  rename_i a
  obtain ⟨O, hO, hS⟩ := Option.bind_eq_some_iff.1 hS
  repeat' split at hS
  all_goals try cases hS
  rename_i b c
  have := find?_type hO
  rw [val_strTou32, toList_first] at c
  exact ⟨P, O, ⟨(find?_type hO).symm ▸ hO, (find?_type hP).symm ▸ hP⟩, hasType (find?_type hP).symm,
    hasType (by rw [this]; exact (Decidable.not_not.1 a).symm), by omega, hasType this.symm,
    hasType (Decidable.not_not.1 b), by omega, by omega⟩

namespace HSS
variable {table1 : List LMOTS.ParameterSet} {table2 : List LMS.ParameterSet}

/-- 3.3: a signed public key. -/
abbrev Signed := Bytes × {pub : Bytes // pub.length < limit}

variable (table1 table2) in
/-- 6: each signature is valid under the key before it, and `last` signs the message. -/
def Chain (message last : Bytes) (hm : message.length < limit) (key : Bytes) : List Signed → Prop
  | [] => LMS.verify table1 table2 key last message hm = VALID
  | (sig, pub) :: rest => LMS.verify table1 table2 key sig pub pub.2 = VALID ∧ Chain message last hm pub rest

private theorem strTou32_eq {S : Bytes} {i t} (e : HasType S i t) (R h) : strTou32 (first 4 ((S ++ R).drop i) h) = t := by
  have := congrArg List.length e
  simp at this
  rw [first_eq (v := u32str t) (by rwa [List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega)]), strTou32_u32str]

private theorem parse_valid {key sig msg hm} (h : LMS.verify table1 table2 key sig msg hm = VALID) (R) :
    parseSignature table1 table2 (sig ++ R) = some (sig, R) ∧
      ∃ hk, parsePublicKey table2 (key ++ R) = some (⟨key, hk⟩, R) := by
  obtain ⟨P, O, ⟨hO, hP⟩, a, -, b, c, d, e, -⟩ := LMS.verify_valid h
  have := LMS.bounds
  refine ⟨?_, by omega, ?_⟩
  · simp only [parseSignature, bytes, strTou32_eq c, hO, Option.bind_eq_bind, Option.bind_some]
    simp only [strTou32_eq d, hP, Option.bind_some]
    rw [dif_no (by simp; omega), dif_no (by simp; omega), dif_no (by simp; omega)]
    simp [← e]
  · have e (h') : strTou32 (first 4 (key ++ R) h') = P.type := strTou32_eq a R h'
    simp only [parsePublicKey, e, hP, Option.bind_eq_bind, Option.bind_some]
    rw [dif_no (by simp; omega), dif_no (by simp; omega)]
    simp [← b]

private theorem append_of_parse {S b} : (∀ {a}, parseSignature table1 table2 S = some (a, b) → S = a ++ b) ∧
    ∀ {a}, parsePublicKey table2 S = some (a, b) → S = a.val ++ b := by
  simp only [parseSignature, parsePublicKey, Option.bind_eq_bind, Option.dite_none_left_eq_some,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq]
  exact ⟨fun ⟨_, _, _, _, _, _, _, a, b⟩ => by simp [← a, ← b], fun ⟨_, _, _, _, a, b⟩ => by simp [← a, ← b]⟩

variable (table1 table2) in
/-- `k` signed public keys, and what follows them. -/
private def Parses : Nat → Bytes → List Signed → Bytes → Prop
  | 0, S, l, R => l = [] ∧ R = S
  | k + 1, S, l, R => ∃ sig S' pub S'' l', parseSignature table1 table2 S = some (sig, S') ∧
      parsePublicKey table2 S' = some (pub, S'') ∧ l = (sig, pub) :: l' ∧ Parses k S'' l' R

private theorem Parses.format {k S l R} (h : Parses table1 table2 k S l R) :
    l.length = k ∧ S = (l.map fun x => x.1 ++ x.2.val).flatten ++ R := by
  induction k generalizing S l with
  | zero => obtain ⟨rfl, rfl⟩ := h; simp
  | succ k ih =>
    obtain ⟨_, _, _, _, _, a, b, rfl, c⟩ := h
    obtain ⟨rfl, rfl⟩ := ih c
    simp [append_of_parse.1 a, (append_of_parse (table1 := table1)).2 b]

private theorem Chain.parses {message last hm key l} (h : Chain table1 table2 message last hm key l) :
    (∀ R, ∃ hk, parsePublicKey table2 (key ++ R) = some (⟨key, hk⟩, R)) ∧
      Parses table1 table2 l.length ((l.map fun x => x.1 ++ x.2.val).flatten ++ last) l last ∧
      parseSignature table1 table2 last = some (last, []) := by
  induction l generalizing key with
  | nil => exact ⟨fun R => (parse_valid h R).2, ⟨rfl, rfl⟩, by simpa using (parse_valid h []).1⟩
  | cons x l ih =>
    have ⟨a, b, c⟩ := ih h.2
    exact ⟨fun R => (parse_valid h.1 R).2, ⟨_, _, _, _, _, by simpa using (parse_valid h.1 _).1, (a _).2, rfl, b⟩, c⟩

private theorem forIn_parse {ι : Type} {f : ι → _ → Id (ForInStep (Option Bool × Bytes × List Signed))} {k : _ → Id Bool}
    (step : ∀ i S l, f i (none, S, l) = match parseSignature table1 table2 S with
      | some (sig, S') => match parsePublicKey table2 S' with
        | some (pub, S'') => pure (.yield (none, S'', l ++ [(sig, pub)]))
        | _ => pure (.done (some INVALID, S, l))
      | _ => pure (.done (some INVALID, S, l)))
    (stop : ∀ s, k (some INVALID, s) = INVALID) (is : List ι) (S acc) :
    forIn is (none, S, acc) f >>= k = VALID ↔
      ∃ l R, Parses table1 table2 is.length S l R ∧ k (none, R, acc ++ l) = VALID := by
  induction is generalizing S acc with
  | nil => simp [Parses, and_assoc]
  | cons i is ih =>
    simp only [List.forIn_cons, step, List.length_cons, Parses]
    repeat' split
    · rw [pure_bind, ih]; grind
    all_goals simp_all

private theorem forIn_chain {message last hm} {f : Signed → _ → Id (ForInStep (Option Bool × Bytes))} {k : _ → Id Bool}
    (step : ∀ x key, f x (none, key) = if LMS.verify table1 table2 key x.1 x.2 x.2.2 ≠ VALID
      then pure (.done (some INVALID, key)) else pure (.yield (none, x.2.val)))
    (stop : ∀ s, k (some INVALID, s) = INVALID)
    (done : ∀ key, k (none, key) = LMS.verify table1 table2 key last message hm) (l key) :
    forIn l (none, key) f >>= k = VALID ↔ Chain table1 table2 message last hm key l := by
  induction l generalizing key with
  | nil => simp [Chain, done]
  | cons x l ih => rw [List.forIn_cons, step, Chain]; split <;> simp_all

/-- 3.3, 6, 9: a signature is valid if and only if it has the format of 3.3, with as many levels as the public key
names and nothing after it, and all LMS signatures in it are valid. -/
theorem verify_iff {pub S message hm} : verify table1 table2 pub S message hm = VALID ↔
    ∃ (pub₀ : Bytes) (signed : List Signed) (last : Bytes) (_ : signed.length ≤ 7),
      pub = u32str (signed.length + 1) ++ pub₀ ∧
      S = u32str signed.length ++ (signed.map fun x => x.1 ++ x.2.val).flatten ++ last ∧
      Chain table1 table2 message last hm pub₀ signed := by
  have loops (h₁ : 4 ≤ pub.length) (h₂ : 4 ≤ S.length)
      (h : (strTou32 (first 4 S)).val + 1 = strTou32 (first 4 pub) ∧ (strTou32 (first 4 S)).val ≤ 7) :
      verify table1 table2 pub S message hm = VALID ↔ ∃ l R last, Parses table1 table2 (strTou32 (first 4 S)) (S.drop 4) l R ∧
        parseSignature table1 table2 R = some (last, []) ∧ Chain table1 table2 message last hm (pub.drop 4) l := by
    unfold verify
    rw [dif_no (by omega), if_no (by simp [Fin.lt_def]; omega), Id.run,
      forIn_parse (table1 := table1) (table2 := table2) (fun _ _ _ => by grind) fun _ => rfl, List.length_finRange]
    refine exists_congr fun l => exists_congr fun R => ?_
    simp only [List.nil_append, exists_and_left]
    split
    · rw [forIn_chain (fun _ _ => rfl) (fun _ => rfl) fun _ => rfl]; simp [*]
    · simp only [pure]; grind
  constructor
  · intro h
    have ⟨h₁, h₂⟩ : 4 ≤ pub.length ∧ 4 ≤ S.length := by
      unfold verify at h; split at h; · cases h
      omega
    have hL : (strTou32 (first 4 S)).val + 1 = strTou32 (first 4 pub) ∧ (strTou32 (first 4 S)).val ≤ 7 := by
      unfold verify at h
      rw [dif_no (by omega)] at h
      simp only [Id.run] at h
      split at h; · cases h
      rename_i e; change ¬(_ ∨ (strTou32 _).val > 7) at e; omega
    obtain ⟨l, R, last, a, b, c⟩ := (loops h₁ h₂ hL).1 h
    obtain ⟨e, a⟩ := a.format
    refine ⟨_, l, last, by omega, ?_, ?_, c⟩
    · simp only [e, hL.1, u32str_strTou32, toList_first, List.take_append_drop]
    · rw [append_of_parse.1 b, List.append_nil] at a
      simp only [e, u32str_strTou32, toList_first, List.append_assoc, ← a, List.take_append_drop]
  · rintro ⟨pub₀, l, last, hl, rfl, rfl, h⟩
    have e (x R h' h) : first 4 ((u32str x h').toList ++ R) h = u32str x h' := first_eq (by cut)
    refine (loops (by simp) (by simp) (by simp [e, hl])).2 ⟨l, last, last, ?_, h.parses.2.2, ?_⟩
    · simpa only [List.append_assoc, e, strTou32_u32str, List.drop_left' (Vector.length_toList ..)] using h.parses.2.1
    · simpa only [List.drop_left' (Vector.length_toList ..)] using h

end HSS

end Standards.Rfc8554
