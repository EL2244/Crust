import Theorems.Rfc9591
import Theorems.Rfc9591Second.Mathematics

/-! The two texts of RFC 9591 define the same functions on the elements of the group, once the names of errors are
forgotten. The texts represent elements differently, and two values correspond if they have one logarithm. -/
namespace Standards.Rfc9591Second.Agree
open Rfc9591 Mathematics Rfc9591Second.Group

/-- The part of a group of the first text that depends on how elements are represented. -/
structure Elements (S : Suite) where
  Element : Type
  add : Element → Element → Element
  neg : Element → Element
  equal : Element → Element → Bool
  (Identity B : Element)
  ScalarMult : Element → S.Scalar → Element
  SerializeElement : Element → Option (Vector Byte S.Ne)
  DeserializeElement : Vector Byte S.Ne → Option Element

/-- The ciphersuite with these elements and with the scalars and hash functions of `S`. -/
abbrev ciphersuite (S : Suite) (X : Elements S) : Ciphersuite where
  Order := S.p
  Ne := S.Ne
  Ns := S.Ns
  SerializeScalar := serializeScalar
  DeserializeScalar buf := (deserializeScalar buf).toOption
  H1 m := (S.scalar .rho m).toOption
  H2 m := (S.scalar .chal m).toOption
  H3 m := (S.scalar .nonce m).toOption
  digestLength := S.Nh
  H4 m := (S.digest "msg" m).toOption
  H5 m := (S.digest "com" m).toOption
  __ := X

/-- Both representations have logarithms, and they serialize alike. -/
structure Link (S : Suite) (X : Elements S) where
  log : S.Element → S.Scalar → Prop
  log' : X.Element → S.Scalar → Prop
  second : Logarithm S.toGroup log
  first : (ciphersuite S X).Lawful log'
  name {A A' a} : log A a → log' A' a → S.name A = X.SerializeElement A'

variable {S : Suite} {X : Elements S} (k : Link S X)

local notation "𝔾" => ciphersuite S X

def Link.Rel (A : S.Element) (A' : X.Element) : Prop := ∃ a, k.log A a ∧ k.log' A' a

def Link.Entry (c : Commitment S.toGroup) (c' : Rfc9591.Commitment 𝔾) : Prop :=
  c.id = c'.1 ∧ k.Rel c.D c'.2.1 ∧ k.Rel c.E c'.2.2

variable {k}

/-! ## Functions of scalars -/

theorem nonce_generate (sk random) : (S.nonce sk random).toOption = Rfc9591.nonce_generate 𝔾 sk random := by
  simp [Suite.nonce, Rfc9591.nonce_generate]

theorem binding_factor_for_participant (B i) :
    (factorIn B i).toOption = Rfc9591.binding_factor_for_participant 𝔾 B i := by
  rw [binding_factor_for_participant_eq, factorIn, toOption_orError]

private theorem toList_mapM {α β : Type} {n} (f : α → Option β) (x : Vector α n) :
    Vector.toList <$> x.mapM f = x.toList.mapM f := by
  have := congrArg (Array.toList <$> ·) (Vector.toArray_mapM (f := f) (xs := x))
  rw [Functor.map_map, Array.toList_mapM] at this; exact this

theorem validateShares {n} (received : Vector (Vector Byte S.Ns) n) :
    ((received.toList.map (·.toList)).mapM deserializeScalar).toOption =
      (Rfc9591.validateShares 𝔾 received).map (·.toList) := by
  simp [Rfc9591.validateShares, List.mapM_map, Function.comp_def, ← Option.map_eq_map, toList_mapM]

theorem threshold (T : Rfc9591Second.Threshold S.p) : Rfc9591.Threshold 𝔾 T.min T.max := T.bounds

theorem selection {T : Rfc9591Second.Threshold S.p} {l} (h : T.Admits (G := S.toGroup) l) :
    Selection T.min l.length T.max := ⟨h.1, h.2.1⟩

theorem identifiers (T : Rfc9591Second.Threshold S.p) :
    Vector.ofFn (T.identifier (G := S.toGroup)) = Rfc9591.identifiers 𝔾 T.max T.bounds.2.2 := rfl

theorem rejectionSampling (random result) :
    Rfc9591.rejectionSampling 𝔾 random = some result ↔ ∃ k, S.Sampled random k result := by
  have (x : RBG S.Ns) : (x.map (𝔾).DeserializeScalar = result.map some ↔ S.attempt x = some result) ∧
      (x.map (𝔾).DeserializeScalar = some none ↔ S.attempt x = none) := by
    cases x <;> cases result <;> simp [attempt]
  refine rejectionSampling_eq_some.trans (exists_congr fun k => ?_)
  simp only [Sampled, zero_add, this, and_comm]

theorem closeToPower (b) : S.Close b ↔ CloseToPower S.p b := .rfl

theorem withoutRejection (b random) (h : S.Close b) :
    S.withoutRejection random = Rfc9591.withoutRejection 𝔾 b random h := rfl

variable [GF.OddPrime S.p]

theorem length : S.wideLen = Rfc9591.l 𝔾 := by
  have := GF.OddPrime.two_lt (p := S.p)
  simp only [wideLen, Sec1.clog2, if_no (show ¬S.p ≤ 1 by omega)]; rfl

theorem wideReduction (random) : S.wide .big random = Rfc9591.wideReduction 𝔾 (random.map (·.cast length)) := by
  cases random <;> rfl

theorem derive_interpolating_value (L : List S.NonZeroScalar) (i) :
    (lagrange (L.map (·.val)) i.val).toOption = Rfc9591.derive_interpolating_value 𝔾 L i := by
  simp only [derive_interpolating_value_eq, lagrange, toOption_ite, toOption_pure, toOption_throw,
    List.mem_map_of_injective Subtype.val_injective, List.nodup_map_iff Subtype.val_injective]
  split
  · rename_i h
    rw [← List.map_erase Subtype.val_injective, List.map_map, ← List.prod_toFinset _ (h.2.erase i), h.2.erase_eq_filter]
    exact congrArg some (Finset.prod_congr (by ext; simp [and_comm]) fun _ _ => rfl)
  · rfl

theorem polynomial_evaluate (a : List S.Scalar) (x) : evaluate a x = Rfc9591.polynomial_evaluate 𝔾 x a := by
  simp [evaluate_eq, Mathematics.polynomial, polynomial_evaluate_eq, Polynomial.eval_finsetSum]

theorem polynomial_interpolate_constant (points : List (Rfc9591.Share 𝔾)) :
    (interpolate (points.map fun P => (P.1.val, P.2))).toOption = Rfc9591.polynomial_interpolate_constant 𝔾 points := by
  simp only [polynomial_interpolate_constant_eq, interpolate, ← derive_interpolating_value, toOption_map, toOption_mapM,
    toOption_bind, toOption_pure, List.mapM_map, List.map_map, Function.comp_def, ← List.sum_eq_foldl, Option.map_eq_bind]

theorem secret_share_combine (T : Rfc9591Second.Threshold S.p) (points : List (Rfc9591.Share 𝔾)) :
    (T.combine (G := S.toGroup) (points.map fun P => (P.1.val, P.2))).toOption =
      Rfc9591.secret_share_combine 𝔾 T.min points := by
  simp only [Threshold.combine, Rfc9591.secret_share_combine, toOption_ite, polynomial_interpolate_constant (X := X),
    List.length_map, ← not_le]
  by_cases h : T.min ≤ points.length <;> simp [h]

theorem secret_share_shard (T : Rfc9591Second.Threshold S.p) (s a) :
    ((T.shares (G := S.toGroup) (T.polynomial s a)).map fun x => (x.id, x.sk), T.polynomial s a) =
      Rfc9591.secret_share_shard 𝔾 T.max T.min s a T.bounds := by
  simp only [Threshold.shares, Rfc9591.secret_share_shard, ← identifiers, Vector.map_ofFn, Function.comp_def,
    polynomial_evaluate (X := X)]
  rfl

/-! ## Elements -/

omit [GF.OddPrime S.p] in
theorem identity : k.Rel S.I (𝔾).Identity := ⟨0, k.second.I, k.first.identity⟩

theorem ScalarBaseMult (a) : k.Rel (base a) ((𝔾).ScalarBaseMult a) := ⟨a, log_base k.second a, k.first.baseMult a⟩

/-- A sum with two terms gives addition and `ScalarMult`. -/
theorem add_ScalarMult {A A' C C'} (hA : k.Rel A A') (hC : k.Rel C C') (c) :
    k.Rel (Sum.value [(1, A), (c, C)]) (X.add A' (X.ScalarMult C' c)) :=
  let ⟨_, h, h'⟩ := hA; let ⟨_, e, e'⟩ := hC
  ⟨_, by simpa using log_value k.second (s := [(1, A), (c, C)]) (.cons h (.cons e .nil)), k.first.add h' (k.first.mul c e')⟩

theorem neg {A A'} (h : k.Rel A A') : k.Rel (Sum.value [(-1, A)]) (X.neg A') :=
  let ⟨_, h, h'⟩ := h; ⟨_, by simpa using log_value k.second (s := [(-1, A)]) (.cons h .nil), k.first.neg h'⟩

omit [GF.OddPrime S.p] in
theorem equal {A A' C C'} (hA : k.Rel A A') (hC : k.Rel C C') : Same A C ↔ X.equal A' C' :=
  let ⟨_, h, h'⟩ := hA; let ⟨_, e, e'⟩ := hC
  (k.second.name_inj h e).trans (k.first.equal h' e').symm

omit [GF.OddPrime S.p] in
theorem SerializeElement {A A'} (h : k.Rel A A') : (serializeElement A).toOption = X.SerializeElement A' :=
  let ⟨_, h, h'⟩ := h; (toOption_orError ..).trans (k.name h h')

theorem DeserializeElement (buf : Vector Byte S.Ne) :
    Option.Rel k.Rel (deserializeElement buf.toList).toOption (X.DeserializeElement buf) := by
  have : (deserializeElement buf.toList).toOption = S.named buf := by
    simp [deserializeElement, show Standards.first S.Ne buf.toList _ = buf from Vector.toList_inj.1 (by simp)]
  rw [this]
  cases e : S.named buf with
  | some A =>
    obtain ⟨n, a, h⟩ := k.second.named e
    obtain ⟨A', e', h'⟩ := k.first.deserialize_serialize (k.first.baseMult a) ((k.name h (k.first.baseMult a)).symm.trans n)
    exact (show X.DeserializeElement buf = some A' from e') ▸ .some ⟨a, h, h'⟩
  | none =>
    cases e' : X.DeserializeElement buf with
    | none => exact .none
    | some A' =>
      obtain ⟨⟨a, h'⟩, n⟩ := k.first.deserialize e'
      simpa [e] using k.second.named_name (log_base k.second a) ((k.name (log_base k.second a) h').trans n)

omit [GF.OddPrime S.p] in
theorem compute_challenge {R R' PK PK'} (hR : k.Rel R R') (hPK : k.Rel PK PK') (msg) :
    (S.challenge R PK msg).toOption = Rfc9591.compute_challenge 𝔾 R' PK' msg := by
  simp [Suite.challenge, Suite.challengeOf, Rfc9591.compute_challenge, SerializeElement hR, SerializeElement hPK]

theorem commit (sk r₁ r₂ i) : Option.Rel (fun n (n', c') => (n.d, n.e) = n' ∧ k.Entry (n.commitment i) (i, c'))
    (S.nonces sk r₁ r₂).toOption (Rfc9591.commit 𝔾 sk r₁ r₂) := by
  simp only [Suite.nonces, Rfc9591.commit, toOption_bind, nonce_generate (X := X)]
  cases Rfc9591.nonce_generate 𝔾 sk r₁ <;> cases Rfc9591.nonce_generate 𝔾 sk r₂ <;> constructor
  exact ⟨rfl, rfl, ScalarBaseMult _, ScalarBaseMult _⟩

omit [GF.OddPrime S.p] in
theorem encodeSignature {R R'} (h : k.Rel R R') (z) :
    (Rfc9591Second.encodeSignature (R, z)).toOption = Rfc9591.encodeSignature 𝔾 (R', z) := by
  simp [Rfc9591Second.encodeSignature, Rfc9591.encodeSignature, SerializeElement h, Option.map_eq_bind]

theorem prime_order_sign (msg sk r) : Option.Rel (fun s s' => k.Rel s.1 s'.1 ∧ s.2 = s'.2)
    (S.schnorrSign msg sk (some r)).toOption (Rfc9591.prime_order_sign 𝔾 msg sk r) := by
  have : Rfc9591.prime_order_sign 𝔾 msg sk r = (Rfc9591.compute_challenge 𝔾 ((𝔾).ScalarBaseMult r)
      ((𝔾).ScalarBaseMult sk) msg).bind fun c => some ((𝔾).ScalarBaseMult r, r + c * sk) := by
    simp [Rfc9591.prime_order_sign, Rfc9591.compute_challenge, Option.bind_assoc]
  simp only [this, Suite.schnorrSign, toOption_bind, toOption_orError, Option.bind_some,
    compute_challenge (ScalarBaseMult (k := k) r) (ScalarBaseMult sk)]
  cases Rfc9591.compute_challenge .. <;> constructor
  exact ⟨ScalarBaseMult _, rfl⟩

theorem prime_order_verify {R R' PK PK'} (hR : k.Rel R R') (hPK : k.Rel PK PK') (msg z) :
    (S.schnorrVerify msg (R, z) PK).toOption = Rfc9591.prime_order_verify 𝔾 msg (R', z) PK' := by
  have := compute_challenge hR hPK msg
  obtain ⟨r, hR, hR'⟩ := hR; obtain ⟨s, hs, hs'⟩ := hPK
  rw [schnorrVerify_eq k.second hR hs, prime_order_verify_eq k.first hR' hs', toOption_map, this]

include k in
/-- 6.2, 6.4, 6.5: an input that does not decode is invalid. -/
theorem decodeSignature (prime : S.point = S.named ∧ S.cofactor = 1) (PK msg sig) : (S.verify PK msg sig).toOption =
    match Rfc9591.decodeSignature 𝔾 sig, X.DeserializeElement PK with
    | some sig, some PK => Rfc9591.prime_order_verify 𝔾 msg sig PK
    | _, _ => some false := by
  have named (buf : Vector Byte S.Ne) : Option.Rel k.Rel (S.named buf) (X.DeserializeElement buf) := by
    simpa [deserializeElement, show Standards.first S.Ne buf.toList _ = buf from Vector.toList_inj.1 (by simp)]
      using DeserializeElement (k := k) buf
  have hR := named (Standards.first S.Ne sig.toList); have hA := named PK
  simp only [verify_eq k.second prime, Rfc9591.decodeSignature, toList_first, List.take_of_length_le
    (show (sig.toList.drop S.Ne).length ≤ S.Ns by simp)]
  generalize S.named _ = a, X.DeserializeElement _ = b at hR
  generalize S.named PK = c, X.DeserializeElement PK = d at hA
  cases hR <;> cases hA <;> cases deserializeScalar _ <;> try rfl
  rename_i hR _ _ hA _; exact prime_order_verify hR hA ..

/-! ## Lists of commitments -/

section
variable {l : List (Commitment S.toGroup)}
omit [GF.OddPrime S.p]

private theorem ids {L} (hl : List.Forall₂ k.Entry l L) : l.map (·.id) = L.map (·.1) := by
  induction hl with
  | nil => rfl
  | cons h _ ih => simp [h.1, ih]

theorem ascending {L} (hl : List.Forall₂ k.Entry l L) : Rfc9591Second.Ascending l ↔ Rfc9591.Ascending 𝔾 L := by
  have := congrArg (List.Pairwise fun a b : S.NonZeroScalar => a.val.val ≤ b.val.val) (ids hl)
  rw [List.pairwise_map, List.pairwise_map] at this
  exact iff_of_eq this

theorem participants_from_commitment_list {L : CommitmentList 𝔾} (hl : List.Forall₂ k.Entry l L.val) :
    Rfc9591Second.identifiers l = Rfc9591.participants_from_commitment_list 𝔾 L := by
  rw [participants_from_commitment_list_eq]; exact ids hl

theorem encode_group_commitment_list {L : CommitmentList 𝔾} (hl : List.Forall₂ k.Entry l L.val) :
    (encodeAll l).toOption = Rfc9591.encode_group_commitment_list 𝔾 L := by
  rw [encode_group_commitment_list_eq, encodeAll, toOption_map, toOption_mapM]
  generalize L.val = L at hl
  induction hl with
  | nil => rfl
  | @cons c c' l L h _ ih =>
    simp only [List.mapM_cons, Commitment.encode, toOption_bind, toOption_pure, SerializeElement h.2.1,
      SerializeElement h.2.2, h.1] at ih ⊢
    revert ih
    cases X.SerializeElement c'.2.1 <;> cases X.SerializeElement c'.2.2 <;> try exact fun _ => rfl
    cases List.mapM (m := Option) _ l <;> cases List.mapM (m := Option) _ L <;> simp

end

theorem compute_group_commitment {l} {L : CommitmentList 𝔾} (hl : List.Forall₂ k.Entry l L.val) (B) : Option.Rel k.Rel
    ((groupCommitment l (factorIn B)).toOption.map Sum.value) (Rfc9591.compute_group_commitment 𝔾 L B) := by
  simp only [compute_group_commitment_eq, groupCommitment, factorIn, toOption_map, toOption_mapM, toOption_bind,
    toOption_pure, toOption_orError, Option.map_map]
  suffices ∀ (I : (𝔾).Element) a, k.log' I a → Option.Rel (fun A A' => ∃ r, k.log A r ∧ k.log' A' (a + r)) _
      (Option.map (fun x => List.foldl _ I x) _) by
    have := this _ _ k.first.identity
    simp only [zero_add] at this; exact this
  intro I a start
  generalize L.val = L at hl
  induction hl generalizing I a with
  | nil => exact .some ⟨0, k.second.I, by simpa using start⟩
  | @cons c c' l L h _ ih =>
    obtain ⟨e, ⟨d, hd, hd'⟩, b, hb, hb'⟩ := h
    simp only [List.mapM_cons, e]
    rcases B.lookup c'.1 with _ | ρ
    · exact .none
    have := ih _ _ (k.first.add (k.first.add start hd') (k.first.mul ρ hb'))
    revert this
    cases List.mapM (m := Option) _ l <;> cases List.mapM (m := Option) _ L <;> rintro (⟨r, hr, hr'⟩ | _)
    · exact .none
    · exact .some ⟨_, k.second.add (k.second.times 1 hd) (k.second.add (k.second.times ρ hb) hr), by
        simpa [add_assoc] using hr'⟩

/-! ## Sessions -/

private theorem mapM_congr {α β : Type} {f g : α → Option β} {l : List α} (h : ∀ a ∈ l, f a = g a) :
    l.mapM f = l.mapM g := by
  induction l <;> simp_all

section
variable {σ : Session S} {PK : X.Element} {L : CommitmentList (ciphersuite S X)} (hPK : k.Rel σ.PK PK)
  (hl : List.Forall₂ k.Entry σ.commitments L.val)
include hPK hl

omit [GF.OddPrime S.p] in
theorem compute_binding_factors : σ.factors.toOption = Rfc9591.compute_binding_factors 𝔾 PK L σ.msg := by
  have : σ.factors.toOption = σ.transcript.toOption.bind fun t => (Rfc9591Second.identifiers σ.commitments).mapM
      fun i => (S.scalar .rho (t ++ serializeScalar i.val).toList).toOption.map (i, ·) := by
    simp only [Session.factors, Session.factor, toOption_bind, toOption_mapM, toOption_pure, toOption_ite]
    cases σ.transcript.toOption
    · rfl
    · exact mapM_congr fun i hi => by simp [hi, Option.map_eq_bind]
  simp only [this, compute_binding_factors_eq, Session.transcript, toOption_bind, toOption_pure, SerializeElement hPK,
    encode_group_commitment_list hl, Rfc9591Second.identifiers, ids hl, List.mapM_map, Option.bind_assoc,
    Option.bind_eq_bind, Function.comp_def, Option.bind_some]

theorem aggregate {n} (shares : Vector S.Scalar n) : Option.Rel (fun s s' => k.Rel s.1 s'.1 ∧ s.2 = s'.2)
    (σ.aggregate shares.toList).toOption (Rfc9591.aggregate 𝔾 L σ.msg PK shares) := by
  simp only [aggregate_eq, Session.aggregate, toOption_bind, R_eq, compute_binding_factors hPK hl]
  rcases Rfc9591.compute_binding_factors .. with _ | B
  · exact .none
  have := compute_group_commitment hl B
  simp only [Option.bind_some, Option.bind_eq_bind]
  generalize Option.map _ _ = a, Rfc9591.compute_group_commitment .. = b at this
  cases this <;> constructor
  exact ⟨‹_›, List.sum_eq_foldl⟩

theorem sign (me : Rfc9591Second.Share S.toGroup) (n) :
    (σ.sign me n).toOption = Rfc9591.sign 𝔾 me.id me.sk PK (n.d, n.e) σ.msg L := by
  simp only [Rfc9591.sign, Session.sign, Session.weight, toOption_bind, toOption_pure, R_eq,
    ← compute_binding_factors hPK hl, ← participants_from_commitment_list hl, ← derive_interpolating_value,
    ← binding_factor_for_participant]
  rcases e : σ.factors.toOption with _ | B
  · cases (σ.factor me.id).toOption <;> rfl
  have := compute_group_commitment hl B
  simp only [factor_eq e, Option.bind_some, Option.bind_eq_bind]
  generalize Option.map _ _ = a, Rfc9591.compute_group_commitment .. = b at this
  cases (factorIn B me.id).toOption <;> cases this <;> try rfl
  simp only [Option.bind_some, compute_challenge ‹_› hPK]
  cases Rfc9591.compute_challenge .. <;> cases Except.toOption _ <;> try rfl
  exact congrArg some (by ring)

theorem verify_signature_share {c c'} (hc : k.Entry c c') {A A'} (hA : k.Rel A A') (z) :
    (σ.verifyShare c A z).toOption = Rfc9591.verify_signature_share 𝔾 c'.1 A' c'.2 z L PK σ.msg := by
  obtain ⟨e, ⟨d, hd, hd'⟩, b, hb, hb'⟩ := hc
  obtain ⟨a, ha, ha'⟩ := hA
  rw [verifyShare_eq k.second σ (n := ⟨d, b⟩) hd hb ha, toOption_map, sign hPK hl, ← e]
  exact (verify_signature_share_eq k.first ha' hd' hb' ..).symm

end

/-- 5.2: the validation and the signature share together. -/
theorem validateCommitmentList {PK PK'} (hPK : k.Rel PK PK') (msg) (me : Rfc9591Second.Share S.toGroup) (n)
    (received : List (Vector Byte S.Ns × Vector Byte S.Ne × Vector Byte S.Ne)) :
    (Session.receive PK msg (received.map fun (i, D, E) => (i, D, E)) >>= (·.respond me (some n))).toOption =
      (Rfc9591.validateCommitmentList 𝔾 me.id ((𝔾).ScalarBaseMult n.d, (𝔾).ScalarBaseMult n.e) received).bind fun L =>
        (Rfc9591.sign 𝔾 me.id me.sk PK' (n.d, n.e) msg L).map fun z => (serializeScalar z, none) := by
  simp only [Session.receive, Rfc9591.validateCommitmentList, toOption_bind, toOption_mapM, List.mapM_map,
    Option.bind_eq_bind, Option.bind_assoc]
  generalize e : List.mapM (m := Option) _ received = a
  generalize e' : List.mapM (m := Option) _ received = b
  have : Option.Rel (List.Forall₂ k.Entry) a b := by
    subst e e'
    induction received with
    | nil => exact .some .nil
    | cons x l ih =>
      obtain ⟨i, D, E⟩ := x
      have hD := DeserializeElement (k := k) D; have hE := DeserializeElement (k := k) E
      simp only [List.mapM_cons, Function.comp_def, toOption_bind] at ih ⊢
      generalize List.mapM (m := Option) _ l = a at ih ⊢
      generalize List.mapM (m := Option) _ l = b at ih ⊢
      rcases (deserializeScalar i.toList).toOption with _ | i
      · exact .none
      by_cases h : i = 0
      · simp [h]
      simp only [Option.bind_some, h, ne_eq, not_false_eq_true, dite_true, dite_false, toOption_bind]
      generalize (deserializeElement D.toList).toOption = a, X.DeserializeElement D = b at hD ⊢
      generalize (deserializeElement E.toList).toOption = a, X.DeserializeElement E = b at hE ⊢
      cases hD <;> cases hE <;> cases ih <;> constructor
      exact .cons ⟨rfl, ‹_›, ‹_›⟩ ‹_›
  clear e e'
  obtain ⟨hl⟩ | _ := this
  swap; · rfl
  rename_i l L
  have own : (∃ c ∈ l, c.id = me.id ∧ Same c.D (base n.d) ∧ Same c.E (base n.e)) ↔ L.any fun (i, comm) =>
      i = me.id && X.equal comm.1 ((𝔾).ScalarBaseMult n.d) && X.equal comm.2 ((𝔾).ScalarBaseMult n.e) := by
    induction hl with
    | nil => simp
    | cons h _ ih =>
      simp only [List.mem_cons, exists_eq_or_imp, ih, List.any_cons, Bool.or_eq_true, Bool.and_eq_true, h.1,
        equal h.2.1 (ScalarBaseMult _), equal h.2.2 (ScalarBaseMult _), decide_eq_true_eq, and_assoc]
  by_cases h : Rfc9591Second.Ascending l
  · have h' := (ascending hl).1 h
    simp only [Option.bind_some, dif_yes h, dif_yes h', toOption_pure, Session.respond, toOption_bind, toOption_orError,
      toOption_ite, Nonces.commitment, own, sign (σ := ⟨PK, msg, l, h⟩) (L := ⟨L, h'⟩) hPK hl]
    split <;> rename_i c
    · exact .trans (by simp [Option.map_eq_bind]) (congrArg (Option.bind · _) (if_yes c (some ()) none).symm)
    · exact (congrArg (Option.bind · _) (if_no c (some ()) none)).symm
  · simp [dif_no h, dif_no (mt (ascending hl).2 h)]

/-! ## The trusted dealer -/

variable {T : Rfc9591Second.Threshold S.p}

theorem vss_commit (f : Vector S.Scalar T.min) (j : Fin T.min) :
    k.Rel (vssCommit (G := S.toGroup) f)[j] (Rfc9591.vss_commit 𝔾 T.min f)[j] := by
  simpa [vssCommit, Rfc9591.vss_commit] using ScalarBaseMult _

section
variable {A : Vector S.Element T.min} {A' : Vector X.Element T.min} (h : ∀ j : Fin T.min, k.Rel A[j] A'[j])
include h

omit [GF.OddPrime S.p] in
private theorem logs : ∃ f : Vector S.Scalar T.min, List.Forall₂ k.log A.toList f.toList ∧
    ∀ j : Fin T.min, k.log' A'[j] f[j] := by
  choose f hf hf' using h
  exact ⟨.ofFn f, List.forall₂_of_length_eq_of_get (by simp) fun i h _ => by simpa using hf ⟨i, by simpa using h⟩,
    by simpa using hf'⟩

theorem vss_verify (share : Rfc9591Second.Share S.toGroup) :
    vssVerify T share A = Rfc9591.vss_verify 𝔾 T.min (share.id, share.sk) A' := by
  obtain ⟨f, hf, hf'⟩ := logs h
  rw [Bool.eq_iff_iff, vssVerify_iff k.second hf, vss_verify_iff k.first hf', ← polynomial_evaluate, evaluate_eq]

theorem derive_group_info : let (PK, keys) := Rfc9591.derive_group_info 𝔾 T.max T.min A' T.bounds
    k.Rel (T.groupInfo A).PK PK ∧ ∀ i : Fin T.max, k.Rel (T.groupInfo A).keys[i] keys[i] := by
  obtain ⟨f, hf, hf'⟩ := logs h
  refine ⟨h ⟨0, T.bounds.1⟩, fun i => ⟨_, log_keys k.second hf i, ?_⟩⟩
  simpa [← identifiers, ← polynomial_evaluate, evaluate_eq] using (derive_group_info_log k.first hf' T.bounds).2 i

end

theorem trusted_dealer_keygen (s a) : let (shares, PK, A) := Rfc9591.trusted_dealer_keygen 𝔾 T.max T.min s a T.bounds
    ∃ D, T.deal (G := S.toGroup) s (a.map some) = .ok D ∧ D.shares.map (fun x => (x.id, x.sk)) = shares ∧
      k.Rel D.PK PK ∧ ∀ j : Fin T.min, k.Rel D.commitment[j] A[j] := by
  have : (a.map some).mapM (orError .noRandomness) = .ok a := by
    simpa [Vector.mapM_map, Function.comp_def, orError, pure, Except.pure] using Vector.mapM_pure (m := Except Error) (xs := a) id
  exact ⟨_, by rw [Threshold.deal, this]; rfl, congrArg (·.1) (secret_share_shard T s a),
    ⟨s, log_base k.second s, (trusted_dealer_keygen_spec k.first s a T.bounds).1⟩, vss_commit _⟩

end Standards.Rfc9591Second.Agree
