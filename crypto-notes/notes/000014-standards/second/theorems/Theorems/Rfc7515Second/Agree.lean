import Theorems.Rfc7515Second.Syntax

/-! # RFC 7515: the two texts agree on creation and validation -/
namespace Standards.Rfc7515Second.Agree
open Format Given
open Rfc7515 (Implementation)
variable {α : Type} [Given]

/-! ## 5.1 -/

/-- The first text's operation refuses other names than ASCII strings, and agrees with the signer on these. -/
def SameSigner (W : Signer J) (sign : String → Bytes → IfEnds (Option Bytes)) : Prop :=
  ∀ h alg X, sign alg X = (ascii.read alg).elim (some none) fun a => (W a h X).run.map (·.toOption)

def operation (H : Headers J) (sign : String → Bytes → IfEnds (Option Bytes)) : Rfc7515.Operation :=
  ⟨H.protectedHeader, H.unprotectedHeader.val, sign⟩

theorem sign_eq {W sign} (same : SameSigner W sign) (H : Headers J) (payload) :
    Rfc7515.computeSignature I payload (operation H sign) =
      (H.sign W payload).run.map fun r => r.toOption.map signature := by
  have := joseHeader_bind (P := H.protectedHeader) (U := [H.unprotectedHeader]) (g := fun h => do
      Rfc7515.crit.produce Rfc7515.registered h H.unprotectedHeader.val
      Rfc7515.alg h) fun _ => rfl
  replace : (H.accept .producer).toOption >>= (fun h => Rfc7515.alg h.val) = _ := .trans (by
    simp only [Headers.accept, toOption_bind, bind_assoc, check_producer, toOption_pure, List.flatMap_singleton]; rfl) this
  simp only [List.flatMap_singleton] at this
  simp only [Rfc7515.computeSignature, operation, Headers.sign, signingInput_eq]
  erw [← this]
  rcases H.accept .producer with _ | h
  · rfl
  have := algorithm_eq h "alg"
  change _ = Rfc7515.alg h.val >>= _ at this
  change (match Rfc7515.alg h.val with | some alg => _ | _ => _) = Option.map _ (algorithm h >>= _ : Signing _).run
  rcases e : Rfc7515.alg h.val with _ | alg <;> rcases e' : algorithm h with _ | a <;>
    simp only [e, e', Except.toOption, Option.bind_eq_bind, Option.bind_none, Option.bind_some, reduceCtorEq] at this
  · rfl
  · simp only [same h, ← this]; rfl
  · simp only [same h, ← this, Option.elim]
    change _ = Option.map _ (W a h _ >>= _).run
    rw [ExceptT.run_bind]
    rcases (W a h _).run with _ | _ | _ <;> rfl

omit [Given] in
theorem mapM_iff {β γ : Type} {f : α → IfEnds (Option γ)} {g : α → Signing β} {φ : β → γ} {l : List α}
    (h : ∀ x ∈ l, f x = (g x).run.map fun r => r.toOption.map φ) (r) :
    (∃ a, l.mapM f = some a ∧ a.mapM id = some r) ↔ ∃ s, (l.mapM g).run = some (.ok s) ∧ r = s.map φ := by
  induction l generalizing r with
  | nil => simp [eq_comm, ExceptT.run_pure]
  | cons x l ih =>
    replace ih := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.mapM_cons, h x List.mem_cons_self, ExceptT.run_bind]
    rcases (g x).run with _ | _ | s
    · simp
    · simp [Option.bind_eq_some_iff, Except.toOption]
    · simp only [Option.map_some, Except.toOption, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, ExceptT.run_pure]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, e⟩
        simp only [List.mapM_cons, id, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at e
        obtain ⟨r, e, rfl⟩ := e
        obtain ⟨t, ht, rfl⟩ := (ih r).1 ⟨a, ha, e⟩
        exact ⟨s :: t, ⟨_, ht, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_ | t, ht, e⟩, rfl⟩ <;> cases e
        obtain ⟨a, ha, e⟩ := (ih _).2 ⟨t, ht, rfl⟩
        exact ⟨_, ⟨a, ha, rfl⟩, by simp [e]⟩

/-- The two texts create the same JWS. They differ only where one operation refuses and a later one does not end. -/
theorem create_iff (payload) (l : List ((Headers J × Signer J) × (String → Bytes → IfEnds (Option Bytes))))
    (same : ∀ x ∈ l, SameSigner x.1.2 x.2) (j₁) :
    Rfc7515.create I payload (l.map fun x => operation x.1.1 x.2) = some (some j₁) ↔
      ∃ j, (create payload (l.map (·.1))).run = some (.ok j) ∧ j₁ = jws j := by
  have := mapM_iff fun x hx => sign_eq (same x hx) x.1.1 payload
  simp only [Rfc7515.create, create, List.mapM_map, Function.comp_def, ExceptT.run_bind, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff]
  constructor
  · rintro ⟨a, ha, r, hr, rfl⟩
    obtain ⟨s, hs, rfl⟩ := (this r).1 ⟨a, ha, hr⟩
    exact ⟨_, ⟨_, hs, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨_ | s, hs, e⟩, rfl⟩ <;> cases e
    obtain ⟨a, ha, hr⟩ := (this _).2 ⟨s, hs, rfl⟩
    exact ⟨a, ha, _, hr, rfl⟩

theorem sign_headers {W : Signer J} {H : Headers J} {payload s} (e : (H.sign W payload).run = some (.ok s)) :
    s.toHeaders = H := by
  simp only [Headers.sign, ExceptT.run_bind, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨_ | _, -, e⟩ := e; · cases e
  obtain ⟨_ | _, -, e⟩ := Option.bind_eq_some_iff.1 e; · cases e
  obtain ⟨_ | _, -, e⟩ := Option.bind_eq_some_iff.1 e <;> cases e; rfl

theorem createCompact_eq {W sign} (same : SameSigner W sign) (P payload) :
    (createCompact P payload W).run.map (·.toOption) =
      (Rfc7515.create I payload [operation ⟨some P, .empty⟩ sign]).map (· >>= Rfc7515.JWS.compact) := by
  simp only [Rfc7515.create, List.mapM_cons, List.mapM_nil, sign_eq same, createCompact, ExceptT.run_bind]
  rcases e : (Headers.sign ⟨some P, .empty⟩ W payload).run with _ | _ | ⟨H, T⟩ <;> try rfl
  cases sign_headers e
  exact congrArg some (compact_write_eq ⟨P, payload, T⟩).symm

/-! ## 5.2 -/

/-- The first text's validator refuses other names than ASCII strings, and agrees with `W` on these. -/
def SameValidator (W : Validator J) (V : Rfc7515.Validator) : Prop :=
  ∀ (h : Object J) alg X T, V h.val alg X T = (ascii.read alg).any fun a => (W a h X T).isOk

variable {W : Validator J} {V : Rfc7515.Validator}

theorem validate_eq (same : SameValidator W V) (payload) (H : Headers J) (t) :
    Rfc7515.validateSignature I V payload
        ⟨H.protectedHeader.map fun P => Rfc7515.encodedHeader (some P), H.unprotectedHeader.val, t⟩ =
      (H.accept support).toOption >>= fun _ =>
        some ((Rfc7515.BASE64URL.decode t).any fun T => (Signed.validate support W payload ⟨H, T⟩).isOk) := by
  have P : (H.protectedHeader.map fun P => Rfc7515.encodedHeader (some P)).mapM Rfc7515.BASE64URL.decode =
      some (H.protectedHeader.map UTF8) ∧
      (H.protectedHeader.map UTF8).mapM Rfc7515.UTF8.decode = some H.protectedHeader := by
    have := (bijective_iff.1 utf8_bijective).1
    cases e : H.protectedHeader <;> simp [decode_eq_some, Rfc7515.encodedHeader]
    exact ⟨rfl, this _⟩
  have : (H.accept support).toOption >>= (fun h => some ((Rfc7515.BASE64URL.decode t).any fun T =>
      (Rfc7515.alg h.val).any fun alg => V h.val alg (signingInput H.protectedHeader payload) T)) = _ := .trans (by
    simp only [Headers.accept, toOption_bind, bind_assoc, check_support, toOption_pure, List.flatMap_singleton]; rfl)
    (joseHeader_bind (P := H.protectedHeader) (U := [H.unprotectedHeader]) (g := fun h => do
      Rfc7515.crit.process I Rfc7515.registered h H.unprotectedHeader.val
      return (Rfc7515.BASE64URL.decode t).any fun T =>
        (Rfc7515.alg h).any fun alg => V h alg (signingInput H.protectedHeader payload) T) fun _ => rfl)
  simp only [List.flatMap_singleton] at this
  simp only [Rfc7515.validateSignature, P, signingInput_eq, some_then]
  refine this.symm.trans (then_congr fun h e => congrArg some (congrArg (Option.any · _) (funext fun T => ?_)))
  simp only [Signed.validate, eq_ok.2 e, isOk_eq, toOption_bind, toOption_ok, some_then, algorithm_eq, same h, Rfc7515.alg]
  cases Rfc7515.Object.required .. <;> try rfl
  simp only [Option.any_some, some_then]; cases ascii.read _ <;> rfl

theorem validateCompact_eq (same : SameValidator W V) (r) :
    (validateCompact support W r).toOption.map (·, [true]) = Rfc7515.validate I V .compact r := by
  rcases e : compact.read r with _ | c
  · rw [validateCompact, e]
    refine (Option.eq_none_iff_forall_ne_some.2 fun x hx => ?_).symm
    simp only [Rfc7515.validate, Rfc7515.JWS.ofCompact, Option.bind_eq_bind, Option.bind_eq_some_iff] at hx
    obtain ⟨_, parts, hx⟩ := hx
    split at parts <;> cases parts
    next parts =>
    simp only [Rfc7515.JWS.validate, then_eq_some, List.mapM_cons, List.mapM_nil, guard_eq_some, Option.pure_def,
      Option.some.injEq] at hx
    obtain ⟨_, q, _, ⟨b, hx, _, rfl, rfl⟩, -, hb, -⟩ := hx
    obtain rfl := List.mem_singleton.1 hb
    simp only [Rfc7515.validateSignature, then_eq_some, Option.mapM_some, Option.map_eq_map, Option.map_eq_some_iff,
      Option.pure_def, Option.some.injEq, Option.any_eq_true] at hx
    obtain ⟨_, ⟨_, p, rfl⟩, _, u, -, -, -, -, -, -, _, t, -⟩ := hx
    simp only [Option.mapM_some, Option.map_eq_map, Option.map_eq_some_iff] at u
    obtain ⟨_, u, -⟩ := u
    simp [compact, comp, segments_eq, parts, p, q, t, length, first, utf8_eq, u] at e
  · simp only [validateCompact, e]
    rw [(compact_bijective ..).1 e]
    simp only [Rfc7515.validate, ofCompact_write, Rfc7515.JWS.validate, jws, signature, decode_eq_some.2 rfl, toOption_bind,
      toOption_require, some_then, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, validate_eq same,
      Option.any_some, Signed.validate]
    rcases Headers.accept .. with _ | h; · rfl
    simp only [isOk_eq, toOption_bind, toOption_ok, some_then]
    generalize (algorithm h).toOption >>= _ = x
    cases x <;> rfl

theorem element_eq (same : SameValidator W V) (payload) (e : Members J) :
    Rfc7515.Signature.ofMembers e >>= Rfc7515.validateSignature I V payload = (admit support e).toOption >>= fun _ =>
      some (require .malformed (Signed.members.read e) >>= Signed.validate support W payload).isOk := by
  have P := protected_read e
  have U := unprotected_read "header" e
  simp only [Rfc7515.Signature.ofMembers, admit, Signed.members, Headers.members, ← U, discard, toOption_bind,
    toOption_map, toOption_require, isOk_eq, required_eq, encoded_eq, Json.string, map_const, Function.comp]
  have T : Rfc7515.Object.required e "signature" Rfc7515.Json.octets? =
      Rfc7515.Object.required e "signature" Rfc7515.Json.string? >>= Rfc7515.BASE64URL.decode := (bind_assoc ..).symm
  rw [T]
  rcases Rfc7515.Object.required e "signature" Rfc7515.Json.string? with _ | t; · simp
  rcases (unprotected "header").read e with _ | U; · simp
  rcases eP : «protected».read e with _ | P' <;> rw [eP, eq_comm] at P
  · rcases ep : Rfc7515.Object.optional e "protected" Rfc7515.Json.string? with _ | p; · rfl
    rw [ep, some_then] at P
    simp [Rfc7515.validateSignature, ← Option.bind_assoc, show Option.bind _ _ = none from P]
  obtain ⟨p, hp, P⟩ := then_eq_some.1 P
  obtain rfl : p = P'.map fun P => Rfc7515.encodedHeader (some P) := by
    cases p <;> simp [Option.bind_eq_some_iff, decode_eq_some] at P
    · rw [← P]; rfl
    · obtain ⟨_, rfl, _, u, rfl⟩ := P
      rw [(utf8_bijective ..).1 u]; rfl
  rw [hp]
  refine (validate_eq same payload ⟨P', U⟩ t).trans ?_
  cases e : Headers.accept ⟨P', U⟩ support <;> cases e' : Rfc7515.BASE64URL.decode t <;> simp [e, e', isOk_eq]

theorem validateJSON_eq (same : SameValidator W V) (r) :
    (validateJSON support W r).toOption.map (Prod.map id (List.map (·.isOk))) =
      I.members (some r) >>= (fun m => Rfc7515.JWS.ofGeneral m <|> Rfc7515.JWS.ofFlattened m) >>= (·.validate I V) := by
  have split (m : Members J) : (Rfc7515.JWS.ofGeneral m <|> Rfc7515.JWS.ofFlattened m) = (do
      return ⟨← Rfc7515.Object.required m "payload" Rfc7515.Json.string?,
        ← elements "signatures" m >>= List.mapM Rfc7515.Signature.ofMembers⟩) := by
    rw [elements_eq]; split
    next h => simp [Rfc7515.JWS.ofGeneral, Rfc7515.JWS.ofFlattened, h]
    next h =>
      have : m.lookup "signatures" = none := by rwa [mem_names, Option.not_isSome_iff_eq_none] at h
      simp [Rfc7515.JWS.ofGeneral, Rfc7515.JWS.ofFlattened, h, Rfc7515.Object.required, this, Option.map_eq_bind,
        Option.bind_assoc]
  have outcomes (p) (l : List (Members J)) :
      l.mapM Rfc7515.Signature.ofMembers >>= List.mapM (Rfc7515.validateSignature I V p) =
      l.mapM (fun e => (admit support e).toOption) >>= fun _ => some ((l.map fun e =>
        require .malformed (Signed.members.read e) >>= Signed.validate support W p).map (·.isOk)) := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      have := element_eq same p e
      simp only [List.mapM_cons, List.map_cons]
      generalize l.mapM Rfc7515.Signature.ofMembers = x, l.mapM (fun e => (admit support e).toOption) = y,
        Rfc7515.Signature.ofMembers e = z, (admit support e).toOption = w at *
      cases x <;> cases y <;> cases z <;> cases w <;> simp_all
  have P (m : Members J) : (required "payload" encoded).read m =
      Rfc7515.Object.required m "payload" Rfc7515.Json.string? >>= Rfc7515.BASE64URL.decode := by
    rw [required_eq, encoded_eq]; exact (bind_assoc ..).symm
  simp only [validateJSON, members_eq, split, toOption_bind, toOption_require, toOption_ensure, toOption_pure, discard,
    map_const, Function.comp, toOption_map, toOption_mapM, P, Rfc7515.JWS.validate, bind_assoc, pure_bind]
  rw [← bind_assoc (x := Json.text r)]
  rcases Json.text r >>= record.read with _ | _ | ⟨a, m⟩; iterate 2 rfl
  generalize hm : a :: m = m
  rw [show (some m).filter (¬·.isEmpty) = some m by subst hm; rfl]
  simp only [some_then]
  rcases Rfc7515.Object.required m "payload" Rfc7515.Json.string? with _ | t; · rfl
  rcases elements "signatures" m with _ | l
  · simp
  simp only [some_then]
  rcases Rfc7515.BASE64URL.decode t with _ | p
  · simp
  simp only [some_then, ← bind_assoc (x := l.mapM _), outcomes]
  rcases l.mapM (fun e => (admit support e).toOption) with _ | _; · rfl
  simp only [some_then, guard_then, List.any_eq_true, List.mem_map (f := Except.isOk), Option.map_eq_map, Option.map_some]
  split <;> rfl

/-! ## C -/

omit [Given] in
theorem padding_eq (n) : Rfc7515.padding n = (padCharacters n).map fun k => .ofList (.replicate k '=') := by
  unfold Rfc7515.padding padCharacters; split <;> simp [*]

/-! ## F -/

omit [Given] in
theorem detach_eq (c : Compact) : Rfc7515.detachCompact (jws ⟨c.payload, [c.signed]⟩) =
    (ascii.read (compact.write c)).map fun s => ascii.write (detach s) := by
  have := (attach_detach (UTF8 c.protectedHeader) c.payload c.signature).1
  rw [show compact.write c = ascii.write (periods.write [BASE64URL (UTF8 c.protectedHeader), BASE64URL c.payload,
    BASE64URL c.signature]) from rfl, (bijective_iff.1 ascii_bijective).1, Option.map_some, this]
  refine .trans ?_ (compact_write_eq ⟨c.protectedHeader, [], c.signature⟩)
  rw [jws, jws, BASE64URL_eq [], BASE64URL_eq_nil.2 rfl]; rfl

omit [Given] in
theorem attach_eq (c : Compact) (payload) : Rfc7515.reinsertCompact (compact.write c) payload >>= Rfc7515.JWS.compact =
    (ascii.read (compact.write c)).map fun s => ascii.write (attach payload s) := by
  have := withPayload_compact (BASE64URL payload) (UTF8 c.protectedHeader) c.payload c.signature
  rw [Rfc7515.reinsertCompact, ofCompact_write (c := c), show compact.write c = ascii.write (periods.write
    [BASE64URL (UTF8 c.protectedHeader), BASE64URL c.payload, BASE64URL c.signature]) from rfl,
    (bijective_iff.1 ascii_bijective).1, Option.map_some]
  exact (compact_write_eq ⟨c.protectedHeader, payload, c.signature⟩).trans (congrArg (some <| ascii.write ·) this.symm)

theorem detachJSON_eq : Rfc7515.detachJSON = detachJSON ∧ ∀ m p, Rfc7515.reinsertJSON m p = attachJSON p m :=
  ⟨rfl, fun m p => by simp [Rfc7515.reinsertJSON, attachJSON, required, encoded_write]⟩

end Standards.Rfc7515Second.Agree
