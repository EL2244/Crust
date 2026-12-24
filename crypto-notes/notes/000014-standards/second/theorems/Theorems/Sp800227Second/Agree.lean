import Standards.Sp800227
import Theorems.Sp800227Second

/-!
# SP 800-227: the two texts agree

A scheme of the first text, with algorithms that draw its randomness, is a scheme of the second. If the draws give
`r`, `s`, … on the coins `t₀`, then a run of the second text on `t₀` is the first text on `r`, `s`, …. Where the
first text has the turns of the parties, the statement holds for every channel.
-/
namespace Standards.Sp800227Second.Agree
open Sp800227 (Result BitString str)
open Sp80056c (bits)
set_option exponentiation.threshold 2040

variable {α β : Type} {t₀ t₁ t₂ t₃ t₄ : Bits}

/-- A result of the first text. -/
def det (x : Result α) : Det α := ending x.run >>= refusing

@[simp] theorem det_pure (a : α) : det (pure a) = pure a := rfl
@[simp] theorem det_failure : det (failure : Result α) = throw .refused := rfl
@[simp] theorem det_bind (x : Result α) (f : α → Result β) : det (x >>= f) = det x >>= fun a => det (f a) := by
  rcases x with _ | _ | _ <;> rfl
@[simp] theorem det_map (g : α → β) (x : Result α) : det (g <$> x) = g <$> det x := by rcases x with _ | _ | _ <;> rfl
theorem det_ofOption (x : Option α) : det (.ofOption x) = refusing x := rfl
theorem det_mk (x : IfEnds (Option α)) : det (OptionT.mk x) = ending x >>= refusing := rfl
theorem det_lift (x : IfEnds α) : det (OptionT.lift x) = ending x := by cases x <;> rfl
@[simp] theorem det_ite (c : Prop) [Decidable c] (x y : Result α) :
    det (if c then x else y) = if c then det x else det y := apply_ite ..
@[simp] theorem ite_bind (c : Prop) [Decidable c] (x y : Det α) (f : α → Det β) :
    (if c then x else y) >>= f = if c then x >>= f else y >>= f := apply_ite (· >>= f) ..
theorem run_ite (c : Prop) [Decidable c] (x y : Prob α) (t) :
    (if c then x else y).run t = if c then x.run t else y.run t := apply_ite (Prob.run · t) ..
@[simp] theorem ok_eq (a : α) : (.ok a : Det α) = pure a := rfl
@[simp] theorem throw_bind (e) (f : α → Det β) : (throw e : Det α) >>= f = throw e := rfl
@[simp] theorem map_throw (e) (f : α → β) : f <$> (throw e : Det α) = throw e := rfl

/-- No information is lost. -/
theorem det_injective : Function.Injective (det (α := α)) := by
  rintro (_ | _ | _) (_ | _ | _) h <;> cases h <;> rfl

/-- On the coins `t` the draw gives `a` and leaves `t'`. -/
def Draws (A : Prob α) (t : Bits) (a : α) (t' : Bits) : Prop := A.run t = pure (a, t')

/-- The results of both parties, if both have one. -/
def both (x : Det α × Det β) : Det (α × β) := do return (← x.1, ← x.2)

section
variable (π : Sp800227.KEM) (key : ∀ p, π.K p → Bits) (R : ∀ p, Prob (π.R p)) (S : ∀ p, Prob (π.S p))

/-- Definition 1. -/
@[reducible] def kem : KEM where
  ParamSets := π.ParamSets
  EK := π.EK
  DK := π.DK
  C := π.CT
  KeyGen p := do det (π.KeyGen p (← R p))
  Encaps p ek := do (Prod.map (key p) id <$> det (π.Encaps p ek (← S p)) :)
  Decaps p dk c := key p <$> det (π.Decaps p dk c)

/-- 4.4.3. -/
def wire (p) [BitString (π.EK p)] [BitString (π.CT p)] : Wire (kem π key R S) p := ⟨str, str⟩

end

/-- Compares a run with the first text, step by step. -/
macro "steps" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [Draws] at *; simp [both, wire, -bind_pure_comp, map_eq_pure_bind, $ls,*, *]))

variable {π : Sp800227.KEM} {key : ∀ p, π.K p → Bits} {R : ∀ p, Prob (π.R p)} {S : ∀ p, Prob (π.S p)}
  {p : π.ParamSets} {r : π.R p} {s s' : π.S p}

/-! ## 2 Overview -/

theorem experiment (hr : Draws (R p) t₀ r t₁) (hs : Draws (S p) t₁ s t₂) : ((kem π key R S).experiment p).run t₀ =
    (fun K => (K.map (key p) (key p), t₂)) <$> det (Sp800227.correctness π p r s) := by
  steps [KEM.experiment, Sp800227.correctness]

theorem DONOTUSE {m n : Nat} (r : Vector Bool m) (s : Vector Bool n) (t) :
    ((DONOTUSE m n).KeyGen ()).run (r ++ t) = pure ((r, r), t) ∧
    det (Sp800227.DoNotUse.KeyGen () r) = pure (r.toList, r.toList) ∧
    (fun x => (x.1.map id Vector.toList, x.2)) <$> ((DONOTUSE m n).Encaps () r).run (s ++ t) =
      (·, t) <$> det (Sp800227.DoNotUse.Encaps () r s) ∧
    (DONOTUSE m n).Decaps () r s = det (Sp800227.DoNotUse.Decaps () r s) := by
  simp [Sp800227Second.DONOTUSE, Prob.run_random]

section
variable {P : Type} {EK DK CT R S : P → Type} (KeyGen : ∀ p, R p → Result (EK p × DK p))
  (Encrypt : ∀ p, EK p → Bits → S p → Result (CT p)) (Decrypt : ∀ p, DK p → CT p → Result Bits)
  (drawR : ∀ p, Prob (R p)) (drawS : ∀ p, Prob (S p))

/-- 2.2 Example 2: a scheme that encrypts strings, in both texts. -/
@[reducible] def firstPKE : Sp800227.PKE := ⟨P, EK, DK, fun _ => Bits, CT, R, S, KeyGen, Encrypt, Decrypt⟩
@[reducible] def pke : PKE := ⟨P, EK, DK, CT, fun p => do det (KeyGen p (← drawR p)),
  fun p ek m => do det (Encrypt p ek m (← drawS p)), fun p dk c => det (Decrypt p dk c)⟩

theorem KEMFROMPKE (ℓ : P → Nat) : KEMFROMPKE (pke KeyGen Encrypt Decrypt drawR drawS) ℓ =
    kem (Sp800227.KEMfromPKE (firstPKE KeyGen Encrypt Decrypt)) (fun _ => id) drawR
      fun p => do return (← Prob.random (ℓ p), ← drawS p) := by
  simp only [Sp800227Second.KEMFROMPKE, kem, id_map]
  congr; funext p ek
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun _ => bind_congr fun s => ?_
  rcases Encrypt p ek _ s with _ | _ | _ <;> rfl

end

/-- A result of the second text, where a failure of the generator is a failure. -/
def result : Det α → Result α
  | .ok a => pure a
  | .error .endless => OptionT.mk none
  | .error _ => failure

theorem result_det (x : Result α) : result (det x) = x := by rcases x with _ | _ | _ <;> rfl

theorem result_bind (x : Result α) (f : α → Det β) : result (det x >>= f) = x >>= fun a => result (f a) := by
  rcases x with _ | _ | _ <;> rfl

/-- An adversary on the coins `u`. -/
def plays {Q : Type} (A : Adversary Q) (oracle : Q → Det Bits) (u : Bits) : Result Bool :=
  result (Prod.fst <$> (A.against oracle).run u)

theorem challenge {allowed} (A : (kem π key R S).Strategy p allowed) {K₁ b u}
    (hK : ∀ K, (key p K).length = (key p K₁).length) (hr : Draws (R p) t₀ r t₁)
    (hs : Draws (S p) t₁ s (key p K₁ ++ b :: u)) : result (Prod.fst <$> ((kem π key R S).challenge p A).run t₀) = do
      let (ek, dk) ← π.KeyGen p r
      let (K₀, c) ← π.Encaps p ek s
      let b' ← plays (A ek c (key p (if b then K₁ else K₀))) (fun c' => key p <$> det (π.Decaps p dk c')) u
      return b = b' := by
  have draw (K : π.K p) : (Prob.random (key p K).length).run (key p K₁ ++ b :: u) =
      pure (first _ (key p K₁) (hK K).le, b :: u) := by
    simpa [toList_first, hK] using Prob.run_random (first _ (key p K₁) (hK K).le) (b :: u)
  steps [KEM.challenge, result_bind, Prob.run, toList_first, apply_ite (key p), plays]
  refine bind_congr fun _ => bind_congr fun _ => ?_
  rcases Prob.run .. with (_ | _ | _) | ⟨_ | _, _⟩ <;> cases b <;> rfl

theorem IND_CPA (A : (kem π key R S).Strategy p fun _ _ => False) {K₁ b u}
    (hK : ∀ K, (key p K).length = (key p K₁).length) (hr : Draws (R p) t₀ r t₁)
    (hs : Draws (S p) t₁ s (key p K₁ ++ b :: u)) : result (Prod.fst <$> ((kem π key R S).challenge p A).run t₀) =
      Sp800227.IND_CPA π p (fun ek c K => plays (A ek c (key p K)) (·.2.elim) u) r s K₁ b := by
  rw [challenge A hK hr hs]
  exact bind_congr fun _ => bind_congr fun ⟨_, _⟩ => congrArg (plays _ · u >>= _) (funext (·.2.elim))

theorem IND_CCA [DecidableEq (π.CT p)] (A : (kem π key R S).Strategy p fun c c' => c' ≠ c) {K₁ b u}
    (hK : ∀ K, (key p K).length = (key p K₁).length) (hr : Draws (R p) t₀ r t₁)
    (hs : Draws (S p) t₁ s (key p K₁ ++ b :: u)) : result (Prod.fst <$> ((kem π key R S).challenge p A).run t₀) =
      Sp800227.IND_CCA π p (fun ek c K oracle => plays (A ek c (key p K)) (fun c' => key p <$> det (oracle c')) u)
        r s K₁ b := by
  rw [challenge A hK hr hs]
  exact bind_congr fun _ => bind_congr fun ⟨_, _⟩ => congrArg (plays _ · u >>= _) (funext fun c' => by simp [c'.2])

/-! ## 4 Using KEMs -/

theorem establish (hr : Draws (R p) t₀ r t₁) (hs : Draws (S p) t₁ s t₂) :
    (((kem π key R S).establish p id id).run t₀ >>= fun x => both (x.1.map id pure)) =
      Prod.map (key p) (key p) <$> det (Sp800227.Figure4.run π p r s) := by
  steps [KEM.establish, Sp800227.Figure4.run]

theorem truncate (K : Bits) (ℓ h) : truncate K ℓ h = Sp800227.truncate K ℓ h := by
  ext; simp [Sp800227Second.truncate, Segment.of, Sp800227.truncate, first]

/-- 4.3: the segments that follow each other from `start` on. -/
def adjacent {n : Nat} (start : Nat) : (lengths : List Nat) → start + lengths.sum ≤ n → List (Segment n)
  | [], _ => []
  | ℓ :: lengths, h => ⟨start, ℓ, by simp at h; omega⟩ :: adjacent (start + ℓ) lengths (by simp at h; omega)

theorem parse_segments (K : Bits) (start lengths h) : Segment.Apart (adjacent (n := K.length) start lengths h) ∧
    (adjacent start lengths h).map (fun s => (s.of K).toList) = Sp800227.parse (K.drop start) lengths := by
  have later (start lengths h) : ∀ s ∈ adjacent (n := K.length) start lengths h, start ≤ s.start := by
    fun_induction adjacent (n := K.length) start lengths h <;> grind
  fun_induction adjacent (n := K.length) start lengths h with
  | case1 => simp [Segment.Apart, Sp800227.parse]
  | case2 start ℓ lengths h ih =>
    refine ⟨.cons (fun s hs => .inl (later _ _ _ s hs)) ih.1, ?_⟩
    simp only [List.map_cons, ih.2, Sp800227.parse, List.drop_drop, List.cons.injEq, and_true]
    congr 1; ext; simp [Segment.of, Sp800227.truncate, first]

theorem strength (s ℓ KDM) : derivedStrength s ℓ KDM = Sp800227.strength s ℓ KDM := by cases KDM <;> rfl

/-- 4.4.1. -/
def step : Bool → Role → Sp800227.KC_Step_Label
  | false, .E => .KC_1_E | true, .E => .KC_2_E | false, .D => .KC_1_D | true, .D => .KC_2_D

theorem label (second P) : label second P = (step second P).string := by cases second <;> cases P <;> decide +kernel

theorem MAC_Data (second P) (x : Contributions) : MAC_Data second P x = Sp800227.MAC_Data (step second P)
    (x.ID P) (x.ID P.other) (x.Eph P) (x.Eph P.other) (x.Extra P) (x.Extra P.other) := by
  simp [Sp800227Second.MAC_Data, Sp800227.MAC_Data, label]

theorem Eph {s : Nat} (c ek N h) : (Fresh.ephemeral (s := s) ek).Eph c .D = Sp800227.Eph_D s ek none ∧
    (Fresh.nonce N h).Eph c .D = Sp800227.Eph_D s ek (some ⟨N, h⟩) := ⟨rfl, rfl⟩

theorem parse {μ ℓ : Nat} (X : Vector Bool (μ + ℓ)) :
    parse μ X = pure ((Sp800227.split X).map Vector.toList Vector.toList) := by
  simp [Sp800227Second.parse, Sp800227.split, toList_first, List.take_of_length_le]

/-- C.1: `mac` computes the tags of `A`. -/
def Tags {μ : Nat} (mac : MAC) (A : Sp800227.Tagging μ) : Prop :=
  ∀ (K : Vector Bool μ) data, mac K data = Vector.toList <$> det (A.MacTag K data)

theorem Ver {μ : Nat} {mac} {A : Sp800227.Tagging μ} (h : Tags mac A) (K : Vector Bool μ) (data t) :
    mac.Ver K data t = det (do if !(← A.Ver K data t) then failure) := by
  simp [MAC.Ver, h K, Sp800227.Tagging.Ver]

section
open Sp800227.Figure5
variable [BitString (π.EK p)] [BitString (π.CT p)] {μ ℓ : Nat} (KDF : Bits → Result (Vector Bool (μ + ℓ)))
  {A : Sp800227.Tagging μ} {mac : MAC} (IDA ExtraA IDB ExtraB : Bits)

theorem confirmation (h : Tags mac A) (toBob toAlice) (hr : Draws (R p) t₀ r t₁) (hs : Draws (S p) t₁ s t₂) :
    (confirmation (wire π key R S p) (fun K => Vector.toList <$> det (KDF K)) μ mac IDA ExtraA IDB ExtraB
      toBob toAlice).run t₀ = do
      let (ek, dk) ← det (π.KeyGen p r)
      let (ek', IDA', ExtraA') := toBob (ek, IDA, ExtraA)
      let (c, t, KB1) ← det (Bob π p (KDF ∘ key p) A IDB ExtraB ek' IDA' ExtraA' s)
      let (c', t', IDB', ExtraB') := toAlice (c, t, IDB, ExtraB)
      return ((Vector.toList <$> det (Alice π p (KDF ∘ key p) A ek dk IDA ExtraA c' t' IDB' ExtraB'), KB1), t₂) := by
  have := Ver h
  steps [Sp800227Second.confirmation, Bob, Alice, parse, MAC_Data, step, Role.other, Fresh.Eph, Tags.eq_1 .. ▸ h]

theorem confirmation_run (h : Tags mac A) (hr : Draws (R p) t₀ r t₁) (hs : Draws (S p) t₁ s t₂) :
    ((Sp800227Second.confirmation (wire π key R S p) (fun K => Vector.toList <$> det (KDF K)) μ mac
      IDA ExtraA IDB ExtraB id id).run t₀ >>= fun x => both (x.1.map id pure)) =
      Prod.map Vector.toList Vector.toList <$> det (run π p (KDF ∘ key p) A IDA ExtraA IDB ExtraB r s) := by
  rw [confirmation KDF IDA ExtraA IDB ExtraB h id id hr hs]
  steps [run]

theorem MAC_Data₂ (ek : π.EK p) (c : π.CT p) : MAC_Data₂ π p ek c IDA ExtraA IDB ExtraB =
    Sp800227Second.MAC_Data true .D ⟨fun | .D => IDA | .E => IDB,
      (Fresh.ephemeral (s := 0) (str ek)).Eph (str c), fun | .D => ExtraA | .E => ExtraB⟩ :=
  by rw [MAC_Data]; rfl

end

section
variable {σ : Type} (Enc : Bits → Bits → σ → Result Bits) (Dec : Bits → Bits → Result Bits) (draw : Prob σ) {e : σ}

/-- 4.5: a symmetric scheme on strings, in both texts. -/
@[reducible] def firstSym {K : Type} (key : K → Bits) : Sp800227.Sym K := ⟨Bits, Bits, σ, Enc ∘ key, Dec ∘ key⟩
@[reducible] def sym : Sym := ⟨fun K m => do det (Enc K m (← draw)), fun K c => det (Dec K c)⟩

open Sp800227.Figure6 in
theorem possession (H : Bits → Result Bits) (CertGen : π.EK p → Bits → Result Bits) (ek dk ID toAlice)
    (hs : Draws (S p) t₀ s t₁) (he : Draws draw t₁ e t₂) :
    (possession (Γ := kem π key R S) (sym Enc Dec draw) (det ∘ H) (det <| CertGen · ·) ek dk ID toAlice).run t₀ =
      (·, t₂) <$> det (do
        let (out, cert, HB) ← Bob₁ π p (firstSym Enc Dec (key p)) H CertGen ek ID s e
        Bob₂ cert HB (← Alice π p (firstSym Enc Dec (key p)) H dk (toAlice out).1 (toAlice out).2)) := by
  steps [Sp800227Second.possession, Bob₁, Alice, Bob₂, run_ite]

theorem KD_PKE (ek dk m c c') (hs : Draws (S p) t₀ s t₁) (he : Draws draw t₁ e t₂) :
    ((KD_PKE (kem π key R S) (sym Enc Dec draw)).Encrypt p ek m).run t₀ =
      (·, t₂) <$> det ((Sp800227.KD_PKE π fun p => firstSym Enc Dec (key p)).Encrypt p ek m (s, e)) ∧
    (KD_PKE (kem π key R S) (sym Enc Dec draw)).Decrypt p dk (c, c') =
      det ((Sp800227.KD_PKE π fun p => firstSym Enc Dec (key p)).Decrypt p dk (c, c')) := by
  steps [Function.comp]

theorem send (m) (hr : Draws (R p) t₀ r t₁) (hs : Draws (S p) t₁ s t₂) (he : Draws draw t₂ e t₃) :
    ((Sp800227Second.KD_PKE (kem π key R S) (sym Enc Dec draw)).send p m id id).run t₀ =
      (·, t₃) <$> det (Sp800227.Figure7.run π p (firstSym Enc Dec (key p)) m r s e) := by
  steps [PKE.send, Sp800227.Figure7.run]

end

section
open Sp800227.Composite
variable {π₁ π₂ : Sp800227.KEM} {key₁ : ∀ p, π₁.K p → Bits} {key₂ : ∀ p, π₂.K p → Bits} {R₁ S₁ R₂ S₂}
  (chosen : π₁.ParamSets × π₂.ParamSets → Prop)
  (f : ∀ p : π₁.ParamSets × π₂.ParamSets, Bits → Bits → π₁.CT p.1 → π₂.CT p.2 → π₁.EK p.1 → π₂.EK p.2 → Result Bits)

/-- 4.6.1: the choices in the first text, and the composite of the second over components that retain `ek`. -/
@[reducible] def choice : Sp800227.Composite.Choice π₁ π₂ :=
  ⟨chosen, fun _ => Bits, fun p K₁ K₂ => f p (key₁ _ K₁) (key₂ _ K₂)⟩
@[reducible] def retained : KEM :=
  composite (Γ₁ := (kem π₁ key₁ R₁ S₁).retaining) (Γ₂ := (kem π₂ key₂ R₂ S₂).retaining)
    ⟨chosen, fun _ => Prod.snd, fun _ => Prod.snd⟩ fun p K₁ K₂ c₁ c₂ ek₁ ek₂ => det (f p K₁ K₂ c₁ c₂ ek₁ ek₂)

variable (p : Subtype chosen)

theorem composite_KeyGen {r₁ r₂} (h₁ : Draws (R₁ p.1.1) t₀ r₁ t₁) (h₂ : Draws (R₂ p.1.2) t₁ r₂ t₂) :
    ((retained (key₁ := key₁) (key₂ := key₂) (R₁ := R₁) (S₁ := S₁) (R₂ := R₂) (S₂ := S₂) chosen f).KeyGen p).run t₀ =
      (fun (ek, dk, ek') => ((ek, (dk.1, ek'.1), (dk.2, ek'.2)), t₂)) <$>
        det ((Sp800227.Composite.kem (choice (key₁ := key₁) (key₂ := key₂) chosen f)).KeyGen p (r₁, r₂)) := by
  steps [KeyGen]

theorem composite_Encaps {s₁ s₂} (ek₁ ek₂) (h₁ : Draws (S₁ p.1.1) t₀ s₁ t₁) (h₂ : Draws (S₂ p.1.2) t₁ s₂ t₂) :
    ((retained (key₁ := key₁) (key₂ := key₂) (R₁ := R₁) (S₁ := S₁) (R₂ := R₂) (S₂ := S₂) chosen f).Encaps p
      (ek₁, ek₂)).run t₀ =
      (·, t₂) <$> det (Encaps (choice (key₁ := key₁) (key₂ := key₂) chosen f) p (ek₁, ek₂) (s₁, s₂)) := by
  steps [Encaps]

theorem composite_Decaps (dk₁ dk₂ ek₁ ek₂ c₁ c₂) :
    (retained (key₁ := key₁) (key₂ := key₂) (R₁ := R₁) (S₁ := S₁) (R₂ := R₂) (S₂ := S₂) chosen f).Decaps p
      ((dk₁, ek₁), (dk₂, ek₂)) (c₁, c₂) =
      det (Decaps (choice (key₁ := key₁) (key₂ := key₂) chosen f) p (dk₁, dk₂) (c₁, c₂) (ek₁, ek₂)) := by
  simp [Decaps]

end

theorem combine {L : Nat} (KDM : Sp80056a.KeyDerivation L) (tuple S h) :
    combine KDM tuple S = Vector.toList <$> det (.ofOption (Sp800227.combine KDM tuple S h)) := rfl

/-- Equation 15: an approved hash function, which refuses what is too long. -/
def approved (H : Sp80056c.ApprovedHash) (x : Bits) : Det Bits :=
  if h : ∀ m ∈ H.limit, x.length ≤ m then pure (H.hash x h) else throw .refused

theorem KeyCombine {Γ₁ Γ₂ : KEM} (H tuple) (W₁ : ∀ p, Wire Γ₁ p) (W₂ : ∀ p, Wire Γ₂ p) (sep p K₁ K₂ c₁ c₂ ek₁ ek₂) :
    KeyCombine (approved H) tuple W₁ W₂ sep p K₁ K₂ c₁ c₂ ek₁ ek₂ = Vector.toList <$> det (Sp800227.KeyCombine H tuple
      K₁ K₂ ((W₁ _).c c₁) ((W₂ _).c c₂) ((W₁ _).ek ek₁) ((W₂ _).ek ek₂) (sep p)) := by
  simp only [Sp800227Second.KeyCombine, approved, Sp800227.KeyCombine]
  split <;> rfl

theorem keysOnly {π₁ π₂ : Sp800227.KEM} {key₁ key₂ R₁ S₁ R₂ S₂} (KDF : Bits → Result Bits) (tuple chosen)
    (p : Subtype chosen) (K₁ K₂ c₁ c₂ ek₁ ek₂) :
    keysOnly (Γ₁ := kem π₁ key₁ R₁ S₁) (Γ₂ := kem π₂ key₂ R₂ S₂) (det ∘ KDF) tuple p (key₁ _ K₁) (key₂ _ K₂)
      c₁ c₂ ek₁ ek₂ = det ((Sp800227.Composite.Choice.keysOnly chosen fun _ K₁ K₂ =>
        KDF (tuple [key₁ _ K₁, key₂ _ K₂])).KeyCombine p K₁ K₂ c₁ c₂ ek₁ ek₂) := rfl

/-! ## 5 Examples -/

section
open Sp80056a
variable {L : Nat} (KDM : KeyDerivation L)

/-- 5.1.1: a row of Table 24 of SP 800-56A with a method of validation. -/
@[reducible] def curve (method : (p : {row // row ∈ table24}) → ECC.Method p.1.1.2) (p : {row // row ∈ table24}) :
    Curve := ⟨_, p.1.1.2, p.1.2, method p⟩

/-- 5.1.1: for the method with extra random bits, and other input that does not contain the ciphertext. -/
theorem ECDH_KEM (method p) (x : Vector Bool (len p.1.1.2.n + 64)) (t Q pair c) :
    (fun y => (y.1.1, y.1.2.d, y.2)) <$> ((ECDH_KEM KDM).KeyGen (curve method p)).run (x ++ t) =
      (fun y => (y.1, y.2, t)) <$> det ((Sp800227.ECDH_KEM (fun _ => KDM) method).KeyGen p (.inl x)) ∧
    ((ECDH_KEM KDM).Encaps (curve method p) Q).run (x ++ t) =
      (fun y => ((y.1.toList, y.2), t)) <$> det ((Sp800227.ECDH_KEM (fun _ => KDM) method).Encaps p Q (.inl x)) ∧
    (ECDH_KEM KDM).Decaps (curve method p) pair c =
      Vector.toList <$> det ((Sp800227.ECDH_KEM (fun _ => KDM) method).Decaps p pair.d c) := by
  simp [Prob.run_random, Sp800227.ECDH.generate, det_ofOption]

/-- 5.1.2: for any generator of key pairs, which can be that of the first text. -/
theorem RSASVE_KEM (R : Type) [Sub R] [Mul R] [Div R] [NatCast R] [Pow R Nat] [Sp80090b.Functions R] (s format)
    (generate strings KDM') (h : ∀ Z, KDM' (bits Z) = Vector.toList <$> refusing (KDM Z)) (p p' ek dk C)
    (random : ∀ ℓ, Nat → RBG ℓ) (hs : Draws (strings (Sp80056b.nLen ek.n)) t₀ (random (Sp80056b.nLen ek.n)) t₁) :
    ((RSASVE_KEM generate strings KDM').Encaps p ek).run t₀ =
      (fun y => ((y.1.toList, y.2), t₁)) <$>
        det ((Sp800227.RSASVE_KEM R s format fun _ => KDM).Encaps p' ek random) ∧
    (RSASVE_KEM generate strings KDM').Decaps p dk C =
      Vector.toList <$> det ((Sp800227.RSASVE_KEM R s format fun _ => KDM).Decaps p' dk C) := by
  steps [det_ofOption, det_mk]

end

/-- 5.1.3: the parameter sets correspond. -/
@[reducible] def parameters (p : ML_KEM.ParamSets) : Sp800227.ML_KEM.ParamSets := ⟨p.fips, by cases p <;> simp⟩

theorem parameters_bijective : Function.Bijective parameters := by
  refine ⟨fun a b h => ?_, fun ⟨P, h⟩ => ?_⟩
  · have := congrArg (·.1.k) h; cases a <;> cases b <;> first | rfl | cases this
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl; exacts [⟨.ML_KEM_512, rfl⟩, ⟨.ML_KEM_768, rfl⟩, ⟨.ML_KEM_1024, rfl⟩]

theorem ML_KEM (p) (d z m : Vector Byte 32) (ek dk c t) :
    (ML_KEM.KeyGen p).run (bits d ++ (bits z ++ t)) =
      (·, t) <$> det (Sp800227.ML_KEM.KeyGen (parameters p) (some d, some z)) ∧
    (ML_KEM.Encaps p ek).run (bits m ++ t) =
      (fun x => ((bits x.1, x.2), t)) <$> det (Sp800227.ML_KEM.Encaps (parameters p) ek (some m)) ∧
    ML_KEM.Decaps p dk c = (fun K : Vector Byte 32 => bits K) <$> det (Sp800227.ML_KEM.Decaps (parameters p) dk c) := by
  refine ⟨by simp [Prob.run_randomBytes, det_mk], ?_, ?_⟩ <;> dsimp only <;> split <;> simp [Prob.run_randomBytes, det_mk, det_lift, *]
  all_goals rfl

/-- 5.1.3: if the coins run out, both texts fail. -/
theorem ML_KEM_generator (p ek) {t : Bits} (h : t.length < 256) (z) :
    result (Prod.fst <$> (Sp800227Second.ML_KEM.KeyGen p).run t) = Sp800227.ML_KEM.KeyGen (parameters p) (none, z) ∧
    result (Prod.snd <$> (Sp800227Second.ML_KEM.Encaps p ek).run t) = failure ∧
      Sp800227.ML_KEM.Encaps (parameters p) ek none = failure := by
  have := Prob.run_random_short (n := 8 * 32) h
  refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> (try split) <;>
    (try simp only [Prob.run_bind, Prob.randomBytes, Prob.run_map, this]) <;> rfl

section
variable {Key : Type} (valid : Bits → Bool) (extract : Bits → Key)

/-- 5.2.2: certificates that are strings, in both texts. -/
@[reducible] def certificates : Sp800227.Certificates Key := ⟨Bits, valid, extract⟩
def opening : Opening Key := fun cert => if valid cert then pure (extract cert) else throw .refused

end

variable (valid validA : Bits → Bool) (cert certA : Bits)

open Sp800227.Figure8 in
theorem unilateral [BitString (π.EK p)] [BitString (π.CT p)] (extract) (m : Bits → Bits → Result Bits)
    (dk toAlice toBob) (hs : Draws (S p) t₀ s t₁) :
    let MAC K c := m (key p K) (str c)
    (unilateral (wire π key R S p) (det <| m · ·) dk cert (opening valid extract) toAlice toBob).run t₀ = do
      let (KB, c) ← det (Bob₁ π p (certificates valid extract) cert s)
      let (KA, t) ← det (Alice π p MAC dk (toAlice c))
      return ((key p KA, key p <$> det (Bob₂ π p (fun K c t => (· = t) <$> MAC K c) KB c (toBob t))), t₁) := by
  cases h : valid cert <;> steps [Sp800227Second.unilateral, Bob₁, Alice, Bob₂, opening, MAC.Ver]

open Sp800227.Figure9 in
theorem ephemeral {VK SK σ : Type} (extract : Bits → VK) (Sign : SK → Bits → σ → Result Bits) (Ver) (draw : Prob σ) {e}
    (transcript) (KDF : Bits → Result (Bits × Bits)) (vk sk toBob toAlice)
    (hr : Draws (R p) t₀ r t₁) (hs : Draws (S p) t₁ s t₂) (he : Draws draw t₂ e t₃) :
    let C := certificates valid extract
    let string (M : Transcript π p C) := transcript M.1 M.2.2.1 M.2.2.2.1 M.2.2.2.2
    let Sig : Sp800227.Signatures VK (Transcript π p C) :=
      ⟨SK, Bits, σ, fun sk M => Sign sk (string M), fun vk σ M => pure (Ver vk σ (string M))⟩
    (ephemeral (Γ := kem π key R S) ⟨VK, SK, fun sk M => do det (Sign sk M (← draw)), Ver⟩ transcript (det ∘ KDF)
      vk sk cert (opening valid extract) toBob toAlice).run t₀ = do
      let (ek, dk) ← det (π.KeyGen p r)
      let ((σ, c), bob) ← det (Bob π p C Sig (KDF ∘ key p) vk sk cert (toBob ek) s e)
      let (cert', σ', c') := toAlice (cert, σ, c)
      return ((det (Alice π p C Sig (KDF ∘ key p) ek dk cert' σ' c'), bob), t₃) := by
  steps [Sp800227Second.ephemeral, Bob, Alice, opening]
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
  split <;> simp_all

open Sp800227.Figure10 in
theorem staticEphemeral (extract) (H : List Bits → Result Bits) (dk)
    (hr : Draws (R p) t₀ r t₁) (hs' : Draws (S p) t₁ s' t₂) (hs : Draws (S p) t₂ s t₃) :
    ((staticEphemeral (Γ := kem π key R S) (det ∘ H) dk cert (opening valid extract) id id).run t₀ >>= (both ·.1)) =
      det (run π p (certificates valid extract) (fun a b => H [key p a, key p b]) dk cert r s' s) := by
  cases h : valid cert <;> steps [Sp800227Second.staticEphemeral, run, Alice₁, Bob, Alice₂, opening]

open Sp800227.Figure11 in
theorem bilateral {πA πB : Sp800227.KEM} {keyA keyB RA RB SA SB pA pB sA sB} (extractA extractB)
    (H : List Bits → Result Bits) (dkA dkB) (hr : Draws (R p) t₀ r t₁) (hB : Draws (SB pB) t₁ sB t₂)
    (hs : Draws (S p) t₂ s t₃) (hA : Draws (SA pA) t₃ sA t₄) :
    ((bilateral (Γ := kem π key R S) (p := p) (ΓA := kem πA keyA RA SA) (ΓB := kem πB keyB RB SB) (det ∘ H)
      dkA dkB certA cert (opening validA extractA) (opening valid extractB) id id).run t₀ >>= (both ·.1)) =
      det (run π πA πB p pA pB (certificates validA extractA) (certificates valid extractB)
        (fun a b c => H [key p a, keyA pA b, keyB pB c]) dkA certA dkB cert r sB s sA) := by
  cases h : valid cert <;> cases hA : validA certA <;>
    steps [Sp800227Second.bilateral, run, Bob₁, Alice₁, Bob₂, Alice₂, opening]

/-! ## C Cryptographic components -/

/-- Table 1: a row with keys of `μ` bits is the same in both texts. -/
structure Row (a : Algorithm) {μ : Nat} (M : Sp800227.MACAlgorithm μ) : Prop where
  permits : ∀ s, a.Permits μ s = M.supports s
  output : ∀ (K : Vector Bool μ) data, Vector.toList <$> a.MacOutput K data = Vector.toList <$> det (M.MAC K data)
  bits : a.MacOutputBits = M.MacOutputBits

theorem Row.tags {a μ} {M : Sp800227.MACAlgorithm μ} (h : Row a M) (n hn) :
    Tags (a.MacTag n hn) ⟨M, n, h.bits ▸ hn⟩ := fun K data => by
  have := congrArg (List.take n <$> ·) (h.output K data)
  simpa [Algorithm.MacTag, Sp800227.Tagging.MacTag, truncate, Sp800227.truncate, toList_first] using this

theorem hashes : Sp800227.HMAC.hashes =
    [Hmac.SHA_256, .SHA_512_256, .SHA_384, .SHA_512, .SHA3_256, .SHA3_384, .SHA3_512].map Hmac.hash := rfl

theorem HMAC (h : Hmac) {μ} (hμ) : Row (.HMAC h) (Sp800227.HMAC (μ := μ) h.hash hμ) := by
  have : 512 < 2 ^ h.hash.B := by cases h <;> decide
  refine ⟨fun s => ?_, fun K data => ?_, rfl⟩
  · simp [Algorithm.Permits, Algorithm.strongest, Sp800227.HMAC]; grind
  · simp only [Algorithm.MacOutput, Sp800227.HMAC]
    split <;> split <;> first | rfl | (simp at *; omega)

theorem KMAC (v L S) {μ} (h) : Row (.KMAC v L S) (Sp800227.KMAC (μ := μ) v L S h) := by
  refine ⟨fun s => ?_, fun K data => ?_, rfl⟩
  · cases v <;> simp [Algorithm.Permits, Algorithm.strongest, Sp800227.KMAC] <;> grind
  · simp only [Algorithm.MacOutput]
    rw [dif_yes (by simp; omega)]; rfl

theorem first_self {n : Nat} (K : Vector Bool n) (h) : first n K.toList h = K := by ext; simp [first]

theorem CMAC : Row (.CMAC 0) Sp800227.AES_128_CMAC ∧ Row (.CMAC 1) Sp800227.AES_192_CMAC ∧
    Row (.CMAC 2) Sp800227.AES_256_CMAC := by
  refine ⟨⟨fun s => ?_, fun K M => ?_, rfl⟩, ⟨fun s => ?_, fun K M => ?_, rfl⟩, fun s => ?_, fun K M => ?_, rfl⟩
  all_goals simp [Algorithm.Permits, Algorithm.strongest, Algorithm.MacOutput, AES, first_self]; rfl

open Algorithm in
theorem GMAC (IV) : Row (.GMAC 0 IV) (Sp800227.AES_128_GMAC lengths IV) ∧
    Row (.GMAC 1 IV) (Sp800227.AES_192_GMAC lengths IV) ∧ Row (.GMAC 2 IV) (Sp800227.AES_256_GMAC lengths IV) := by
  refine ⟨⟨fun s => ?_, fun K M => ?_, rfl⟩, ⟨fun s => ?_, fun K M => ?_, rfl⟩, fun s => ?_, fun K M => ?_, rfl⟩
  all_goals simp [Permits, strongest, MacOutput, AES, first_self, Sp800227.AES_128_GMAC, Sp800227.AES_192_GMAC,
    Sp800227.AES_256_GMAC, Sp800227.GMAC]
  all_goals split <;> simp [*]
  all_goals rfl

/-- Table 1: no other length of a key is permitted. -/
theorem permits_length {a : Algorithm} {μ s} (h : a.Permits μ s) :
    μ ≤ 512 ∧ ∀ i IV, a = .CMAC i ∨ a = .GMAC i IV → μ = 128 + 64 * i := by
  cases a <;> simp [Algorithm.Permits, Algorithm.strongest] at h ⊢ <;> grind

end Standards.Sp800227Second.Agree
