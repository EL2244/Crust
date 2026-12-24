import Vrf.Symmetric.Sets.Statement.Hide
import Vrf.Symmetric.Many.Statement.Ascon
import Vrf.Symmetric.Statement.Strings
/-! # The crate under its three parameter sets in one game

Each of m users may be asked for proofs under any set. The reduction asks for all three proofs at the first request. -/
noncomputable section
namespace Vrf.Symmetric.Coded
open Classical Common Vrf.Core Vrf.Ascon Vole AsconVrf
open Cipher (Blk Dg)
open Quantum (Code)
variable {In : Type} (bytes : In → Bytes)

/-- **The VRF on bytes, where a request names the set.** Keys and outputs are the same under each set. -/
@[reducible] def anyScheme : Scheme Raw Wide where
  toVerifier := anySet bytes
  SK := Keys.Key
  Aux := Size
  Leak := Unit
  keygen := (scheme .fast bytes).keygen.via (trim .fast)
  eval pk k x := ((scheme .fast bytes).eval pk k x).via (trim .fast)
  prove pk k x s := Prod.map (Prod.map (Option.map (s, ·)) id) id <$> ((scheme s bytes).prove pk k x ()).via (trim s)

/-! ## The typed scheme on common oracles -/
variable (In)
instance : Fintype Size := ⟨{.recommended, .fast, .slow}, fun s => by cases s <;> simp⟩
@[reducible] def sets : Sets where
  I := Size
  St := St In
  Y := Block
  tl := 712
  dm := 8
  nq := 904
  nh := 1280
  shown := (·.y)
  G s := s.G
  c s := 8 * s.c
  thr s := (P s In).thr
  Lane s := (P s In).Lane
  quad s := (P s In).quad
  high s := (P s In).high
  toK _ := toK
  eno s := (P s In).eno
  sno s := (P s In).sno
  lane s := (P s In).lane
  trim s := .mk' (fun v p => if l : chalAt s p < s.b then v (Fin.castLE (Use.delta.le_wide s) ⟨_, l⟩) else 0) fun _ _ =>
    funext fun p => by by_cases l : chalAt s p < s.b <;> simp [l]
def common (z : (Math.Bits 256 × Bool × Math.Bits 128) ⊕ Empty) : Prog (sets In).Z (sets In).V (Aes256 z) :=
  z.rec (fun c => call (R := (sets In).V) (.inr (.inr c))) (·.elim)
attribute [local irreducible] NoDraw in
@[reducible] def jointFrame := frame expand In (common In) (Sum.rec (fun _ => Hop.noDraw_call _) (·.elim)) plain_stream plain_stream
def jointWorld : Env _ (Two (AsconVrf.Ans expand In) (sets In).V) := beside (.random (law expand In)) (sets In).ideal
abbrev Piece (s : Size) := Vole.Proof (naming (R := (P s In).R) (Cipher.ops (P s In)) Stmt.name)
/-- The proof of the set s, whose salt hashes (pk, x, y). -/
def piece (s : Size) (t : St In) (w) := Sets.inSet (F := sets In) s ((aesSystem (P s In) Stmt.name 0).prove t w)
def checked (s : Size) (t : St In) (π) := Sets.inSet (F := sets In) s ((aesSystem (P s In) Stmt.name 0).verify t π)
/-- The same prover, without the draw from a law with one point. -/
def bare (s : Size) (t : St In) (w) :=
  Sets.inSet (F := sets In) s ((naming (R := (P s In).R) (Cipher.ops (P s In)) Stmt.name).prove (t, (), fun _ _ => ()) w)
/-- The three proofs as one. Only its prover is read. -/
def jointSystem : Nizk.System (fun (_ : St In) (_ : Bits Wit) => True) (sets In).V ((s : Size) → Option (Piece In s)) Blk :=
  { prove := fun t w => some <$> allD fun s => bare In s t w, verify := fun _ _ => pure false, once := True, σ := Unit, start := (),
    set := fun _ _ => none, simulate := fun _ u => pure (none, u), secret := (· ∘ .inl), guess := fun _ _ => [], extract := fun _ _ _ => none }
abbrev joint := (jointFrame In).scheme (jointSystem In) Dg
/-- The typed scheme, with one proof for a request. -/
@[reducible] def typedAny := Scheme.hashed (Y := Dg)
  { (jointFrame In).core (jointSystem In) with
    Proof := Σ s, Proof s In, Aux := Size
    verify := fun pk x π => do pure (if ← Nizk.own (checked In π.1 (← (jointFrame In).stmt pk x π.2.1) π.2.2) then some π.2.1 else none)
    prove := fun pk k x s => do
      let y ← (jointFrame In).keyed.value pk k x; let t ← (jointFrame In).stmt pk x y
      pure (((← Nizk.own (piece In s t (witness t k))).map (⟨s, y, ·⟩), ()), k) }
variable (m : ℕ)
abbrev anyUsers := (typedAny In).system ((typedAny In).lasting m false true)
/-- A request for a proof under s is a request for all three, of which one is handed on. -/
def relay : Code (anyUsers In m).Pub (anyUsers In m).Tests Prop (Fin m → AsconVrf.PK) (Many.users (jointFrame In) m (jointSystem In) Dg).Tests Prop :=
  let ask (c) := call (R := (Many.users (jointFrame In) m (jointSystem In) Dg).Tests) c
  { σ := Unit, first := fun pk => pure (pk, ()), last := fun a _ => pure a
    host
      | .inl c, u => (·, u) <$> ask (.inl c)
      | .inr (.inl (.output e)), u => (·, u) <$> ask (.inr (.inl (.output e)))
      | .inr (.inl (.act (.prove i x s))), u =>
        (fun r => ((r.1.bind fun π => (π.2 s).map (⟨s, π.1, ·⟩), ()), u)) <$> ask (.inr (.inl (.act (.prove i x ()))))
      | .inr (.inl (.act (.corrupt i))), u => (·, u) <$> ask (.inr (.inl (.act (.corrupt i))))
      | .inr (.inl (.peek p)), _ => p.elim
      | .inr (.inr e), u => (·, u) <$> ask (.inr (.inr e)) }
def jointSubjects : Subjects (sets In).V (St In) where
  get | .inl (.salt _ t) => some t | _ => none
  put | .inl (.salt s _), t => .inl (.salt s t) | z, _ => z
  back | .inl (.salt ..), _ | .inl (.coins ..), _ | .inl (.lane ..), _ | .inl (.first ..), _ | .inl (.second ..), _ | .inl (.third ..), _
       | .inl (.delta ..), _ | .inr _, _ => id
  get_put z s s' h := by rcases z with z | z; (cases z <;> simp_all); simp_all
  put_put z s s' h := by rcases z with z | z; (cases z <;> simp_all); simp_all
def dressAll (π : (sets In).Proofs) (s : Size) : Option (Piece In s) := (π s).map dress

/-! ## Strings -/
abbrev Joint := (Hash In ⊕ (sets In).Z) ⊕ (AsconVrf.PK × In) × Block
abbrev Joint.Ans : Joint In → Type := Two (Two (AsconVrf.Ans expand In) (sets In).V) fun _ => Dg
variable {In}
/-- The call on strings that answers a common point. -/
@[reducible] def addressAll : Joint In → Raw
  | .inl (.inl z) => address .fast bytes (.inl (.inl z))
  | .inl (.inr (.inl (.salt s t))) => address s bytes (.inl (.inr (.inl (.salt t))))
  | .inl (.inr (.inl (.coins σ δ))) => .inl (.inl (.coins, str σ ++ str δ))
  | .inl (.inr (.inl (.lane s x))) => address s bytes (.inl (.inr (.inl (.lane x))))
  | .inl (.inr (.inl (.first σ d s y f g))) => address s bytes (.inl (.inr (.inl (.first σ d y f g))))
  | .inl (.inr (.inl (.second h α β))) => .inl (.inl (.two, str h ++ elements (toK ∘ α) ++ elements (toK ∘ β)))
  | .inl (.inr (.inl (.third h a a0))) => .inl (.inl (.three, str h ++ elements ((toK ∘ a) ∘ Fin.rev) ++ elements ![toK a0]))
  | .inl (.inr (.inl (.delta h i))) => .inl (.inl (.delta, str h ++ word i.val))
  | .inl (.inr (.inr c)) => .inr c
  | .inr z => address .fast bytes (.inr z)
def readingAll : (z : Joint In) → Wide (addressAll bytes z) → z.Ans In
  | .inl (.inl (.inl (.point _))) | .inl (.inl (.inr (_, _))) => state
  | .inl (.inl (.inl (.first _))) | .inl (.inl (.inl (.second ..))) | .inl (.inr (.inl (.salt ..))) | .inl (.inr (.inl (.coins ..)))
  | .inl (.inr (.inl (.lane ..))) | .inl (.inr (.inl (.first ..))) | .inl (.inr (.inl (.second ..))) | .inl (.inr (.inl (.third ..)))
  | .inl (.inr (.inl (.delta ..))) | .inl (.inr (.inr _)) | .inr ((_, _), _) => id
def NamedAll : Joint In → Prop | .inl (.inr (.inl (.salt _ t))) => t.name = t | _ => True
instance (y : Raw) : Nonempty (Wide y) := by rcases y with (_ | _) | _ | _ <;> infer_instance
def backAll : (y : Raw) → Prog (Joint In ⊕ Use × Bytes ⊕ Bytes) (Two (Joint.Ans In) WideHashes) (Wide y)
  | .inr c => call (R := Two (Joint.Ans In) WideHashes) (.inl (.inl (.inr (.inr c))))
  | .inl y => if h : ∃ z, NamedAll z ∧ addressAll bytes z = .inl y then
      (fun v => h.choose_spec.2 ▸ Function.invFun (readingAll bytes h.choose) v) <$> left (call h.choose) else right (call y)
def writingAll : Writing (typedAny In) Wide :=
  ⟨{x : Bytes // x.length = 56}, Bytes, Size × Bytes, fun z => readingAll bytes z <$> call (addressAll bytes z), (writing .fast bytes).put,
    (keyAt ·), str, fun π => (π.1, encode π.1 In π.2), fun π => (decode π.1 In π.2).map (⟨π.1, ·⟩)⟩

/-! ## The theorems -/
abbrev onStrings := (anyScheme bytes).system ((anyScheme bytes).lasting m false true)
abbrev typer := (writingAll bytes).tester (backAll bytes) ((typedAny In).lasting m false true) WideHashes.law
/-- The largest number of calls of a verifier. -/
def nvAll (In : Type) : ℕ := Finset.univ.sup fun s => Cipher.nvHide (P s In)
def allLister (ν : ℕ) (A : (onStrings bytes m).Tester) := Many.reduction (jointFrame In) m ((sets In).system (2 * ν)) (jointSystem In)
  (jointSubjects In) (dressAll In) (sets In).wary True 0 (unif Dg) ((relay In m).run ((typer bytes m).run A))
/-- **All sets in one game,** for a tester with q calls of oracles and n requests in all. Each request counts as three proofs. -/
def AllSecret : Prop := ∀ (In : Type) [Finite In] (bytes : In → Bytes) (m ν : ℕ), bytes.Injective → 0 < ν →
  ∀ (A : (onStrings bytes m).Tester) q n, (∀ k, Law.Calls Sum.isLeft (A k) q) → (∀ k, Law.Calls onRequest (A k) n) →
    (onStrings bytes m).pseudorandom wideWorld (fun _ => (unif Dg).map str) A ≤ setsErr (2 ^ 10) (nvAll In) (1 / 2 ^ 128) ν (q + m * 1920) (n * 3) +
      (jointFrame In).keyed.listingAny m (jointWorld In) (allLister bytes m ν A) + twinErr m
/-- After at most 2^64 proofs, three for a request, and 2^64 keys, where N also counts the honest calls. -/
def AllFigure : Prop := ∀ (In : Type) (m ν q n : ℕ) (e : ℝ), (ν = 2 ∧ e = 1 / 2 ^ 36 ∨ ν = 4 ∧ e = 0) → n * 3 ≤ 2 ^ 64 → m ≤ 2 ^ 64 →
  let N : ℝ := q + m * 1920 + 9 * n * nvAll In
  setsErr (2 ^ 10) (nvAll In) (1 / 2 ^ 128) ν (q + m * 1920) (n * 3) + twinErr m ≤ e + N / 2 ^ 131 + (ν * N / 2 ^ 128) ^ 2 + m / 2 ^ 130
/-- **The bridge.** A tester on strings makes h calls of the permutation as an oracle, q calls of the other oracles, n requests and l
challenges. One player bounds its advantage at Ascon's permutation, and has a small chance at an ideal one. -/
def AllBridge : Prop := ∀ (In : Type) [Finite In] (bytes : In → Bytes) (m ν : ℕ), bytes.Injective → 0 < ν →
  ∀ (A : (onStrings bytes m).Pub → Prog _ (Two (onStrings bytes m).Tests fun _ : Bool × Block => Block) Prop) h q n l,
    (∀ k, Law.Calls Sum.isRight (A k) h) → (∀ k, Law.Calls (onOracle Sum.isLeft) (A k) q) → (∀ k, Law.Calls (onOracle onRequest) (A k) n) →
    (∀ k, Law.Calls (onOracle onChallenge) (A k) l) →
    let B := Many.Caller.lister ((sets In).system (2 * ν)) (jointSubjects In) (dressAll In) (sets In).wary True
      ((passing _ (relay In m)).run ((passingLayer _ (typer bytes m)).run A))
    let C := keyedOn expand In (common In)
    (onStrings bytes m).pseudorandom wideWorld (fun _ => (unif Dg).map str) (fun k => drawn (fun a => .pure (both Ascon.P a)) (A k)) ≤
      setsErr (2 ^ 10) (nvAll In) (1 / 2 ^ 128) ν (q + m * 1920) (n * 3) + C.listingAny m (beside (jointWorld In) (.fixed (both Ascon.P))) B + twinErr m ∧
    C.listingAny m (idealWorld expand In (sets In).ideal) B ≤
      idealErrAny h (2 * q + 2 * n + l + 3 * m + 1) (n + l) m (2 * q + m * 640) (2 * ν * (q + m * 640 + n * (3 * nvAll In)))
/-- Keys and outputs are those of the crate under each set. -/
def SameKeys : Prop := ∀ (In : Type) (bytes : In → Bytes) (s : Size), (anyScheme bytes).keygen = (scheme s bytes).keygen.via (trim s) ∧
  ∀ pk k x, (anyScheme bytes).eval pk k x = ((scheme s bytes).eval pk k x).via (trim s)
end Vrf.Symmetric.Coded
