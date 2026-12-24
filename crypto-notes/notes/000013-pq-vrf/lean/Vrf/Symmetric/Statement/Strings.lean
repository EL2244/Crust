import Vrf.Symmetric.Statement.Bytes
import Vrf.Symmetric.Statement.AsconAnyKey
import Vrf.Symmetric.Statement.AsconSecret
/-! # From typed oracles to strings

A scheme whose keys, outputs, proofs and hash inputs are written as strings keeps the properties of the typed scheme. An attacker
on strings may also ask for strings that stand for no point. The reduction answers these from random oracles of its own. -/
noncomputable section
namespace Vrf.Symmetric
open Classical Common Vrf.Core Vole
open Quantum (Tabled)
variable {Q Q' Z α : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

/-- How a scheme is written: layer answers its calls on the oracles R'. -/
structure Writing (S : Scheme Q R) (R' : Q' → Type) where
  (PK Out Proof : Type) (layer : (z : Q) → Prog Q' R' (R z)) (put : S.PK → PK) (key : PK → S.PK) (str : S.Out → Out)
  (encode : S.Proof → Proof) (decode : Proof → Option S.Proof)
namespace Writing
variable {S : Scheme Q R} (C : Writing S R')
@[reducible] def scheme : Scheme Q' R' where
  PK := C.PK
  In := S.In
  Out := C.Out
  Proof := C.Proof
  verify pk x π := (C.decode π).elim (pure none) fun π => Option.map C.str <$> (S.via C.layer).verify (C.key pk) x π
  SK := S.SK
  Aux := S.Aux
  Leak := S.Leak
  keygen := Prod.map C.put id <$> (S.via C.layer).keygen
  eval pk k x := Option.map C.str <$> (S.via C.layer).eval (C.key pk) k x
  prove pk k x a := Prod.map (Prod.map (Option.map C.encode) id) id <$> (S.via C.layer).prove (C.key pk) k x a
def truth (T : S.Truth) : C.scheme.Truth :=
  ⟨fun pk x => if ∀ z, NoDraw (C.layer z) then Option.map C.str <$> (T.at' (C.key pk) x).via C.layer else pure none, fun _ _ => by
    split; exacts [Hop.noDraw_map _ (Hop.noDraw_via (T.plain ..) ‹_›), trivial]⟩
variable (back : (y : Q') → Prog (Q ⊕ Z) (Two R V) (R' y))
/-- back undoes the layer on the code p. -/
def Undoes (p : Prog Q R α) : Prop := (p.via C.layer).via back = left p
/-- The oracles E' are those of E beside random oracles ρ, read by one call of back, which undoes the layer on the scheme's code. -/
structure Faithful (E : Env Q R) (E' : Env Q' R') (ρ : (z : Z) → PMF (V z)) : Prop where
  law : ∀ (α : Type) (p : Prog Q' R' α), E'.law p = (beside E (.random ρ)).law (p.via back)
  one : ∀ y, Law.Plain (fun _ => true) (back y) 1
  (plain : ∀ z, NoDraw (C.layer z)) (keygen : C.Undoes back S.keygen) (eval : ∀ pk k x, C.Undoes back (S.eval pk k x))
  (prove : ∀ pk k x a, C.Undoes back (S.prove pk k x a)) (verify : ∀ pk x π, C.Undoes back (S.verify pk x π))
  (key : ∀ pk, C.key (C.put pk) = pk) (put : ∀ pk, C.put (C.key pk) = pk) (str : C.str.Injective) (decode : ∀ π, C.decode (C.encode π) = some π)
variable (U : S.Users)
/-- An answer to a request, as written. -/
def reply : (c : (S.system U).Ask) → (S.system U).Reply c → (C.scheme.system U).Reply c
  | .output _ => Option.map C.str | .act (.prove ..) => Prod.map (Option.map C.encode) id | .act (.corrupt _) => id | .peek p => p.elim
/-- **The tester of the typed scheme** that runs a tester on strings. -/
@[reducible] def tester (ρ : (z : Z) → PMF (V z)) :
    Layer (C.scheme.system U).Pub (C.scheme.system U).Tests Prop (S.system U).Pub (S.system U).Tests Prop :=
  let ask (c) := left (R' := V) (call (R := (S.system U).Tests) c)
  { σ := Unit, Z, V, ν := ρ, first := fun pk => pure (C.put ∘ pk, ()), last := fun a _ => pure a
    host
      | .inl y, s => (·, s) <$> (back y).via fun | .inl c => ask (.inl c) | .inr z => right (call z)
      | .inr (.inl c), s => (C.reply U c ·, s) <$> ask (.inr (.inl c))
      | .inr (.inr e), s => (Option.map C.str ·, s) <$> ask (.inr (.inr e)) }
end Writing
/-- **Strings change nothing.** The tester makes one call at most for each call, and passes requests and challenges on. -/
def Written : Prop := ∀ (Q Q' Z : Type) (R : Q → Type) (R' : Q' → Type) (V : Z → Type) (S : Scheme Q R) (C : Writing S R')
  (back : (y : Q') → Prog (Q ⊕ Z) (Two R V) (R' y)) E E' ρ, C.Faithful back E E' ρ → Tabled E Qrom.all → Tabled E' Qrom.all →
  (∀ T μ b, Nonempty S.Proof → (∀ pk x π, NoDraw (S.verify pk x π)) → (∀ pk x, C.Undoes back (T.at' pk x)) →
    AnyKey S.toVerifier E T μ b → AnyKey C.scheme.toVerifier E' (C.truth T) (μ.map C.str) b) ∧
  (∀ δ, Correct S E δ → Correct C.scheme E' δ) ∧
  ∀ U μ (A : (C.scheme.system U).Tester), let B := (C.tester back U ρ).run A
    (C.scheme.system U).pseudorandom E' (fun e => (μ e).map C.str) A = (S.system U).pseudorandom E μ B ∧
    (∀ n, (∀ k, Law.Calls Sum.isLeft (A k) n) → ∀ k, Law.Calls Sum.isLeft (B k) n) ∧
    ∀ (m : _ → Bool) n, (∀ k, Law.Calls (Sum.elim (fun _ => false) m) (A k) n) → ∀ k, Law.Calls (Sum.elim (fun _ => false) m) (B k) n

namespace Coded
open AsconVrf
open Cipher (Dg)
variable (s : Size) {In : Type} (bytes : In → Bytes)
variable (In) in
/-- The points of the typed scheme, and their answers. -/
abbrev Point := (Hash In ⊕ Cipher.Z (P s In)) ⊕ (AsconVrf.PK × In) × Block
abbrev Point.Ans : Point s In → Type := Two (Two (AsconVrf.Ans expand In) (Cipher.V (P s In))) fun _ => Dg
/-- The call on strings that answers a point. -/
@[reducible] def address : Point s In → Raw
  | .inl (.inl (.inl (.point r))) => .inl (.inl (.point, str r))
  | .inl (.inl (.inl (.first r))) => .inl (.inl (.first, str r))
  | .inl (.inl (.inl (.second r p))) => .inl (.inl (.second, str r ++ str p))
  | .inl (.inl (.inr (pk, x))) => .inl (.inl (.input, key pk ++ bytes x))
  | .inl (.inr (.inl (.salt t))) => .inl (.inl (.salt, header s ++ claim bytes t.pk t.x t.y))
  | .inl (.inr (.inl (.coins σ δ))) => .inl (.inl (.coins, str σ ++ str δ))
  | .inl (.inr (.inl (.lane x))) => .inl (.inr (.ofFn x))
  | .inl (.inr (.inl (.first σ d y fix garbled))) => .inl (.inl (.one, str σ ++ weave d ++ sent s In y fix garbled))
  | .inl (.inr (.inl (.second h α β))) => .inl (.inl (.two, str h ++ elements α ++ elements β))
  | .inl (.inr (.inl (.third h a a0))) => .inl (.inl (.three, str h ++ elements (a ∘ Fin.rev) ++ elements ![a0]))
  | .inl (.inr (.inl (.delta h i))) => .inl (.inl (.delta, str h ++ word i.val))
  | .inl (.inr (.inr c)) => .inr c
  | .inr ((pk, x), y) => .inl (.inl (.output, claim bytes pk x y))
/-- How its answer is read. -/
def reading : (z : Point s In) → Ans s (address s bytes z) → z.Ans s
  | .inl (.inl (.inl (.point _))) | .inl (.inl (.inr (_, _))) => state
  | .inl (.inr (.inl (.delta ..))) => fun v p => if l : chalAt s p < s.b then v ⟨_, l⟩ else 0
  | .inl (.inl (.inl (.first _))) | .inl (.inl (.inl (.second ..))) | .inl (.inr (.inl (.salt _))) | .inl (.inr (.inl (.coins ..)))
  | .inl (.inr (.inl (.lane _))) | .inl (.inr (.inl (.first ..))) | .inl (.inr (.inl (.second ..))) | .inl (.inr (.inl (.third ..)))
  | .inl (.inr (.inr _)) | .inr ((_, _), _) => id
/-- The points that the scheme calls: the salt is read at named statements. -/
def Named : Point s In → Prop | .inl (.inr (.inl (.salt t))) => t.name = t | _ => True
instance (y : Raw) : Nonempty (Ans s y) := by rcases y with (_ | _) | _ | _ <;> infer_instance
/-- A string that stands for a point is answered there, and any other by a further oracle. -/
def back : (y : Raw) → Prog (Point s In ⊕ Use × Bytes ⊕ Bytes) (Two (Point.Ans s) (Hashes s)) (Ans s y)
  | .inr c => call (R := Two (Point.Ans s) (Hashes s)) (.inl (.inl (.inr (.inr c))))
  | .inl y => if h : ∃ z, Named s z ∧ address s bytes z = .inl y then
      (fun v => h.choose_spec.2 ▸ Function.invFun (reading s bytes h.choose) v) <$> left (call h.choose) else right (call y)
def writing : Writing (crate In (setting s)) (Ans s) :=
  ⟨{x : Bytes // x.length = 56}, Bytes, Bytes, layer s bytes, fun pk => ⟨key pk, by simp [key, str, put, pack]⟩, (keyAt ·), str,
    encode s In, decode s In⟩
/-- The typed oracles. -/
abbrev typedWorld := withOuter In (aesWorld In (setting s))
/-- **The crate on bytes** is such a writing, for inputs with distinct strings. So it is unique, unbiasable and correct. -/
def OnBytes : Prop := ∀ (s : Size) (In : Type) (bytes : In → Bytes), bytes.Injective → let C := writing s bytes
  scheme s bytes = C.scheme ∧ C.Faithful (back s bytes) (typedWorld s) (world s) (Hashes.law s) ∧
  AnyKey (scheme s bytes).toVerifier (world s) (C.truth ((aesFrame In (P s In)).truth.hashed _)) ((unif Dg).map str) (crateErr (P s In)) ∧
  Correct (scheme s bytes) (world s) (1 / 2 ^ 1044)
/-- **It is pseudorandom if the listing game is hard,** for a tester with q calls of oracles and n requests. -/
def Secret : Prop := ∀ (s : Size) (In : Type) [Finite In] (bytes : In → Bytes) (ν : ℕ), bytes.Injective → 0 < ν →
  let U := (crate In (setting s)).lasting 1 false true; let S := (scheme s bytes).system U
  ∀ (A : S.Tester) q n, (∀ k, Law.Calls Sum.isLeft (A k) q) → (∀ k, Law.Calls onRequest (A k) n) →
    S.pseudorandom (world s) (fun _ => (unif Dg).map str) A ≤ Cipher.hideErr₂ (P s In) ν (q + 1920) n +
      (aesFrame In _).keyed.listing (aesWorld In (setting s))
        (crateLister In (setting s) ν (((writing s bytes).tester (back s bytes) U (Hashes.law s)).run A))

/-! ## One key under the three sets -/
/-- The sets share their oracles. A challenge is the first b of 128 bits. -/
@[reducible] def Use.wide : Use → ℕ | .point | .input => 320 | .delta => 128 | _ => 256
theorem Use.le_wide (u : Use) : u.bits s ≤ u.wide := by cases u <;> first | rfl | (cases s <;> decide)
abbrev WideHashes : Use × Bytes ⊕ Bytes → Type := Two (fun z => Bits (Fin z.1.wide)) fun _ => Dg
abbrev Wide : Raw → Type := Two WideHashes Cipher.AesAns
def WideHashes.law : (z : Use × Bytes ⊕ Bytes) → PMF (WideHashes z) | .inl _ => unif (Bits _) | .inr _ => unif Dg
def wideWorld : Env Raw Wide :=
  beside (.random WideHashes.law) (beside (idealCipher Cipher.Blk Cipher.Blk) (idealCipher Dg Cipher.Blk))
def trim : (y : Raw) → Prog Raw Wide (Ans s y)
  | .inl (.inl z) => (· ∘ Fin.castLE (z.1.le_wide s)) <$> call (R := Wide) (.inl (.inl z))
  | .inl (.inr x) => call (R := Wide) (.inl (.inr x))
  | .inr c => call (R := Wide) (.inr c)
/-- The verifier that takes a proof of any set. -/
@[reducible] def anySet : Verifier Raw Wide :=
  ⟨{x : Bytes // x.length = 56}, In, Bytes, Size × Bytes, fun pk x π => ((scheme π.1 bytes).verify pk x π.2).via (trim π.1)⟩
/-- **No fork across sets.** One true output serves all sets, and the three bounds add up. -/
def AllSets : Prop := ∀ (In : Type) (bytes : In → Bytes), bytes.Injective →
  let b := fun e m => crateErr (P .recommended In) e m + crateErr (P .fast In) e m + crateErr (P .slow In) e m
  ∃ T : (anySet bytes).Truth, (∀ s pk x, T.at' pk x =
      (((writing s bytes).truth ((aesFrame In (P s In)).truth.hashed _)).at' pk x).via (trim s)) ∧
    (∀ (e : Effort) m A, e.Fits Qrom.all (A ()) → Short m A → (anySet bytes).wrong wideWorld T A ≤ b e m) ∧
    ∀ (e : Effort) A, e.Fits Qrom.all (A ()) → (anySet bytes).forks wideWorld A ≤ b e 2
end Coded
end Vrf.Symmetric
