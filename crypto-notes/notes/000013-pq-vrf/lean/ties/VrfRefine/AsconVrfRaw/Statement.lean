import VrfRefine.AsconVrf.Statement.Users
import VrfRefine.AsconVrfHash.Statement
import VrfRefine.Raw.Statement.Cells
/-! # The games of the crate ascon-vrf with SHAKE256 and SHAKE128 as two random oracles on strings

G gives L bytes at each string for SHAKE256 (left) and SHAKE128 (right), beside the two ciphers. The attacker calls G at any string
and gets all L bytes. The code runs on any outside calls that compute the tables that oracle.rs cuts from G. -/
noncomputable section
namespace VrfRefine.AsconVrfRaw
open Classical Aeneas Aeneas.Std ascon_vrf Vrf.Core Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded AsconVrf
open Common (Bytes Prog Env Two unif)
open Cipher (Blk Dg AesAns)
open AsconVrfHash (string start cipher)
open lean.params (Params)
open scoped BigOperators

abbrev Shake (L : ℕ) : Bytes ⊕ Bytes → Type := fun _ => Fin L → Fin 256
abbrev Calls (L : ℕ) := Two (Shake L) AesAns
abbrev Oracle (L : ℕ) := (y : _) → Calls L y
variable {L : ℕ} (s : Size)
/-- The use u reads n u bits. -/
abbrev Cuts (n : Use → ℕ) : Use × Bytes ⊕ Bytes → Type := Two (fun z => Bits (Fin (n z.1))) fun _ => Dg
/-- The first bits of L bytes. -/
def cut (n : Use → ℕ) : (z : Use × Bytes ⊕ Bytes) → (Fin L → Fin 256) → Cuts n z
  | .inl _, v | .inr _, v => start _ fun i => if h : i < L then v ⟨i, h⟩ else 0
/-- The tables that G gives. -/
def tablesOf (G : Oracle L) : Tables s | .inl z => cut (Use.bits s) z (G (.inl (z.map string id))) | .inr c => G (.inr c)
/-- At the first bytes of SHAKE, beside AES, they are the tables of FIPS 202 and FIPS 197, which the crate's module computes. -/
def Standard : Prop := ∀ s L, 40 ≤ L → tablesOf (L := L) s (fun
  | .inl (.inl x) => (Fips204.Keccak.shake256 x ·) | .inl (.inr x) => (Fips204.Keccak.shake128 x ·)
  | .inr (.inl (k, d, x)) => cipher 128 k d x | .inr (.inr (k, d, x)) => cipher 256 k d x) = AsconVrfHash.fips s
variable (L) in
/-- **The reduction** answers a string of a use by one call of the model's hash and private bytes that fit, answers other strings in
private, and passes calls of the ciphers on. -/
def bridgeBy (n : Use → ℕ) : Raw.Bridge (Calls L) (Two (Cuts n) AesAns) :=
  ((Raw.single (B := Shake L) (fun _ => True) (Sum.map string id) (cut n)).bridge fun _ => unif _).beside AesAns
variable (L) in
abbrev bridge : Raw.Bridge (Calls L) (Ans s) := bridgeBy L (Use.bits s)
/-- **Counts.** A call costs at most one call, with no draw and no state, and requests pass one for one. -/
def Counts : Prop := ∀ L s, 40 ≤ L → let b := bridge L s; b.Still 1 2 ∧
  ∀ (I C α : Type) (RC : C → Type) (A : I → Prog _ (Two (Calls L) RC) α) n,
    ((∀ i, Common.Law.Calls Sum.isLeft (A i) n) → ∀ i, Common.Law.Calls Sum.isLeft (b.turn A i) n) ∧
    ∀ m : C → Bool, (∀ i, Common.Law.Calls (Common.onSide m) (A i) n) → ∀ i, Common.Law.Calls (Common.onSide m) (b.turn A i) n
/-- u is the mean of f over uniform G and uniform permutations. -/
def Avg (f : Oracle L → ℝ) (u : ℝ) : Prop := ∃ v : (Blk → Equiv.Perm Blk) → (Dg → Equiv.Perm Blk) → ℝ, 𝔼 a, 𝔼 b, v a b = u ∧
  ∀ a b, Raw.Mean (fun _ => unif _) (fun g : (y : _) → Shake L y => f fun
    | .inl y => g y | .inr (.inl c) => both (a c.1) c.2 | .inr (.inr c) => both (b c.1) c.2) (v a b)
def Below (f : Oracle L → ℝ) (b : ℝ) : Prop := ∃ u ≤ b, Avg f u
/-- The crate's calls, in games on G. -/
abbrev coded (X : Ext) (p : Params) : Scheme _ (Calls L) := (code X p).via (bridge L (size p)).read
/-- A claim for each parameter set, each L of at least 40, and each choice of outside calls that compute the tables of G. -/
def Each (claim : ∀ {L} (_ : Params) (_ : Oracle L → Ext), Prop) : Prop :=
  ∀ L p (X : Oracle L → Ext), 40 ≤ L → (∀ G, Nonempty (@Computes (X G) (size p) (tablesOf _ G))) → claim p X

/-- **Each game has the model's value at the reduction.** -/
def Carries : Prop := Each fun {L} p X => let S := model (size p); let E := world (size p); let C G := coded (X G) p
  let b := bridge L (size p)
  (∀ (plain : ∀ x, Common.NoDraw (b.read x)) T A, Avg (fun G => (C G).wrong (.fixed G) (Raw.truth plain T) A) (S.wrong E T (b.layer.run A))) ∧
  (∀ A, Avg (fun G => (C G).forks (.fixed G) A) (S.forks E (b.layer.run A))) ∧
  (∀ A, Avg (fun G => (C G).collides (.fixed G) A) (S.collides E (b.layer.run A))) ∧
  (∀ T A, Avg (fun G => (C G).hits (.fixed G) T A) (S.hits E T (b.layer.run A))) ∧
  (∀ w A, Avg (fun G => (C G).displays (.fixed G) w A) (S.displays E w (b.layer.run A))) ∧
  (∀ m N χ w (A : (S.via b.read).Owner m N), Avg (fun G => (C G).steers (.fixed G) χ w A) (S.steers E χ w (b.turn A)) ∧
    ∀ μ, Avg (fun G => (C G).allowed (.fixed G) χ w A μ) (S.allowed E χ w (b.turn A) μ)) ∧
  (∀ (Y : Type) (list : Bytes → Finset Y), (∀ A, Avg (fun G => (C G).splits (.fixed G) list A) (S.splits E list (b.layer.run A))) ∧
    ∀ (plain : ∀ x, Common.NoDraw (b.read x)) (M : S.Menu Y) A, let M' := Raw.menu plain M
      Avg (fun G => (C G).escapes (.fixed G) list ⟨M'.at', M'.plain⟩ A) (S.escapes E list M (b.layer.run A))) ∧
  (∀ x, Avg (fun G => (C G).gapAt (.fixed G) x ()) (S.gapAt E x ())) ∧
  ∀ U : S.Users, let T := S.system U; let T' G := (C G).system U
    (∀ A, Avg (fun G => (T' G).real (.fixed G) A) (T.real E (b.turn A))) ∧
    (∀ μ A, Avg (fun G => (T' G).pseudorandom (.fixed G) μ A) (T.pseudorandom E μ (b.turn A))) ∧
    (∀ n A, Avg (fun G => (T' G).chance (.fixed G) ((T' G).predicts n) A) (T.chance E (T.predicts n) (b.turn A))) ∧
    (∀ due A, Avg (fun G => (T' G).chance (.fixed G) (Scheme.gaps (S := C G) U due) A) (T.chance E (Scheme.gaps U due) (b.turn A))) ∧
    (∀ A, Avg (fun G => (T' G).chance (.fixed G) (Scheme.errs (S := C G) U) A) (T.chance E (Scheme.errs U) (b.turn A))) ∧
    (∀ A, Avg (fun G => (T' G).chance (.fixed G) (Scheme.lies (S := C G) U) A) (T.chance E (Scheme.lies U) (b.turn A))) ∧
    ∀ A, Avg (fun G => (T' G).chance (.fixed G) (Scheme.mauls (S := C G) U) A) (T.chance E (Scheme.mauls U) (b.turn A))
/-- **Under any key,** against classical and quantum owners, in their own calls of G and the ciphers. -/
def Unique : Prop := Each fun {L} p X => let S := model (size p); let C G := coded (X G) p; let r := (bridge L (size p)).read
  let b := AsconVrf.crateErr (P (size p) (Slice U8)); ∃ plain : ∀ x, Common.NoDraw (r x), ∀ e : Effort,
  (∀ m (A : Unit → Prog _ (Calls L) (List S.Claim)), e.Fits Vrf.Qrom.all (A ()) → Short m A →
    Below (fun G => (C G).wrong (.fixed G) (Raw.truth plain (truth _)) A) (b e m)) ∧
  (∀ A : Unit → Prog _ (Calls L) (S.Claim × Bytes), e.Fits Vrf.Qrom.all (A ()) → Below (fun G => (C G).forks (.fixed G) A) (b e 2)) ∧
  (∀ (target : S.PK → S.In → Set Bytes) (A : Unit → Prog _ (Calls L) S.Claim) (u : ℝ), e.Fits Vrf.Qrom.all (A ()) → 0 ≤ u →
    (∀ k x, mass uniform (target k x) ≤ u) → Below (fun G => (C G).hits (.fixed G) target A) (e.work 1 * u)) ∧
  ∀ m N (χ : PMF (Fin m → S.In)) (want : S.Fixed m N → (Fin m → Option Bytes) → Prop) (A : (S.via r).Owner m N) (ε : ℝ),
    e.Fits Sum.isLeft (A ()) → 0 ≤ ε → (∀ x, mass χ {xs | ∃ i, xs i = x} ≤ ε) →
    Below (fun G => (C G).steers (.fixed G) χ want A - (C G).allowed (.fixed G) χ want A uniform) (b e m + √(e.work 0 * ε))
/-- **Correctness,** for any users and any attacker. -/
def Complete : Prop := Each fun {L} p X => let S := (model (size p)).via (bridge L (size p)).read; let C G := coded (X G) p; ∀ U : S.Users,
  (∀ A : (S.system U).Player (Fin U.n × S.In × Unit), Avg (fun G => ((C G).system U).chance (.fixed G) (Scheme.errs (S := C G) U) A) 0) ∧
  ∀ (due : (S.system U).Log → Fin U.n × S.In → Prop) (A : (S.system U).Player (Fin U.n × S.In × Unit)),
    Below (fun G => ((C G).system U).chance (.fixed G) (Scheme.gaps (S := C G) U due) A) (1 / 2 ^ 1044)
/-- **Pseudorandomness** for one user, proofs of one set and classical queries, up to the listing game of B, which
runs the reduction. The bounds and the counts of B, for l challenges, are those of AsconVrf.Hides. -/
def Hides : Prop := Each fun {L} p X => let s := size p; let U := (AsconVrf.crate (Slice U8) (setting s)).lasting 1 false true
  ∀ (ν : ℕ) (A : (((model s).via (bridge L s).read).system U).Tester) q n, (∀ k, Common.Law.Calls Sum.isLeft (A k) q) →
    (∀ k, Common.Law.Calls onRequest (A k) n) →
    let B := AsconVrf.crateLister _ (setting s) ν (((writing s text).tester (back s text) U (Hashes.law s)).run ((bridge L s).turn A))
    let lists := (AsconVrf.aesFrame _ _).keyed.listing (AsconVrf.aesWorld _ (setting s)) B
    let nv := Cipher.nvHide (P s (Slice U8)); let N : ℝ := q + 1920 + 3 * n * nv
    ∃ wins, Avg (fun G => ((coded (X G) p).system U).pseudorandom (.fixed G) (fun _ => uniform) A) wins ∧
      (0 < ν → wins ≤ Cipher.hideErr₂ (P s (Slice U8)) ν (q + 1920) n + lists) ∧
      ∀ e : ℝ, (ν = 2 ∧ e = 1 / 2 ^ 36 ∨ ν = 4 ∧ e = 0) → (n ≤ 2 ^ 64 → wins ≤ e + N / 2 ^ 131 + (ν * N / 2 ^ 128) ^ 2 + lists) ∧
        ∀ l pk, (∀ k, Common.Law.Calls onChallenge (A k) l) → Common.Law.Calls onValue (B pk) (n + l) ∧
          Common.Law.Calls onGuess (B pk) (q + q + 640) ∧ Ends (·.length ≤ 2 * ν * (q + 640 + n * nv)) (B pk)

/-! ## One key under the three sets -/
/-- The crate's verifier, where a proof names its set. -/
@[reducible] def anyCode (X : Ext) : Verifier _ (Calls L) := ⟨{x : Bytes // x.length = 56}, Slice U8, Bytes, Size × Bytes, fun pk x π =>
  ((code X (param π.1)).verify pk x π.2).via (bridge L _).read⟩
/-- **No fork across sets,** where one module serves all three. The true output may be read through any set. -/
def AllSets : Prop := ∀ L (X : Oracle L → Ext), 40 ≤ L → (∀ G s, Nonempty (@Computes (X G) s (tablesOf s G))) → ∀ e : Effort,
  let b m := ∑ s ∈ {.recommended, .fast, .slow}, AsconVrf.crateErr (P s (Slice U8)) e m
  (∀ s (plain : ∀ x, Common.NoDraw ((bridge L s).read x)) m (A : Unit → Prog _ (Calls L) (List (anySet text).Claim)),
    e.Fits Vrf.Qrom.all (A ()) → Short m A → Below (fun G => (anyCode (X G)).wrong (.fixed G) (Raw.truth plain (truth s)) A) (b m)) ∧
  ∀ A : Unit → Prog _ (Calls L) ((anySet text).Claim × Size × Bytes), e.Fits Vrf.Qrom.all (A ()) → Below (fun G => (anyCode (X G)).forks (.fixed G) A) (b 2)
/-- The crate's calls in games on G, where a request and a proof name their set. -/
abbrev allCoded (X : Ext) : Scheme _ (Calls L) := (allCode X).via (bridgeBy L Use.wide).read
/-- The reduction for all sets keeps the counts, each set reads its tables through it, and the game has the model's value at it. -/
def CarriesAll : Prop := ∀ L, 40 ≤ L → let b := bridgeBy L Use.wide; b.Still 1 2 ∧
  (∀ (I C α : Type) (RC : C → Type) (A : I → Prog _ (Two (Calls L) RC) α) n,
    ((∀ i, Common.Law.Calls Sum.isLeft (A i) n) → ∀ i, Common.Law.Calls Sum.isLeft (b.turn A i) n) ∧
    ∀ m : C → Bool, (∀ i, Common.Law.Calls (Common.onSide m) (A i) n) → ∀ i, Common.Law.Calls (Common.onSide m) (b.turn A i) n) ∧
  (∀ s y, (trim s y).via b.read = (bridge L s).read y) ∧
  ∀ X : Oracle L → Ext, (∀ G s, Nonempty (@Computes (X G) s (tablesOf s G))) → ∀ (U : (anyScheme text).Users) μ A,
    Avg (fun G => ((allCoded (X G)).system U).pseudorandom (.fixed G) μ A) (((anyScheme text).system U).pseudorandom wideWorld μ (b.turn A))
/-- **Pseudorandomness** for m users who are not corrupted, proofs of any set and classical queries, up to the listing game of B, which runs the reduction.
The bounds and the counts of B are those of AsconVrf.HidesAll. -/
def HidesAll : Prop := ∀ L (X : Oracle L → Ext), 40 ≤ L → (∀ G s, Nonempty (@Computes (X G) s (tablesOf s G))) → ∀ m ν : ℕ,
  let b := bridgeBy L Use.wide; let U := (anyScheme text).lasting m false true
  ∀ (A : (((anyScheme text).via b.read).system U).Tester) q n, (∀ k, Common.Law.Calls Sum.isLeft (A k) q) →
    (∀ k, Common.Law.Calls onRequest (A k) n) →
    let B := allLister text m ν (b.turn A); let lists := (jointFrame (Slice U8)).keyed.listingAny m (jointWorld _) B
    let nv := nvAll (Slice U8); let N : ℝ := q + m * 1920 + 9 * n * nv
    ∃ wins, Avg (fun G => ((allCoded (X G)).system U).pseudorandom (.fixed G) (fun _ => uniform) A) wins ∧
      (0 < ν → wins ≤ setsErr (2 ^ 10) nv (1 / 2 ^ 128) ν (q + m * 1920) (n * 3) + lists + AsconVrf.twinErr m) ∧
      (∀ e : ℝ, (ν = 2 ∧ e = 1 / 2 ^ 36 ∨ ν = 4 ∧ e = 0) → n * 3 ≤ 2 ^ 64 → m ≤ 2 ^ 64 →
        wins ≤ e + N / 2 ^ 131 + (ν * N / 2 ^ 128) ^ 2 + m / 2 ^ 130 + lists) ∧
      ∀ l pk, (∀ k, Common.Law.Calls onChallenge (A k) l) → Common.Law.Calls onValue (B pk) (n + l) ∧ Common.Law.Calls onGuess (B pk) (q + q + m * 640) ∧
        Ends (·.length ≤ 2 * ν * (q + m * 640 + n * (3 * nv))) (B pk)
end VrfRefine.AsconVrfRaw
