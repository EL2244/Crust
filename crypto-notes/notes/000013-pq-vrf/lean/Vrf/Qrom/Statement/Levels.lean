import Vrf.Qrom.Statement.Wrappers
/-! # The normal form, full bias and requests in superposition in plain numbers

In part (a) values have b bits, the work W is at most 2^w, and the loss is 2^-l for w + 2l ≤ b. Late inputs and targets have 256 bits,
and there W is at most 2^128. -/
noncomputable section
namespace Vrf.Qrom.Normal.Levels
open Classical Quantum Vrf.Core Function
open Common hiding right

/-- Part (a), also with outputs in superposition, loses 2^-l: 2^-14 at values of 128 bits and W = 2^100, and 2^-64 at 256 bits and
W = 2^128. So does the bound on requests in superposition, once. -/
def Outer : Prop := ∀ (Q J Y En : Type) (R : Q → Type) (S : System Q R) (cell : En → S.Entry) (name : S.Pub → En → J) (μ : PMF Y)
  (M : S.Sim) η k (E : Env Q R) (A : (hashed S Y cell name).Player Prop) (j q d h b w l : ℕ), w + 2 * l ≤ b →
  M.Still η k → Tabled E all → (∀ c, Spread (η c) (1 / 2 ^ b)) → work (j * q) d h ≤ 2 ^ w →
  let rest := M.delta E η ((toValues cell name μ).run A) + clash name M E η + 1 / 2 ^ l
  ((∀ i, Counted (hashed S Y cell name).mark onHash j q d h (A i)) → (simulator cell name M η).delta (world E _ μ) (fun _ => μ) A ≤ rest) ∧
  ((∀ i, Counted open' onHash j q d h (A i)) → (∀ c t, NoDraw (M.defined c t)) → (∀ l c, ¬ S.opens l c) →
    |(hashed S Y cell name).real (world E _ μ) A - S.real E ((toRandom cell name μ).run A)| ≤
      rest + M.delta E η ((toRandom cell name μ).run A))
/-- At depth 2^64 part (b) pays the factor 47 on the root. At 2^40 queries and layers, part (c) gives 2^-45 from Adv_unp ≤ 2^-172, and for
one layer 2^-64. This leaves room for a search of work 2^84 among 2^256 keys. For a tester that a program plays, the factor on the guesser's chance is 1. -/
def Predicted : Prop := ∀ (Q J Y En : Type) (R : Q → Type) (S : System Q R) (W : Valued S) (cell : En → S.Entry) (name : S.Pub → En → J)
  (μ : PMF Y) (E : Env Q R), Tabled E all → (∀ m (A : Attacker S.Pub _ (Above cell name (Y := Y)) Prop) q d h, W.Short m →
    let o := (hashed S Y cell name).mark; let L any wide := toChecks W cell name μ any wide
    let δ := (honest W Y cell name).delta (world E _ μ) (fun _ => μ) A.shadow
    (A.Caps o 1 q d h → d = 2 ^ 64 → (∀ v : A.S.V, v + v = 0) →
        δ ≤ clashes name E + 47 * √((probed W true).chance E (guesses W true) fun k =>
      (·.bind fun r => guess cell name r.2.2 r.2.1) <$> aside (L true false).ν
        ((Damp.finder (L true false) A (L true true).host o d 64).shadow k))) ∧
    (A.Meets onHash (Law.Plain o · 1) q d h → q + h ≤ 2 ^ 40 → (probed W false).chance E (guesses W false) (fun k =>
      (·.bind fun r => guess cell name r.2 r.1) <$> aside (L false false).ν ((prober (L false false) A onHash (q + h)).shadow k)) ≤
          1 / 2 ^ 172 →
      (d + h ≤ 2 ^ 40 → δ ≤ clashes name E + 1 / 2 ^ 45) ∧ (d ≤ 1 → δ ≤ clashes name E + 1 / 2 ^ 64))) ∧
  ∀ A, |(hashed S Y cell name).pseudorandom (world E _ μ) (fun _ => μ) A| ≤ clashes name E +
    (probed W false).guessing.chance E (foretold W) ((guesser W cell name μ).run (asked A))
/-- Part (c) and the classical case in Core's games of prediction, for lasting users with no corruption and public gaps. -/
def Games : Prop := ∀ (Q Y : Type) (R : Q → Type) (S : Scheme Q R) n asked plain (defined : S.PK → S.In → Prog Q R Bool) (μ : PMF Y)
    (E : Env Q R),
  let T := S.system (S.lasting n false asked); let W := scheme.valued S (S.lasting n false asked) plain
  let δ := (honest W Y id named).delta (world E _ μ) fun _ => μ; let same := clashes (S := T) (named (X := S.In)) E
  Tabled E all → (∀ g pk k x, fixed g (Option.isSome <$> S.eval pk k x) = fixed g (defined pk x)) →
  (∀ m (A : Attacker _ _ (Above (S := T) id named (Y := Y)) Prop) q d h, let L := toChecks W id named μ false false
    W.Short m → A.Meets onHash (Law.Plain (hashed T Y id named).mark · 1) q d h → δ A.shadow ≤ same + 2 * √((q + h) * (d + h) *
      T.chance E (T.predicts 1) ((stored S n asked plain defined).run fun k =>
        (·.bind fun r => guess id named r.2 r.1) <$> aside L.ν ((prober L A onHash (q + h)).shadow k)))) ∧
  ∀ A, δ A ≤ same + T.guessing.chance E T.foretells ((untested W fun k c => defined (k c.1) c.2).run ((guesser W id named μ).run A))
/-- At t ≤ 2^64 hashes, requests and checks, in no more layers than slots, r ≥ 2^140 inputs for each user and |U| = 2^256, part (d) loses
2^-7 and part (e) 2^-8. A drawn target costs 2^80 for 2^16 users with pools of 2^64 inputs. -/
def Inner : Prop := ∀ (Q X : Type) (R : Q → Type) (S : Scheme Q R) [Fintype S.In] [Nonempty S.In] [Fintype X] (n r : ℕ) (E : Env Q R),
  Tabled E all → let same := E.Pr ((fun k => ¬ Injective fun i => (k i).1) <$> each n fun _ => S.keygen)
  (∀ q d h, Fintype.card S.In = 2 ^ 256 → 2 ^ 140 ≤ r → q + h + 1 ≤ 2 ^ 64 → d ≤ q →
    (∀ [Fintype S.Out] [Nonempty S.Out] fake (A : Attacker _ _ (Two (Hash R (S.PK × X) S.In) (Values S X n).Reply) Prop),
      (∀ pk k u, NoDraw (S.eval pk k u)) → A.Meets reading (Law.Plain all · 1) q d h → let t := q + h
      (faked ((inner S X).system ((inner S X).lasting n)) (left fake)).delta (world E _ (unif S.In)) (fun _ => unif S.Out) A.shadow ≤
        weak S n r E fake (fun i => aside (fun _ => unif S.In)
          ((Samples.simulator (A.inside (fromRows S X n)) t ((r - t) / (2 * t)) r False).shadow i)) +
        same + E.Pr ((¬ Injective ·) <$> fake) + 1 / 2 ^ 7) ∧
    ∀ plain corrupt asked b m, let W := hashedValues S X n plain corrupt asked; let W' := poolValues S n r plain corrupt asked
      ∀ A : Attacker _ _ (Two (Hash R (S.PK × X) S.In) (probed W true).Reply) (Option ((Fin n × X) × S.Out)),
      (∀ pk k u, Law.Plain all (S.eval pk k u) m) → A.Meets reading (Law.Plain (probed W true).mark · 1) q d h → let t := q + h + 1
      (probed W true).chance (world E _ (unif S.In)) (guesses W true) A.shadow ≤ (probed W' true).chance E (guesses W' true) (fun k =>
        aside (fun _ => unif S.In)
            ((Samples.simulator (A.inside (fromInputs S X n r plain corrupt asked b)) t ((r - t) / (2 * t)) r none).shadow
          (fun i => (k i).1, fun j i => (k i).2 j))) + same + 1 / 2 ^ 8) ∧
  ∀ [NeZero n] [NeZero r] plain corrupt asked B, n = 2 ^ 16 → r = 2 ^ 64 → let W := poolValues S n r plain corrupt asked
    (probed W true).chance E (guesses W true) B ≤ 2 ^ 80 * target S n plain corrupt asked E (hide S n r plain corrupt asked B)
/-- With 2^64 keys, each with its own input, part (f) loses 2^-32, also for names from an oracle. Part (g) gives 2^-128. -/
def Bias : Prop := ∀ (Q J Y N : Type) (R : Q → Type) (S : Verifier Q R) (E : Env Q R) (μ : PMF Y) (j q d h : ℕ), Tabled E all →
  (∀ (T : S.Truth) m (χ : PMF (Fin m → S.In)), (∀ x, Core.mass χ {xs | ∃ i, xs i = x} ≤ 2 ^ 64 / 2 ^ 256) → work (j * q) d h ≤ 2 ^ 128 →
    (∀ want (A : (S.hashed Y).Owner m N), Counted Sum.isLeft onHash j q d h (A ()) → (S.hashed Y).steers (world E _ μ) χ want A ≤
      (S.hashed Y).allowed (world E _ μ) χ want A μ + S.wrong E T ((toClaims μ χ).run A) + 1 / 2 ^ 32) ∧
    ∀ (code : S.PK → S.In → Prog Q R J) (input : J → S.In) want (A : (S.hashedBy Y code).Owner m N),
      (∀ k x, NoDraw (code k x) ∧ Leaves (input · = x) (code k x)) → Counted Sum.isLeft onHash j q d h (A ()) →
      (S.hashedBy Y code).steers (world E _ μ) χ want A ≤ (S.hashedBy Y code).allowed (world E _ μ) χ want A μ +
        S.wrong E T ((toClaimsBy code μ χ).run A) + sameName code μ χ E A + 1 / 2 ^ 32) ∧
  ∀ target (A : Unit → Prog _ (Hash R (Point S) Y) S.Claim), (∀ k x, Core.mass μ (target k x) ≤ 1 / 2 ^ 256) →
    Counted all Sum.isRight j q d h (A ()) → work (j * q) d (h + 1) ≤ 2 ^ 128 → (S.hashed Y).hits (world E _ μ) target A ≤ 1 / 2 ^ 128
/-- **The cipher instance under the outer hash.** For keys and blocks of 256 bits and |B| ≤ 2^64, with all calls and requests
counted and in superposition, true outputs on B are within 2^-29 of random ones. -/
def Cipher : Prop := ∀ (K X Seed In Y : Type) [Fintype K] [Fintype X] [AddCommGroup X] [Fintype Seed] [Nonempty K] [Nonempty Seed]
  (key : Seed → Bool → K) (b : K → X) (B : Finset In) (μ : PMF Y) (A : (hashed (cipher key b B) Y id Prod.mk).Player Prop) (j q d h : ℕ),
  (∀ s, key s false ≠ key s true) → Fintype.card K = 2 ^ 256 → Fintype.card X = 2 ^ 256 → B.card ≤ 2 ^ 64 →
  (∀ i, Counted all all j q d h (A i)) → work (j * q) d h ≤ 2 ^ 128 → let E := beside (idealCipher K X) (.random fun _ => unif K)
  |(hashed (cipher key b B) Y id Prod.mk).real (world E _ μ) A - (cipher key b B).real E ((toRandom id Prod.mk μ).run A)| ≤ 1 / 2 ^ 29
/-- **Part (a), split:** a term for the simulation of proofs, Adv_prf on values alone, equal names and 2^-l. -/
def Split : Prop := ∀ (Q J Y En : Type) (R : Q → Type) (S : System Q R) (cell : En → S.Entry) (name : S.Pub → En → J) (μ : PMF Y)
  (P : Prover S) (M : (quiet S).Sim) η k k' (E : Env Q R) (A : (hashed S Y cell name).Player Prop) (j q d h b w l : ℕ), w + 2 * l ≤ b →
  (∀ x t, Law.Plain all (P.oracle x t) k) → M.Still η k' → Tabled E all → (∀ c, Spread (η c) (1 / 2 ^ b)) → work (j * q) d h ≤ 2 ^ w →
  (∀ i, Counted (hashed S Y cell name).mark onHash j q d h (A i)) → let B := (toValues cell name μ).run A
  (simulator cell name (P.on M) η).delta (world E _ μ) (fun _ => μ) A ≤ |S.real E B - (quiet S).real E (P.layer.run B)| +
    M.delta E η (P.layer.run B) + clash name (P.on M) E η + 1 / 2 ^ l
/-- The same loss for a hashed scheme, and for a scheme whose names hold the digest H(pk). There
part (g) gives 2^-128 for one target set. -/
def Schemes : Prop := ∀ (Q D Y : Type) (R : Q → Type) (S : Scheme Q R) (U : S.Users) (E : Env Q R) (μ : PMF Y) (j q d h : ℕ), Tabled E all →
  (∀ (M : (S.system U).Sim) η k (b w l : ℕ), w + 2 * l ≤ b → M.Still η k → (∀ e, Spread (η e) (1 / 2 ^ b)) → work (j * q) d h ≤ 2 ^ w →
    (∀ A, (∀ i, Counted Sum.isLeft onHash j q d h (A i)) → (toScheme (simulator id named M η)).delta (world E _ μ) (fun _ => μ) A ≤
      M.delta E η ((toValues id named μ).run A) + E.Pr ((M.game η).run (fun k => pure (¬ Injective k)) ()) + 1 / 2 ^ l) ∧
    ∀ (H : S.PK → Prog Q R D), (∀ pk, NoDraw (H pk)) → let digest (k : Fin U.n → S.PK) := each U.n fun i => H (k i)
      let name (k : (Fin U.n → S.PK) × (Fin U.n → D)) := named (X := S.In) k.2; let code k (e : Fin U.n × S.In) := (·, e.2) <$> H (k e.1)
      ∀ A : ((S.system U).hashed Y id code).Player Prop, (∀ i, Counted ((S.system U).hashed Y id code).mark onHash j q d h (A i)) →
      (keeping (S := S.system U) digest id name code (simulator (S := published (S.system U) digest) id name (publishing digest M) η)).delta
        (world E _ μ) (fun _ => μ) A ≤
        M.delta E η (digesting digest ((toValues (S := published (S.system U) digest) id name μ).run fun k => A k.1)) +
        E.Pr ((M.game η).run (fun k => (fun y => ¬ Injective (name (k, y))) <$> left (digest k)) ()) + 1 / 2 ^ l) ∧
  ∀ (H : S.PK → Prog Q R D) (G : Set Y) A, (∀ pk, NoDraw (H pk)) → Core.mass μ G ≤ 1 / 2 ^ 256 → Counted all Sum.isRight j q d h (A ()) →
    work (j * q) d (h + 1) ≤ 2 ^ 128 → (S.toVerifier.hashedBy Y fun k x => (·, x) <$> H k).hits (world E _ μ) (fun _ _ => G) A ≤ 1 / 2 ^ 128
/-- With a signer that fails with chance 2^-64 and 64 tries, the owner of a one-shot key hits a set of chance 1/2 but for a chance of 2^-63,
and its claims are wrong against each function with chance at least 1/2 - 2^-62. -/
def Shot : Prop := ∀ (Q Y : Type) (R : Q → Type) (S : Scheme Q R) (Γ : OneShot.Signature Q R S.Out) (μ : PMF Y) (E : Env Q R) (G : Set Y) v₀
  (tries : List S.Out) (χ : PMF (Fin 1 → S.In)) A, Core.mass μ G = 1 / 2 → tries.Nodup → tries.length = 64 →
  (∀ pick, 1 - 1 / 2 ^ 64 ≤ Γ.signs E pick A) → let B := (OneShot.owner S Γ Y G v₀ tries).run A
  1 - 1 / 2 ^ 63 ≤ ((OneShot.wide S Γ).hashed Y).steers (world E _ μ) χ (fun _ y => ∃ u ∈ y 0, u ∈ G) B ∧
  ∀ (T : (OneShot.wide S Γ).Truth) (j q d h : ℕ), Tabled E all → (∀ x, Core.mass χ {xs | ∃ i, xs i = x} ≤ 1 / 2 ^ 256) →
    Counted Sum.isLeft onHash j q d h (B ()) → work (j * q) d h ≤ 2 ^ 128 →
    1 / 2 - 1 / 2 ^ 62 ≤ (OneShot.wide S Γ).wrong E T ((toClaims (S := (OneShot.wide S Γ).toVerifier) μ χ).run B)
end Vrf.Qrom.Normal.Levels
