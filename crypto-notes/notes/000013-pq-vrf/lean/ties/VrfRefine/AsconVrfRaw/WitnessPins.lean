import VrfRefine.AsconVrfRaw.Witness
import VrfRefine.AsconVrf.WitnessPins
import VrfRefine.AsconVrf.WitnessUsers
/-! # The games on strings are not empty, and the bounds in numbers -/
noncomputable section
namespace VrfRefine.AsconVrfRaw.Witness
open Classical Aeneas Aeneas.Std ascon_vrf Vrf Vrf.Core Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded AsconVrf AsconVrf.Witness
open Common (Bytes Prog)

/-- A claim for each family holds at a family that is the crate's own module at the tables of FIPS 202 and FIPS 197. -/
theorem each_reads (claim : ∀ {L} (_ : lean.params.Params) (_ : Oracle L → Ext), Prop) (h : AsconVrfRaw.Each claim) (L) (l : 40 ≤ L) (p) :
    ∃ X : Oracle L → Ext, (∀ G, (∀ s, tablesOf s G = AsconVrfHash.fips s) → X G = AsconVrfHash.crate) ∧ claim p X :=
  have ⟨X, c, e⟩ := premises_met L
  ⟨X, e, h L p X l fun G => c G _⟩
/-- A sure event is below b just when 1 ≤ b. -/
theorem below_reads (L) (b : ℝ) : Below (L := L) (fun _ => 1) b ↔ 1 ≤ b :=
  ⟨fun ⟨_, l, a⟩ => (pinned L).1 _ _ _ a (pinned L).2 ▸ l, fun l => ⟨1, l, (pinned L).2⟩⟩
/-- Each name of a set runs that set. -/
theorem param_reads : (∀ s, size (param s) = s) ∧ ∀ p, param (size p) = p := ⟨fun s => by cases s <;> rfl, fun p => by cases p <;> rfl⟩
/-- Where a request names the set, the code in the games on G returns what the translated calls return at that set. -/
theorem all_runs (L) (X : Ext) (p) (k : vrf.SecretKey) (x) : let C := allCoded (L := L) X; let pk := pub k.public_key (size p)
    (∀ π r, check p k.public_key x π = .ok r → C.verify pk x (size p, text π) = pure r) ∧
    (∀ y, k.evaluate x = .ok y → C.eval pk (secret k.key) x = pure (some (Rust.bytes y.val))) ∧
    (Made k → (∀ y π, k.prove p x = .ok (y, π) → C.prove pk (secret k.key) x (size p) = pure ((some (size p, Rust.bytes π.bytes.val), ()), secret k.key)) ∧
      ∀ e, k.prove p x = .fail e → C.prove pk (secret k.key) x (size p) = pure ((none, ()), secret k.key)) ∧
    ∀ f : Array U8 33#usize → vrf.SecretKey, (∀ b, vrf.SecretKey.from_bytes b = .ok (f b)) → C.keygen = (fun b =>
      (pub (f (Rust.arr 33#usize b)).public_key (size p), secret (f (Rust.arr 33#usize b)).key)) <$> Common.sample (Common.unif (Fin 33 → Fin 256)) :=
  have ⟨a, b, c, d⟩ := AsconVrf.Main.pinsAll.1 X p
  let v {α} : Prog _ Wide α → Prog _ (Calls L) α := Prog.via (bridgeBy L Use.wide).read
  ⟨fun π r e => congrArg v (d _ x π r e), fun y e => congrArg v (b k x y e),
    fun m => ⟨fun y π e => congrArg v ((c k x m).1 y π e), fun r e => congrArg v ((c k x m).2 r e)⟩, fun f h => congrArg v (a f h)⟩
theorem above {L} {f : Oracle L → ℝ} {b b'} (h : Below f b) (l : b ≤ b') : ∃ u ≤ b', Avg f u := h.imp fun _ a => ⟨a.1.trans l, a.2⟩

variable {L} (l : 40 ≤ L) (X : Oracle L → Ext) (c : ∀ G s, Nonempty (@Computes (X G) s (tablesOf s G)))
include l c
/-- **Under any key,** after 2^64 classical calls or 2^32 quantum queries in sequence, with the numbers of AsconVrf.Witness.unique_small. -/
theorem unique_small (p) (e : Effort) (he : Large e) : let S := model (size p); let r := (bridge L (size p)).read
    (∃ plain : ∀ x, Common.NoDraw (r x), ∀ A : Unit → Prog _ (Calls L) (List S.Claim), e.Fits Qrom.all (A ()) → Short 2 A →
      ∃ u ≤ 1 / 2 ^ 61, Avg (fun G => (coded (X G) p).wrong (.fixed G) (Raw.truth plain (truth _)) A) u) ∧
    (∀ A : Unit → Prog _ (Calls L) (S.Claim × Bytes), e.Fits Qrom.all (A ()) →
      ∃ u ≤ 1 / 2 ^ 61, Avg (fun G => (coded (X G) p).forks (.fixed G) A) u) ∧
    (∀ (target : S.PK → S.In → Set Bytes) (A : Unit → Prog _ (Calls L) S.Claim), e.Fits Qrom.all (A ()) →
      (∀ k x, mass uniform (target k x) ≤ 1 / 2 ^ 128) → ∃ u ≤ 1 / 2 ^ 61, Avg (fun G => (coded (X G) p).hits (.fixed G) target A) u) ∧
    ∀ N (χ : PMF (Fin 2 → S.In)) (want : S.Fixed 2 N → (Fin 2 → Option Bytes) → Prop) (A : (S.via r).Owner 2 N),
      e.Fits Sum.isLeft (A ()) → (∀ x, mass χ {xs | ∃ i, xs i = x} ≤ 1 / 2 ^ 128) → ∃ u ≤ 1 / 2 ^ 61 + 1 / 2 ^ 30,
        Avg (fun G => (coded (X G) p).steers (.fixed G) χ want A - (coded (X G) p).allowed (.fixed G) χ want A uniform) u :=
  have ⟨plain, h⟩ := Main.unique L p X l fun G => c G _
  have ⟨h₁, h₂, h₃, h₄⟩ := h e
  have b := bound_small (size p) he le_rfl
  ⟨⟨plain, fun A f s => above (h₁ 2 A f s) b⟩, fun A f => above (h₂ A f) b, fun t A f m => above (h₃ t A _ f (by norm_num) m) (hit_small he),
    fun N χ w A f m => above (h₄ 2 N χ w A _ f (by norm_num) m) (add_le_add b (root_small he))⟩
/-- **Across the three sets,** a wrong output among two claims and a fork have chance at most 3 · 2^-61. -/
theorem sets_small (e : Effort) (he : Large e) :
    (∀ s (plain : ∀ x, Common.NoDraw ((bridge L s).read x)) (A : Unit → Prog _ (Calls L) (List (anySet text).Claim)), e.Fits Qrom.all (A ()) →
      Short 2 A → ∃ u ≤ 3 / 2 ^ 61, Avg (fun G => (anyCode (X G)).wrong (.fixed G) (Raw.truth plain (truth s)) A) u) ∧
    ∀ A : Unit → Prog _ (Calls L) ((anySet text).Claim × Size × Bytes), e.Fits Qrom.all (A ()) →
      ∃ u ≤ 3 / 2 ^ 61, Avg (fun G => (anyCode (X G)).forks (.fixed G) A) u :=
  have ⟨h₁, h₂⟩ := Main.allSets L X l c e
  have b (t : Finset Size) (h : t.card ≤ 3) : ∑ s ∈ t, AsconVrf.crateErr (P s (Slice U8)) e 2 ≤ 3 / 2 ^ 61 :=
    (Finset.sum_le_card_nsmul _ _ _ fun s _ => bound_small s he le_rfl).trans (by
      have : (t.card : ℝ) ≤ 3 := by exact_mod_cast h
      rw [nsmul_eq_mul]; linarith)
  ⟨fun s n A f t => above (h₁ s n 2 A f t) (b _ Finset.card_le_three), fun A f => above (h₂ A f) (b _ Finset.card_le_three)⟩
/-- **An honest proof** is never wrong, and is missing or refused with chance at most 2^-1044. -/
theorem gaps_small (p) : let S := (model (size p)).via (bridge L (size p)).read
    ∀ (U : S.Users) (A : (S.system U).Player (Fin U.n × S.In × Unit)),
      Avg (fun G => ((coded (X G) p).system U).chance (.fixed G) (Scheme.errs (S := coded (X G) p) U) A) 0 ∧ ∃ u ≤ 1 / 2 ^ 1044,
        Avg (fun G => ((coded (X G) p).system U).chance (.fixed G) (Scheme.gaps (S := coded (X G) p) U fun _ _ => True) A) u := fun U A =>
  have h := Main.complete L p X l (fun G => c G _) U
  ⟨h.1 A, h.2 (fun _ _ => True) A⟩
/-- **After 2^64 calls and 2^32 requests,** a tester gains at most 2^-65 beyond the listing game. -/
theorem hides_small (p) : let s := size p; let U := (AsconVrf.crate (Slice U8) (setting s)).lasting 1 false true
    ∀ A : (((model s).via (bridge L s).read).system U).Tester, (∀ k, Common.Law.Calls Sum.isLeft (A k) (2 ^ 64)) →
      (∀ k, Common.Law.Calls onRequest (A k) (2 ^ 32)) → ∃ u ≤ 1 / 2 ^ 65 + (AsconVrf.aesFrame _ _).keyed.listing (AsconVrf.aesWorld _ (setting s))
        (AsconVrf.crateLister _ (setting s) 4 (((writing s text).tester (back s text) U (Hashes.law s)).run ((bridge L s).turn A))),
        Avg (fun G => ((coded (X G) p).system U).pseudorandom (.fixed G) (fun _ => uniform) A) u := fun A q n =>
  have ⟨u, a, _, h⟩ := Main.hides L p X l (fun G => c G _) 4 A _ _ q n
  ⟨u, ((h 0 (.inr ⟨rfl, rfl⟩)).1 (by norm_num)).trans (add_le_add (hide_small _) le_rfl), a⟩
/-- **With 2^32 users, after 2^64 calls and 2^32 requests under any sets,** a tester gains at most 2^-65 beyond the listing game. -/
theorem hidesAll_small (m) (hm : m = 2 ^ 32) : let b := bridgeBy L Use.wide; let U := (anyScheme text).lasting m false true
    ∀ A : (((anyScheme text).via b.read).system U).Tester, (∀ k, Common.Law.Calls Sum.isLeft (A k) (2 ^ 64)) →
      (∀ k, Common.Law.Calls onRequest (A k) (2 ^ 32)) →
      ∃ u ≤ 1 / 2 ^ 65 + (jointFrame (Slice U8)).keyed.listingAny m (jointWorld _) (allLister text m 4 (b.turn A)),
        Avg (fun G => ((allCoded (X G)).system U).pseudorandom (.fixed G) (fun _ => uniform) A) u := fun A q n =>
  have ⟨u, a, _, h, _⟩ := Main.hidesAll L X l c m 4 A _ _ q n
  ⟨u, (h 0 (.inr ⟨rfl, rfl⟩) (by norm_num) (by rw [hm]; norm_num)).trans (add_le_add (hm ▸ all_small) le_rfl), a⟩
end VrfRefine.AsconVrfRaw.Witness
