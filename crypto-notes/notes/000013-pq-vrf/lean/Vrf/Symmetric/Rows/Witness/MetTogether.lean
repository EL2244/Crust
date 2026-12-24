import Vrf.Symmetric.Rows.Witness.Joint
import Vrf.Symmetric.Rows.Witness.Digests
/-! # The premises of the remaining theorems hold together, at the page's sets and with inputs of 256 bits -/
noncomputable section
namespace Vrf.Symmetric.Rows.Together
open Classical Vrf.Core Vole Fintype Qrom AsconVrf
open Common hiding beside right
open Sharp.Witness (In visits calls_visits leaves_visits side Side)
open Met (tester tester_asks tester_also basis)
open Symmetric.Ideal.Witness (sums sums_holds)
section
variable {Q G α : Type} {R : Q → Type} {RG : G → Type} {t : ℕ}
/-- One quantum query on the calls c and c', one classical call m, and the result a. -/
def claiming (a : α) (c c' m : Q) : Prog Q R α := sums (R := R) ![c, c'] (fun _ _ => 0) >>= fun _ => visits a [m]
theorem claiming_counted (o) (a : α) (c c' m) : Counted all o 1 1 1 1 (claiming (R := R) a c c' m) :=
  ((sums_holds ..).1 fun _ => rfl).bind (n := 1) fun _ => calls_visits (by simpa using Bool.toNat_le _)
theorem claiming_leaves {T : α → Prop} {a} (h : T a) (c c' m) : Leaves T (claiming (R := R) a c c' m) :=
  Hop.leaves_bind (Hop.leaves_true _) fun _ _ => leaves_visits h _
/-- Late inputs have a law under which each input has chance at most 2^-256. -/
def Late (I : Type) : Prop := ∃ χ : PMF (Fin 1 → I), ∀ x, mass χ {xs | ∃ i, xs i = x} ≤ 1 / 2 ^ 256
theorem one_point {A : Type} [Fintype A] [Nonempty A] (h : card A = 2 ^ 256) (a : A) : mass (unif A) {a} ≤ 1 / 2 ^ 256 := by
  rw [mass_unif_eq, h, Nat.card_unique]; norm_num
theorem late : Late In := ⟨unif _, fun x => by
  have : {xs : Fin 1 → In | ∃ i, xs i = x} = {fun _ => x} := Set.ext fun _ => by simp [funext_iff, Fin.forall_fin_one, Fin.exists_fin_one]
  rw [this]; exact one_point (by rw [card_fun, card_fin, pow_one]; exact Real.card_bits 256) _⟩
/-- Owners in the four games of uniqueness, each with the call c and the claim a, a target of one output, and a law of late inputs. -/
def Owned (S : Verifier Q R) (μ : PMF S.Out) (c : Q) (a : S.Claim) : Prop := let e := Effort.classical 1
  (e.Fits all (visits (A := R) [a] [c]) ∧ Short 1 fun _ => visits (A := R) [a] [c]) ∧ e.Fits all (visits (A := R) (a, a.2.2) [c]) ∧
  (e.Fits all (visits (A := R) a [c]) ∧ ∃ y, mass μ {y} ≤ 1 / 2 ^ 256) ∧
  (let A : S.Owner 1 Unit := fun _ => visits (fun _ => some a.2.2) [.inl c, .inr (fun _ => a.1, ())]; e.Fits Sum.isLeft (A ())) ∧ Late S.In
theorem owned (S : Verifier Q R) {μ} (c a) (h : ∃ y, mass μ {y} ≤ 1 / 2 ^ 256) (l : Late S.In) : Owned S μ c a :=
  ⟨⟨calls_visits le_rfl, leaves_visits (by exact le_rfl) _⟩, calls_visits le_rfl, ⟨calls_visits le_rfl, h⟩, calls_visits le_rfl, l⟩
theorem digest : ∃ y, mass (unif Cipher.Dg) {y} ≤ 1 / 2 ^ 256 := ⟨0, one_point card_dg _⟩
theorem some_of {V P : Type} {y n} (h : Takes V P y n) : Nonempty P := let ⟨_, k, e, _⟩ := h; (Nat.card_pos_iff.1 (e ▸ Nat.two_pow_pos k)).1
end
/-! ## The tables -/
section
variable {G : Type} {RG : G → Type} {t : ℕ} (R : Direct RG t) (C : Circuits R) (d : ℕ) (g : G) (k : R.PK) (a a' : R.In) (v : R.Val)
/-- With hashed trees: a basis, a tester with each kind of call, owners with a claim, and a quantum owner in the game of two openings. -/
def HashedMet (x : ℕ × ℕ × ℕ × ℕ) : Prop := ∀ Γ, Γ = Crt.even x.1 x.2.1 → ∃ β,
  let S := R.leanSystem Γ (C Γ.K β) d x.2.2.1 (sizes x.2.1 d) (.derived ()); let L := R.lean Γ (C Γ.K β) d x.2.2.1 (sizes x.2.1 d) (.derived ()) 0
  (let B : ((R.frame _).user S Cipher.Dg).Tester := tester g g (.one (0 : Cipher.Dg)) ((k, a), v) (.act (.prove 0 a ())) (0, a'); Asks B 1 1) ∧
  ∃ π, Owned ((R.frame _).scheme S Cipher.Dg).toVerifier (unif Cipher.Dg) (.inr ((k, a), v)) (k, a, v, π) ∧
    Quantum.Tabled (.random (Pt.law (S := L.S) (R := L.R) (X := L.X))) all ∧
    let A : Unit → Nizk.World RG (Pt.Ans (S := L.S) (R := L.R) (X := L.X)) (List ((R.frame _).core S).Claim) := fun _ =>
      claiming [(k, a, v, π)] (.inl g) (.inr (.one (0 : Cipher.Dg))) (.inl g)
    (∀ o, Counted all (Sum.elim o fun _ => false) 1 1 1 1 (A ())) ∧ Short 1 A
theorem hashedMet {y ρ ε x} (h : HashedAt R C d y ρ ε x) (p : (x.1, x.2.1) ∈ pairs) (l : Late R.In) : HashedMet R C d g k a a' v x := by
  intro Γ hΓ
  obtain ⟨β⟩ := QFig.basis (even p hΓ)
  obtain ⟨π⟩ := some_of (h Γ β hΓ).1
  exact ⟨β, tester_asks _ _ _ _ _ _, π, owned _ _ _ digest l, Proof.whole_tabled (Proof.whole_random _) _, fun _ => claiming_counted ..,
    claiming_leaves (by exact le_rfl) _ _ _⟩
/-- With AES trees: the orders, a tester with each kind of call, and owners with a claim. -/
def AesMet (c : ℕ) (x : ℕ × ℕ × ℕ) : Prop := ∃ u : Setting, u.G = Crt.even x.1 x.2.1 ∧ u.b = x.2.1 ∧ u.c = 8 * c ∧ u.Wired ∧ Finite R.In ∧
  Finite u.Lane ∧ let S := R.aesSystem u (C _ u.toK) d
  (let B : ((R.frame _).user S Cipher.Dg).Tester := tester g g (.inr (.inl (0, true, 0))) ((k, a), v) (.act (.prove 0 a ())) (0, a'); Asks B 1 1) ∧
  ∃ π, Owned ((R.frame _).scheme S Cipher.Dg).toVerifier (unif Cipher.Dg) (.inr ((k, a), v)) (k, a, v, π)
theorem aesMet {y ρ ε c x} (h : AesAt R C d y ρ ε c x) (p : (x.1, x.2.1) ∈ pairs) (l : Late R.In) (f : Finite R.In) :
    AesMet R C d g k a a' v c x := by
  obtain ⟨u, hG, hb, hc, hw, hl⟩ := (Witness.sets_exist _ p).2 c
  obtain ⟨π⟩ := some_of (h u hG hb hc hw).1
  exact ⟨u, hG, hb, hc, hw, f, hl, tester_asks _ _ _ _ _ _, π, owned _ _ _ digest l⟩
example {ρ y ε c x} (h : AesAt R C d y ρ ε c x) (m : AesMet R C d g k a a' v c x) : True := by
  obtain ⟨u, hG, hb, hc, hw, i, j, t, π, o⟩ := m
  obtain ⟨-, p, -, -, -, s⟩ := h u hG hb hc hw
  obtain ⟨χ, l⟩ := o.2.2.2.2
  obtain ⟨y, l'⟩ := o.2.2.1.2
  have := s 2 v _ _ _ two_pos i j t
  have := p.wrong _ _ _ o.1.1 o.1.2
  have := p.forks _ (fun _ => _) o.2.1
  have := p.hits _ (fun _ _ => {y}) (fun _ => _) _ o.2.2.1.1 (by positivity) fun _ _ => l'
  have := p.steers (.classical 1) _ Unit χ (fun _ _ => True) (fun _ => _) _ (o.2.2.2.1 :) (by positivity) l
  trivial
def AtMet (l : List (ℕ × ℕ × ℕ × ℕ)) (l' : List (ℕ × ℕ × ℕ)) : Prop :=
  (∀ x ∈ l, HashedMet R C d g k a a' v x) ∧ ∀ x ∈ l', AesMet R C d g k a a' v 17 x
theorem atMet {y ρ ε l l'} (h : At R C d y ρ ε l l') (p : (∀ x ∈ l, (x.1, x.2.1) ∈ pairs) ∧ ∀ x ∈ l', (x.1, x.2.1) ∈ pairs) (i : Late R.In)
    (f : Finite R.In) : AtMet R C d g k a a' v l l' :=
  ⟨fun x m => hashedMet R C d g k a a' v (h.1 x m) (p.1 x m) i, fun x m => aesMet R C d g k a a' v (h.2 x m) (p.2 x m) i f⟩
end
theorem fin : Finite In := inferInstance
/-- Each set of the three rows, with a call of a hash of the key. -/
def Tables : Prop :=
  AtMet (Ascon128.short In) (fun K _ _ _ => Ascon128.shortCircuit In K) 9 (.inl 0) 0 0 1 0 [(12, 118, 17, 3867), (9, 114, 17, 3488)]
    [(11, 115, 3714), (9, 112, 3455), (7, 109, 3197)] ∧
  AtMet (Aes.aesSum In) (fun K _ _ _ => Aes.aesSumCircuit K) 15 (.inl 0) 0 0 1 0 [(17, 121, 18, 6940), (9, 115, 17, 4962)]
    [(11, 114, 5412), (7, 110, 4415)] ∧
  AtMet (Aes.aesMode In) (fun K _ _ _ => Aes.aesModeCircuit K) 15 (.inl 0) 0 0 1 0 [(14, 120, 17, 4975), (9, 115, 17, 4170)]
    [(10, 114, 4299), (7, 110, 3799)] ∧
  AesMet (Ascon128.short In) (fun K _ _ _ => Ascon128.shortCircuit In K) 9 (.inl 0) 0 0 1 0 19 (14, 117, 4061 + 28)
theorem tables : Tables :=
  ⟨atMet _ _ _ _ _ _ _ _ (Top.others In).1 (by decide) late fin, atMet _ _ _ _ _ _ _ _ (Top.others In).2.1 (by decide) late fin,
    atMet _ _ _ _ _ _ _ _ (Top.others In).2.2 (by decide) late fin, aesMet _ _ _ _ _ _ _ _ (Top.quick In) (by decide) late fin⟩
/-- The AES-sum row with hashed trees, 115 bits and 17 bytes: its oracles are tables, and its values are unique up to two openings. -/
def Values (Γ : Gadget) : Prop := let R := Aes.aesSum In; let C := Aes.aesSumCircuit (In := In) Γ.K; let z := sizes 115 15
  let L := R.lean Γ C 15 17 z (.derived ()) 0; let S := R.leanSystem Γ C 15 17 z (.derived ()); let E := Nizk.rom (.random (sumLaw In)) Pt.law
  Quantum.Tabled E all ∧ ∀ (e : Effort) m B, e.Fits all (B ()) → Short m B →
    ((R.frame _).core S).wrong E (R.frame _).truth B ≤ leanErr (nv L.S L.R) e m + (R.frame _).ambiguous S E B
theorem values_of {Γ} (β : Blk ≃ₗ[F2] Γ.K) (v : Even Γ 9 115) : Values Γ :=
  ⟨rom_eq .. ▸ Qrom.Normal.tabled_beside (Proof.whole_tabled (Proof.whole_random _) _) _, leanUnique _ _ _ _ Γ _ 15 17 115 _ _ (sum_meets.exact _ β) sum_meets.opens
    (priced v (by rw [v.τ]; decide +kernel) (by omega)) (Proof.whole_random _) _⟩
theorem values : Values (Crt.even 9 115) := values_of (basis 9 115) (even (by decide) rfl)
example {Γ} (h : Values Γ) := Top.upTo _ _ _ _ _ _ _ _ _ _ _ _ (unif Cipher.Dg) _ h.1 h.2
/-! ## Two openings -/
/-- A proof system that sends the witness. The game of two openings reads only the keys of the claims. -/
def sending (S W : Type) : Nizk.System (fun (_ : S) (_ : W) => True) Side W W :=
  { prove := fun _ w => pure (some w), verify := fun _ _ => pure true, once := False, σ := Unit, start := (), set := fun _ _ => none,
    simulate := fun _ _ => pure (none, ()), secret := id, guess := fun _ _ => [], extract := fun _ _ w => some w }
/-- Owners with a quantum query, a classical call and one key: in the game of Row.Binds at the AES-sum row, and at the three ideal primitives. -/
def Twice : Prop := Quantum.Tabled side all ∧
  (let A : Unit → Nizk.World (Aes.SumHash In) Side (List ((Met.row.toRow.frame Side id fun _ k => k).core (sending _ _)).Claim) := fun _ =>
      claiming [(0, 0, 0, 0)] (.inl (.inl 0)) (.inr 0) (.inl (.inl 1));
    Counted all (Sum.elim Sum.isLeft fun _ => false) 1 1 1 1 (A ()) ∧ Short 1 A) ∧
  (let A := Two (Two (Aes.SumHash In) Side) fun _ : Blk × Bool × Blk => Blk;
    let p : Prog _ A (List Aes.PK) := claiming [0] (.inr (0, true, 0)) (.inr (1, true, 0)) (.inr (0, false, 0));
    let p' : Prog _ A Aes.PK := visits 0 [.inl (.inl (.inl 0)), .inr (0, true, 0)];
    Counted all Sum.isRight 1 1 1 1 p ∧ Leaves (·.length ≤ 1) p ∧ Law.Calls Sum.isRight p' 1) ∧
  (let A := Two (Two (Aes.ModeHash In) Side) fun _ : Blk × Bool × Blk => Blk;
    let p : Prog _ A Aes.PK := claiming 0 (.inr (0, true, 0)) (.inr (1, true, 0)) (.inl (.inl (.inl 0)));
    let p' : Prog _ A Aes.PK := visits 0 [.inl (.inl (.inl 0)), .inr (0, true, 0)];
    Counted all seeds 1 1 1 1 p ∧ Law.Calls seeds p' 2) ∧
  let A := Two (Two (fun _ : Ascon128.Hash In => Ascon128.Block) Side) fun _ : Bool × Ascon128.Block => Ascon128.Block;
  let p : Prog _ A (List (Blk × Ascon128.Block)) := claiming [0] (.inr (true, 0)) (.inr (true, 1)) (.inr (false, 0));
  let p' : Prog _ A (Blk × Ascon128.Block) := visits 0 [.inl (.inl (.inl 0)), .inr (true, 0)];
  Counted all Sum.isRight 1 1 1 1 p ∧ Leaves (·.length ≤ 1) p ∧ Law.Calls Sum.isRight p' 1
theorem twice : Twice :=
  ⟨Proof.whole_tabled (Proof.whole_random _) _, ⟨claiming_counted .., claiming_leaves (by exact le_rfl) _ _ _⟩,
    ⟨claiming_counted .., claiming_leaves (by exact le_rfl) _ _ _, calls_visits le_rfl⟩, ⟨claiming_counted .., calls_visits le_rfl⟩,
    claiming_counted .., claiming_leaves (by exact le_rfl) _ _ _, calls_visits le_rfl⟩
example := Met.binds_one _ (.random (sumLaw In)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ twice.1 twice.2.1.1 twice.2.1.2
example := let h := (Top.idealBinds.2.1 In).2 _ _ _ 1 1 1 1 1 twice.1
  And.intro (h.1 _ twice.2.2.1.1 twice.2.2.1.2.1) (And.intro (h.2.1 _ twice.2.2.2.1.1) (h.2.2 _ twice.2.2.2.2.1 twice.2.2.2.2.2.1))
example := (Top.idealBinds.2.2 In _ _ _ 1 twice.1 (by norm_num)).1 _ twice.2.2.1.2.2
example := (Top.idealBinds.2.2 In _ _ _ 2 twice.1 (by norm_num)).2.1 _ twice.2.2.2.1.2
example := (Top.idealBinds.2.2 In _ _ _ 1 twice.1 (by norm_num)).2.2 _ twice.2.2.2.2.2.2
/-- The oracles of the AES-mode row with hashed trees are steady, with and without H′. -/
def Steadies (Γ : Gadget) : Prop := let R := Aes.aesMode In
  let L := R.lean Γ (Aes.aesModeCircuit Γ.K) 15 17 (sizes 115 15) (.derived ()) 0; let E := Env.random (Pt.law (S := L.S) (R := L.R) (X := L.X))
  Math.Steady (beside (.random (modeLaw In)) E) ∧
  Math.Steady (beside (.random (modeLaw In)) (beside E (.random fun _ : (R.PK × R.In) × R.Val => unif Cipher.Dg)))
theorem steadies_of (Γ) : Steadies Γ :=
  ⟨steady_of_tabled (Proof.whole_tabled (Proof.whole_beside (Proof.whole_random _) (Proof.whole_random _)) _),
    steady_of_tabled (Proof.whole_tabled (Proof.whole_beside (Proof.whole_random _)
      (Proof.whole_beside (Proof.whole_random _) (Proof.whole_random _))) _)⟩
theorem steadies : Steadies (Crt.even 9 115) := steadies_of _
example {Γ} (h : Steadies Γ) := namedOwners _ _ _ _ _ _ _ _ _ _ _ (Aes.aesMode In).toRow id (fun s k => (Aes.aesMode In).witness s k ∘ finSumFinEquiv) _
  ((Aes.aesMode In).leanSystem Γ (Aes.aesModeCircuit Γ.K) 15 17 (sizes 115 15) (.derived ())) _ _ _
  (fun c : Blk × Bool × Blk => aesBoth (.inr c.1, c.2)) h.2
/-! ## Bridges -/
section
variable {G Z : Type} {RG : G → Type} {t : ℕ} (R : Direct RG t) (C : Circuits R) (d : ℕ) (V : Z → Type) (g : G) (z : Z) (k : R.PK) (a a' : R.In) (v : R.Val)
/-- A tester that also calls the primitive, with hashed trees at x and with AES trees at x'. -/
def BridgeMet (x x' : ℕ × ℕ) : Prop := let R' := R.beside V
  (∀ Γ, Γ = Crt.even x.1 x.2 → ∃ β, Priced Γ d 17 x.2 (sizes x.2 d) ∧ 256 ≤ 8 * 17 * Γ.τ ∧
    let A : ((R'.frame _).user (R'.leanSystem Γ (C Γ.K β) d 17 (sizes x.2 d) (.derived ())) Cipher.Dg).Tester :=
      tester (.inl g) (.inr z) (.one (0 : Cipher.Dg)) ((k, a), v) (.act (.prove 0 a ())) (0, a');
    Asks A 1 1 ∧ Also A Sum.isLeft 1 1 2 ∧ Also A Sum.isRight 1 1 2) ∧
  ∃ u : Setting, u.G = Crt.even x'.1 x'.2 ∧ u.b = x'.2 ∧ u.c = 8 * 17 ∧ (R'.params u (C _ u.toK) d).Ok ∧ u.G.Exact ∧ Finite R.In ∧ Finite u.Lane ∧
    let A : ((R'.frame _).user (R'.aesSystem u (C _ u.toK) d) Cipher.Dg).Tester :=
      tester (.inl g) (.inr z) (.inr (.inl (0, true, 0))) ((k, a), v) (.act (.prove 0 a ())) (0, a');
    Asks A 1 1 ∧ Also A Sum.isLeft 1 1 2 ∧ Also A Sum.isRight 1 1 2
theorem bridgeMet {x x' : ℕ × ℕ} (p : x ∈ pairs ∧ (x.1, x.2, 17) ∈ Count.sets ∧ 2 ≤ x.1 ∧ 2 ≤ d ∧ x' ∈ pairs) (f : Finite R.In)
    (ok : ∀ u : Setting, u.G = Crt.even x'.1 x'.2 → u.b = x'.2 → u.c = 8 * 17 → u.Wired → (R.params u (C _ u.toK) d).Ok) :
    BridgeMet R C d V g z k a a' v x x' := by
  refine ⟨fun Γ hΓ => ?_, ?_⟩
  · have e := even p.1 hΓ
    obtain ⟨β⟩ := QFig.basis e
    exact ⟨β, priced e (e.τ ▸ p.2.1) p.2.2.2.1, by rw [e.τ]; omega, tester_asks _ _ _ _ _ _, tester_also _ _ _ _ _ _ _, tester_also _ _ _ _ _ _ _⟩
  obtain ⟨u, hG, hb, hc, hw, hl⟩ := (Witness.sets_exist _ p.2.2.2.2).2 17
  exact ⟨u, hG, hb, hc, ok u hG hb hc hw, (even p.2.2.2.2 hG).exact, f, hl, tester_asks _ _ _ _ _ _, tester_also _ _ _ _ _ _ _,
    tester_also _ _ _ _ _ _ _⟩
example {x x' ρ y r game I ε} {f : (z : Z) → V z} (h : BridgeMet R C d V g z k a a' v x x') (b : Bridge R C d ρ f y r game I ε)
    (b' : AesBridge R C d ρ f y r game I ε) (Γ : Gadget) (hΓ : Γ = Crt.even x.1 x.2) : True := by
  obtain ⟨β, p, l, c, d, e⟩ := h.1 Γ hΓ
  obtain ⟨u, -, -, -, ok, ex, i, j, c', d', e'⟩ := h.2
  have := And.intro (b Γ β _ _ _ _ p l _ _ _ _ _ _ _ c d e) (b' u 2 ok ex two_pos i j _ _ _ _ _ _ _ c' d' e'); trivial
end
/-- The AES-mode row, Ascon's 128-bit form, and the AES-sum row with AES trees. -/
def Bridges : Prop :=
  BridgeMet (Aes.aesMode In) (fun K _ _ _ => Aes.aesModeCircuit K) 15 (fun _ : Ciphers => Blk) (.inr (0, 0)) (.inr 0, true, 0) 0 0 1 0 (9, 115) (7, 110) ∧
  BridgeMet (Ascon128.short In) (fun K _ _ _ => Ascon128.shortCircuit In K) 9 (fun _ : Bool × Ascon128.Block => Ascon128.Block) (.inr (0, 0)) (true, 0)
    0 0 1 0 (9, 114) (7, 109) ∧
  ∃ u : Setting, u.G = Crt.even 7 110 ∧ u.b = 110 ∧ u.c = 8 * 17 ∧ let R := Aes.aesSum In; let C := Aes.aesSumCircuit (In := In) u.G.K
    (R.params u C 15).Ok ∧ u.G.Exact ∧ Finite u.Lane ∧
    let B : ((R.frame _).user (R.aesSystem u C 15) Cipher.Dg).Tester :=
      tester (.inl 0) (.inr (0, 0)) (.inr (.inl (0, true, 0))) ((0, 0), 0) (.act (.prove 0 0 ())) (0, 1);
    Asks B 1 1 ∧ Also B Sum.isRight 1 1 2
theorem bridges_met : Bridges := by
  refine ⟨bridgeMet _ _ _ _ _ _ _ _ _ _ (by decide +kernel) inferInstance fun u a b c w => ?_,
    bridgeMet _ _ _ _ _ _ _ _ _ _ (by decide +kernel) inferInstance fun u a b c w => ?_, ?_⟩
  · exact (aesFacts (mode_meets (In := In)) (c := 17) (by decide +kernel) (by decide : (7, 110) ∈ pairs)
      (Vole.Aes.Main.sets (7, 110) (by decide)) (by norm_num) (by omega) (by decide +kernel) u a b c w).1
  · exact (aesFacts (short_meets (In := In)) (c := 17) (by decide +kernel) (by decide : (7, 109) ∈ pairs)
      (Vole.Aes.Main.sets (7, 109) (by decide)) (by norm_num) (by omega) (by decide +kernel) u a b c w).1
  obtain ⟨u, a, b, c, w, l⟩ := (Witness.sets_exist (7, 110) (by decide)).2 17
  exact ⟨u, a, b, c, (aesFacts (sum_meets (In := In)) (c := 17) (by decide +kernel) (by decide : (7, 110) ∈ pairs)
    (Vole.Aes.Main.sets (7, 110) (by decide)) (by norm_num) (by omega) (by decide +kernel) u a b c w).1, (even (by decide) a).exact, l,
    tester_asks _ _ _ _ _ _, tester_also _ _ _ _ _ _ _⟩
/-! ## Quantum queries -/
theorem finite_st {G : Type} {RG : G → Type} {m} (R : Row RG m) [Finite R.In] (h : Finite (R.PK × R.Val × R.D × R.H)) : Finite R.St :=
  Finite.of_injective (β := R.In × R.PK × R.Val × R.D × R.H) (fun s => (s.x, s.pk, s.y, s.d, s.h)) (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl)
/-- Each of the three rows has finitely many statements and an exact circuit. -/
def Exacts (Γ : Gadget) : Prop :=
  (Finite (Ascon128.short In).St ∧ (Ascon128.short In).Exact (Ascon128.shortCircuit In Γ.K) (Size.dm 9 + 1)) ∧
  (Finite (Aes.aesSum In).St ∧ (Aes.aesSum In).Exact (Aes.aesSumCircuit Γ.K) (Size.dm 15 + 1)) ∧
  Finite (Aes.aesMode In).St ∧ (Aes.aesMode In).Exact (Aes.aesModeCircuit Γ.K) (Size.dm 15 + 1)
theorem exacts : ∀ x ∈ pairs, ∀ Γ, Γ = Crt.even x.1 x.2 → Exacts Γ := fun x p Γ hΓ =>
  let ⟨β⟩ := QFig.basis (even (τ := x.1) (b := x.2) p hΓ)
  ⟨⟨finite_st _ short_meets.finite.1, short_meets.exact _ β⟩, ⟨finite_st _ sum_meets.finite.1, sum_meets.exact _ β⟩,
    finite_st _ mode_meets.finite.1, mode_meets.exact _ β⟩
example (Γ hΓ) (h : Exacts Γ) := Top.freshHides.1 _ _ Cipher.Dg (9, 114, 17, 9) (by decide) Γ hΓ _ _ _ h.1.1 h.1.2
/-- The premises of Met.committed, and the costs of reading a key and of hashing an input. -/
theorem lifts : Met.Committed (Crt.even 9 115) ∧ (Aes.aesSum In).Costs Sum.isRight 0 1 :=
  ⟨Met.committed, ⟨0, fun _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ _ => ⟨le_rfl, fun _ => trivial⟩⟩
/-- The AES-sum row, where one hash gives the ground bits and Δ. -/
def Ended (Γ : Gadget) : Prop := ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D)
    (cut : Fin (ruled 115 15 D).num ≃ Fin (2 ^ (115 - 64) / 15) × Γ.Chal),
  let R := Aes.aesSum In; let C := Aes.aesSumCircuit (In := In) Γ.K; let z := ruled 115 15 D; let L := R.form Γ C 15 17 z (.keyed () 0) .hashed
  Nonempty (Script (S := L.S) C.rel z.Salt ↪ z.D) ∧ Whole (.random (sumLaw In)) ∧ Quantum.Tabled (.random (sumLaw In)) all ∧
  R.Exact C (Size.dm 15 + 1) ∧ R.Opens ∧ Γ.Exact ∧ Runs Γ 15 17 115 z ∧ (Ending.joint _ cut).Ok (S := L.S) (X := L.X) L.R
theorem ended_met : ∀ Γ, Γ = Crt.even 9 115 → Ended Γ := by
  intro Γ hΓ
  obtain ⟨D, i, j, ⟨cut⟩, ⟨e⟩⟩ := ruled_met In Γ hΓ
  have v : Even Γ 9 115 := even (by decide) hΓ
  clear hΓ
  obtain ⟨β⟩ := QFig.basis v
  refine ⟨D, i, j, cut, ⟨e⟩, Proof.whole_random _, Proof.whole_tabled (Proof.whole_random _) _, sum_meets.exact _ β, sum_meets.opens, v.exact,
    ⟨by rw [v.τ]; decide +kernel, v.depth, v.lead, v.exact, Nat.card_eq_fintype_card.symm.trans v.field, ?_, by omega, ?_⟩, trivial⟩
  · exact card_dg.ge.trans (card_le_of_injective (fun σ : Cipher.Dg => e ((Met.rowSt, σ, (0, 0, 0), ()), none, fun _ => none, none))
      fun _ _ h => congrArg (·.1.2.1) (e.injective h))
  · show 15 * (2 ^ (115 - 64) / 15 * 2 ^ 115) * 2 ^ 128 ≤ 2 ^ (64 + 115) * 2 ^ 115
    decide +kernel
example {Γ} (h : Ended Γ) : True := let ⟨_, _, _, cut, ⟨e⟩, w, _, x, _, _, r, ok⟩ := h
  have := Top.kept.2 _ _ _ _ _ Γ _ 15 17 115 _ _ _ (.joint _ cut) e (0 : Blk) w x r Bool.false_ne_true ok; trivial
/-- A player against one user, with the call c and a request for x, that names x. -/
def Seeks {Q : Type} {R : Q → Type} (S : Scheme Q R) (c : Q) (x : S.In) (a : S.Aux) : Prop :=
  let A : (S.system (S.lasting 1)).Player (Fin 1 × S.In × S.Aux) := fun _ => visits (0, x, a) [.inl c, .inr (.act (.prove 0 x a))]
  (∀ k, (Effort.classical 1).Fits Sum.isLeft (A k)) ∧ Sends Sum.isLeft A 1
theorem seeks {Q : Type} {R : Q → Type} (S : Scheme Q R) (c x a) : Seeks S c x a := ⟨fun _ => calls_visits le_rfl, fun _ => calls_visits le_rfl⟩
example {Q : Type} {R : Q → Type} {S : Scheme Q R} {E b c x a} (s : Served S E b) (h : Seeks S c x a) := s.gaps _ (fun _ _ => True) _ _ _ h.1 h.2
/-- The AES-sum row with digests and keyed coins, 115 bits and 17 bytes, with owners and a player that looks for a gap. -/
def Keeps (Γ : Gadget) : Prop := let R := Aes.aesSum In; let C := Aes.aesSumCircuit (In := In) Γ.K; let z := keyedSizes 115 15
  let L := R.form Γ C 15 17 z (.keyed () 0) .hashed; let D := R.told Γ C 15 17 z (.keyed () 0) .hashed (digests (S := L.S) L.R L.X) id rfl (0 : Blk)
  Whole (.random (sumLaw In)) ∧ Quantum.Tabled (.random (sumLaw In)) all ∧ R.Exact C (Size.dm 15 + 1) ∧ R.Opens ∧ Γ.Exact ∧ Runs Γ 15 17 115 z ∧
  L.sa.Room (2 ^ 256) ∧ (∃ π, Owned (D.F.scheme D.Γ Cipher.Dg).toVerifier (unif Cipher.Dg) (.inr ((0, 0), 0)) (0, 0, 0, π)) ∧
  Seeks (D.scheme.hashed Cipher.Dg) (.inr ((0, 0), 0)) (0 : In) ()
theorem keeps_of {Γ} (β : Blk ≃ₗ[F2] Γ.K) (v : Even Γ 9 115) : Keeps Γ := by
  unfold Keeps; intro R C z L D
  obtain ⟨r, a, -⟩ := keyed_runs (c := 17) (d := 15) (St := R.St) v (by rw [v.τ]; decide +kernel) (by omega) (by decide +kernel)
  have f : Size.LeanForm Γ 115 17 216 15 0 (leanOps L.G L.z (digests (S := L.S) L.R L.X) L.sa L.co) :=
    ⟨v.lead, v.field, v.products, v.bits, Nat.card_unique (α := Unit), rfl, rfl, Nat.card_unique (α := Unit), Nat.card_unique (α := Unit), rfl⟩
  obtain ⟨π⟩ := Met.some_proof f
  exact ⟨Proof.whole_random _, Proof.whole_tabled (Proof.whole_random _) _, sum_meets.exact _ β, sum_meets.opens, v.exact, r, a,
    ⟨π, owned _ _ _ digest late⟩, seeks _ _ _ _⟩
theorem keeps : Keeps (Crt.even 9 115) := keeps_of (basis 9 115) (even (by decide) rfl)
example {Γ} (h : Keeps Γ) := (Top.kept.1 _ _ _ _ _ Γ _ 15 17 115 (keyedSizes 115 15) (.keyed () 0) .hashed (0 : Blk) h.1 h.2.2.1 h.2.2.2.2.2.1).2 (.inr h.2.2.2.2.2.2.1)
end Vrf.Symmetric.Rows.Together
