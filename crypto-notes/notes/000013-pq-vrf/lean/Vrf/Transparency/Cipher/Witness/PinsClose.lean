import Vrf.Transparency.Cipher.Main.Page
import Vrf.Transparency.Cipher.Proof.Totals
import Vrf.Transparency.Cipher.Proof.Stalls
import Vrf.Transparency.Quantum.Proof.TreeHash
/-! # The headline claims joined to the totals

The games, reductions and counts are written out. If each assumption takes its ideal value, the games stay below 1/2 up to the
works of the page, for all numbers of quantum queries, both key sizes and each form. -/
noncomputable section
namespace Vrf.Transparency.Post.Joined
open Classical Common Fintype Vrf.Nizk Vrf.Vole Vrf.Core Vrf.Qrom Vrf.Math Transparency.Lists Nets Agreement

theorem sum3 {f : Bool → Bool → Fin 12 → ℝ} {x : ℝ} (h : ∀ b t j, |f b t j| ≤ x) : ∑ b, ∑ t, ∑ j, |f b t j| ≤ 48 * x :=
  (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun j _ => h b t j).trans_eq (by simp; ring)
theorem sum2 {f : Bool → Fin 12 → ℝ} {x : ℝ} (h : ∀ b j, |f b j| ≤ x) : ∑ b, ∑ j, |f b j| ≤ 24 * x :=
  (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun j _ => h b j).trans_eq (by simp; ring)
theorem sum1 {f : Fin 12 → ℝ} {x : ℝ} (h : ∀ j, f j ≤ x) : 2 * ∑ j, f j ≤ 24 * x :=
  (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => h j) zero_le_two).trans_eq (by simp; ring)
theorem unchained {F : Vole.Whole} {Key Pub U Y S I : Type} {C : Keys F.G.K Key Pub U Y} {rel : S → Key × Key → Prop}
    {J : I → Job C rel} {φ : Form F J} (h : φ ≠ .digests) (r W) : shapeSound φ.chained r W = 3 * W / 2 ^ 128 := by
  cases φ <;> first | exact absurd rfl h | rfl

/-- Pin: the Ascon directory. The audits stay below 1/2 up to 2^123 on whole transcripts, and privacy up to 2^110. -/
theorem ascon (X S : Type) [Fintype S] [Nonempty S] (long) (c b q d h : ℕ) (W : ℝ) (o e)
    (φ : Form (asconSet c b) ((asconRotation _ S long).jobs (ν := 18) o 3)) (hc : 2 ^ 20 ≤ c) (hb : 256 ≤ b)
    (hW : work q d (h + 2 ^ 65) ≤ W) :
    let L := Alternating.labelling (S := S) (E (long := long)); let Ψ := φ.suite e 1058
    (∀ (G Pk D N : Type) (R : G → Type) (H : Env G R) (pub : Pk → _) (T : Merkle.Tree Pk F320 D N), Core.Whole H →
      φ ≠ .digests → W ≤ 2 ^ 123 → let V := Core.beside H Ψ.E₀
      (∀ B, Counted all Sum.isRight 1 q d h B → doubles L.opens V (Twice.namer pub B) ≤ W / 2 ^ 184 →
        V.Pr ((·.isSome) <$> Twice.collider T B) ≤ (W ^ 2 + W) / 2 ^ 256 → Twice.forks L pub T Ψ.Γ V B ≤ 1 / 2) ∧
      ∀ B, T.Apart → Counted all Sum.isRight 1 q d h B → doubles L.opens V (Run.namer pub B) ≤ W / 2 ^ 184 →
        V.Pr ((·.isSome) <$> Run.collider T B) ≤ (W ^ 2 + W) / 2 ^ 256 → Run.forks L pub T Ψ.Γ V B ≤ 1 / 2) ∧
    ∀ cut (A : Attacker _ X F320 F320 _ _ Ψ.V Ψ.P 12), let V := world (.random Alternating.keyLaw) (fun _ => unif F320) Ψ.E₀
      let F b := stored Ψ.keep (run cut b A)
      W ≤ 2 ^ 110 → (∀ l, ∀ s ∈ cut l, s ⊆ l) → Queries Sum.isRight q d h A → (∀ b, Law.Calls onProve (run cut b A) (2 ^ 40)) →
      (∀ j : Fin 12, lonely L V j ≤ 4 / 2 ^ 184) → (∀ b two (t : Fin 12),
        |fresh L V t (teller L Ψ.T two t ((fun r => r.1 ∧ (two → r.2 = some t)) <$> F b))| ≤ modeFigure 1 W) →
      |V.Pr (L.real Ψ.Γ (Prod.fst <$> F false)) - V.Pr (L.real Ψ.Γ (Prod.fst <$> F true))| ≤ 1 / 2 := by
  intro L Ψ
  obtain ⟨x, x', y⟩ := asconPage X S long c b q d h W o e φ hc hb hW
  have w : 0 ≤ W := (sq_nonneg _).trans hW
  refine ⟨fun G Pk D N R H pub T t n m => ?_, fun cut A m u v z l f => ?_⟩
  · have k := auditTotals.1.1 W w m
    rw [unchained n] at x x'
    exact ⟨fun B a r s => (x G Pk D N R H pub T B t a).trans ((add_le_add (add_le_add le_rfl r) s).trans k),
      fun B p a r s => (x' G Pk D N R H pub T B t p a).trans ((add_le_add (add_le_add le_rfl r) s).trans k)⟩
  · rw [← φ.keep_eq e (r := 1058)] at y
    exact (y cut A u v z).trans ((add_le_add (add_le_add le_rfl (sum1 l)) (sum3 f)).trans ((totals φ.ciphered).1.1 W w m))
/-- Pin: the AES directory, at 2^122 for the audits and 2^113 for privacy. -/
theorem aes (X S : Type) [Fintype S] [Nonempty S] (P : Block.Padding X Block) (H₀ : Env S fun _ => Block) (c b q d h : ℕ) (W : ℝ) (o e)
    (φ : Form (aesSet c b) ((aesRotate _ S P).jobs (ν := 18) o 3)) (hc : 2 ^ 20 ≤ c) (hb : 256 ≤ b) (hH : Core.Whole H₀)
    (hW : work q d (h + 2 ^ 65) ≤ W) :
    let L := Block.labelling (S := S) aesPerm P; let Ψ := φ.suite e 1386
    (∀ (G Pk D N : Type) (R : G → Type) (H : Env G R) (pub : Pk → _) (T : Merkle.Tree Pk Block D N), Core.Whole H →
      φ ≠ .digests → W ≤ 2 ^ 122 → let V := Core.beside H Ψ.E₀
      (∀ B, Counted all Sum.isRight 1 q d h B → doubles L.opens V (Twice.namer pub B) ≤ 2 * W / 2 ^ 128 →
        V.Pr ((·.isSome) <$> Twice.collider T B) ≤ (W ^ 2 + W) / 2 ^ 256 → Twice.forks L pub T Ψ.Γ V B ≤ 1 / 2) ∧
      ∀ B, T.Apart → Counted all Sum.isRight 1 q d h B → doubles L.opens V (Run.namer pub B) ≤ 2 * W / 2 ^ 128 →
        V.Pr ((·.isSome) <$> Run.collider T B) ≤ (W ^ 2 + W) / 2 ^ 256 → Run.forks L pub T Ψ.Γ V B ≤ 1 / 2) ∧
    ∀ cut (A : Attacker _ X Block Block _ _ Ψ.V Ψ.P 12), let V := world H₀ (fun x => .pure (P.pad x)) Ψ.E₀
      let F b := stored Ψ.keep (run cut b A)
      W ≤ 2 ^ 113 → (∀ l, ∀ s ∈ cut l, s ⊆ l) → Queries Sum.isRight q d h A → (∀ b, Law.Calls onProve (run cut b A) (2 ^ 40)) →
      (∀ j : Fin 12, lonely L V j ≤ 10 / 2 ^ 128) → (∀ b two (t : Fin 12), |prp V (fun k => aesPerm k)
        (ciphered P (teller L Ψ.T two t ((fun r => r.1 ∧ (two → r.2 = some t)) <$> F b)))| ≤ √(W / 2 ^ 128)) →
      |V.Pr (L.real Ψ.Γ (Prod.fst <$> F false)) - V.Pr (L.real Ψ.Γ (Prod.fst <$> F true))| ≤ 1 / 2 := by
  intro L Ψ
  obtain ⟨x, x', y⟩ := aesPage X S P H₀ c b q d h W o e φ hc hb hH hW
  have w : 0 ≤ W := (sq_nonneg _).trans hW
  refine ⟨fun G Pk D N R H pub T t n m => ?_, fun cut A m u v z l f => ?_⟩
  · have k := auditTotals.2.1.1 W w m
    rw [unchained n] at x x'
    exact ⟨fun B a r s => (x G Pk D N R H pub T B t a).trans ((add_le_add (add_le_add le_rfl r) s).trans k),
      fun B p a r s => (x' G Pk D N R H pub T B t p a).trans ((add_le_add (add_le_add le_rfl r) s).trans k)⟩
  · rw [← φ.keep_eq e (r := 1386)] at y
    refine (y cut A u v z).trans ((add_le_add (add_le_add le_rfl (sum1 l)) (sum3 f)).trans ((totals φ.ciphered).2.1.1 W w ?_))
    exact m.trans (by split <;> norm_num)
open Anchored in
/-- Pin: Theorem 3 on whole transcripts stays below 1/2 up to 2^122, beside collisions, for any number of rotations. -/
theorem histories (X S C Sd A G N : Type) [Fintype S] [Nonempty S] [Fintype Sd] [Nonempty Sd] (R : G → Type) (E : Env G R)
    (long) (c b n q d h q' d' h' : ℕ) (W : ℝ) (o o' e) (H : Anchored.Hash X S F320 C Sd) (T : Merkle.Tree (Pk S F320) F320 F320 N)
    (φ : Form (asconSet c b) (anchoredJobs _ S long (ν := 18) (ν' := 16) o o' 3)) (hc : 2 ^ 20 ≤ c) (hb : 256 ≤ b) (hE : Core.Whole E)
    (hW : work q d (h + 2 ^ 65) ≤ W) (hW' : work q' d' (h' + n + 1) ≤ W) :
    let Ψ := φ.suite e 1812; let γ := Nets.cipher long
    let V := Core.beside (Core.beside E (.random fun _ : Closing S F320 C A => unif ((Fin 4 → F320) × Sd))) Ψ.E₀
    ∀ B, φ ≠ .digests → W ≤ 2 ^ 122 → T.Apart → γ.Sums (2 ^ 40) (1 / 2 ^ 128) → Counted all Sum.isRight 1 q d h B →
    Counted all (· matches .inl (.inr _)) 1 q' d' h' B → doubles (gives γ) V ((bound γ H ·.toFork) <$> B) ≤ W / 2 ^ 184 →
    Rooted.forks (n := n) γ H T Ψ.Γ V B (2 ^ 40) ≤
      1 / 2 + V.Pr ((·.isSome) <$> collider (rootedClashes γ H T) (Sum.elim (Clash H) T.Holds) B) := by
  intro Ψ γ V B k m a s u v r
  have x := historyPage X S C Sd A G N R E long c b n q d h q' d' h' W o o' e H T φ hc hb hE hW hW' B a s u v
  rw [unchained k] at x
  exact x.trans (add_le_add ((add_le_add le_rfl r).trans (auditTotals.2.2.1.1 W ((sq_nonneg _).trans hW) m)) le_rfl)
open Anchored in
/-- Pin: Theorem 4 stays below 1/2 up to 2^111, for each first generation and set of hidden names. -/
theorem hidden (X S C Sd : Type) [Fintype S] [Nonempty S] [Fintype Sd] [Nonempty Sd] [Inhabited C] (long)
    (c b a u l s q d h first : ℕ) (W : ℝ) (o o' e dig le cutA cut) (hid : X → Prop)
    (φ : Form (asconSet c b) (anchoredJobs _ S long (ν := 18) (ν' := 16) o o' 3)) (hc : 2 ^ 20 ≤ c) (hb : 256 ≤ b)
    (hW : work q d (h + 2 ^ 65) ≤ W) (ha : 12 * a ≤ 2 ^ 40) (hn : u + l + 11 * (3 * s + 2) ≤ 2 ^ 40) :
    let Ψ := φ.suite e 1812; let γ := Nets.cipher long; let L := Anchored.labelling γ.E; let V := anchoredWorld Ψ.E₀
    ∀ A : Anchored.Attacker X _ S F320 _ C Ψ.P Sd Ψ.V 12, let M b := Anchored.run γ dig le cutA cut first hid b A
    let B b := stored Ψ.keep (sealed γ (M b))
    W ≤ 2 ^ 111 → (∀ l, ∀ s ∈ cutA l, s ⊆ l) → (∀ l, ∀ s ∈ cut l, s ⊆ l) → (∀ r, r.length ≤ a → (cutA r).length ≤ s) →
    (∀ r, r.length ≤ a → (cut r).length ≤ s) → Orders A a u l → Asks Sum.isRight q d h A →
    (∀ j : Fin 12, lonely L V j ≤ 4 / 2 ^ 184) → (∀ b (t : Fin 12), |fresh L V t (teller L Ψ.T false t (B b))| ≤ modeFigure 1 W) →
    (∀ b, |sealing V further (fun k => γ.E k) (sealer γ Ψ.T Ψ.keep (M b))| ≤ modeFigure 4 W) →
    |V.Pr (L.real Ψ.Γ (B false)) - V.Pr (L.real Ψ.Γ (B true))| ≤ 1 / 2 := by
  intro Ψ γ L V A M B m h1 h2 h3 h4 h5 h6 x y z
  have p := hiddenPage X S C Sd long c b a u l s q d h first W o o' e dig le cutA cut hid φ hc hb hW ha hn A h1 h2 h3 h4 h5 h6
  simp only [← φ.keep_eq e (r := 1812)] at p
  have z' := (Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => z b).trans_eq (show _ = 2 * modeFigure 4 W by simp)
  refine p.trans ((add_le_add (add_le_add (add_le_add (add_le_add le_rfl (sum1 x)) (sum2 y)) z') le_rfl).trans
    ((totals φ.ciphered).2.2.1 W ((sq_nonneg _).trans hW) ?_))
  exact m.trans (by split <;> norm_num)
open Anchored in
/-- Witness: entries have a finite code that is one to one on epochs below `2^64`. -/
theorem coded (S F C : Type) [Fintype S] [Fintype F] [Fintype C] : ∃ (I : Type) (_ : Fintype I) (enc : Placed S F C → I),
    Set.InjOn enc {x | x.2.2.epoch < 2 ^ 64} := by
  refine ⟨(Bool × S × F) × (F × F × F × F) × (Bool × Bool) × C × Fin (2 ^ 64), inferInstance, fun x => ((x.1.odd, x.1.seed, x.1.c),
    (x.2.1, x.2.2.t, x.2.2.c, x.2.2.e), (x.2.2.kind = .carried, x.2.2.kind = .update), x.2.2.com, Fin.ofNat _ x.2.2.epoch), ?_⟩
  rintro ⟨⟨_, _, _⟩, _, _, _, _, k, _, a⟩ (ha : a < _) ⟨⟨_, _, _⟩, _, _, _, _, k', _, b⟩ (hb : b < _) h
  simp only [Prod.mk.injEq, Fin.ext_iff, Fin.ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  obtain ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, h, rfl, rfl⟩ := h
  cases k <;> cases k' <;> simp_all
open Merkle in
/-- Pin: the terms for the tree's hash in both audits, and for the digest in Theorem 3, at each number of quantum queries. -/
theorem hashes {G Z Q U Y Pub Pk D N P X Key S F Sh C Sd A I : Type} {R : G → Type} {V : Z → Type} {R' : Q → Type} [Fintype (Point Pk Y D N)]
    [Fintype N] [Nonempty N] [Field F] [Fintype F] [AddCommGroup Sh] [Fintype I] (zero : N) (bits : List (Y → Bool)) (x₀ : Point Pk Y D N)
    (W : Env (G ⊕ Z) (Two R V)) (W' : Env Q R') (q d h m n top : ℕ) (c : Anchored.Cipher Key F Sh) (H : Anchored.Hash X S F C Sd)
    (enc : Anchored.Placed S F C → I) (i₀ : I) : let b (k : ℕ) (M : ℝ) := (work q d (h + k + 3) ^ 2 + work q d (h + k + 3)) / M
    (Quantum.Tabled W all → (∀ B, Counted (Sum.elim all all) Sum.isLeft 1 q d h B →
      (overHashes fun g : Point Pk Y D N → N => W.Pr ((·.isSome) <$>
        Twice.collider (U := U) (Pub := Pub) (P := P) ⟨g, zero, bits⟩ (Select.given g B))) ≤ b (2 * (bits.length + 3)) (card N)) ∧
      ∀ B, Counted (Sum.elim all all) Sum.isLeft 1 q d h B → Leaves (fun o => (o.leaves o.e).length ≤ m ∧ (o.leaves o.e').length ≤ m) B →
        (overHashes fun g : Point Pk Y D N → N => W.Pr ((·.isSome) <$> Run.collider (U := U) (Pub := Pub) (P := P) ⟨g, zero, bits⟩ (Select.given g B))) ≤
          b (2 * (2 * (bits.length + 3) + (bits.length + 2) * m)) (card N)) ∧
    (Quantum.Tabled W' all → Set.InjOn enc {x | x.2.2.epoch < top} → ∀ B, Counted (Sum.elim all all) Sum.isLeft 1 q d h B →
      Leaves (fun o : Anchored.Fork X Key S F Sh C A P n => opened' o.a + opened' o.a' + ∑ j, (o.g j).entries.length ≤ m) B →
      (overHashes fun g => W'.Pr ((fun o => ∃ x ∈ clashes c { H with digest := g ∘ enc } o, x.1 ≠ x.2 ∧ g (enc x.1) = g (enc x.2) ∧
        x.1.2.2.epoch < top ∧ x.2.2.2.epoch < top) <$> Select.given g B)) ≤ b m (card F)) :=
  ⟨fun t => have x := treeHash G U Y Pub Pk D N Z P R V zero bits x₀ W all q d h m t
    ⟨fun B k => (x.1 B k).2.2, fun B k l => (x.2 B k l).2.2⟩, fun t j B k l => by
    simpa only [Clash, and_assoc, Function.comp] using
      ((historyHash X Key S F Sh C Sd A P Unit Q R' n c H W' all q d h m 0 t).2.1 I enc top i₀ B j k l).2.2⟩
/-- Pin: completeness of the Ascon directory's forms, at each number of quantum queries. -/
theorem complete (S G : Type) [Fintype S] [Nonempty S] (long) (c b q d h : ℕ) (o e) (RG : G → Type) (E : Env G RG)
    (φ : Form (asconSet c b) ((asconRotation _ S long).jobs (ν := 18) o 3)) (B) (hb : 256 ≤ b) :
    let J := (asconRotation (asconSet c b).G.K S long).jobs (ν := 18) o 3; let Ψ := φ.suite e 1058
    (∀ i, Finite (J i).A.St ∧ Nonempty ((J i).live _).St) → Quantum.Tabled E all → Counted (Sum.elim all all) Sum.isRight 1 q d h B →
    Leaves (fun x => ∃ i, ∃ t : ((J i).live _).St, (J i).claim t.1 = x.1) B →
    Ψ.Γ.incomplete (Core.beside E Ψ.E₀) B ≤ 5 * (work q d (h + 1) * (asconSet c b).faker.stuck) := fun n t k l =>
  (formsComplete _ _ _ _ _ _ _ _ e _ _ 1058 φ G RG E all B q d h (coveredAt c 1 b hb).1
    n ((n none).2.elim fun t => ⟨((asconRotation _ S long).job o).claim t.1, 0, 0⟩) t k l).trans_eq (by simp)
end Vrf.Transparency.Post.Joined
