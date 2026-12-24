import Vrf.Transparency.Cipher.Witness.FormPins
import Vrf.Transparency.Cipher.Proof.Stalls
import Vrf.Transparency.Cipher.Proof.Complete
import Vrf.Transparency.Witness.Systems
/-! # Controls and instances that read the headline claims -/
noncomputable section
namespace Vrf.Transparency.Post.PagePins
open Classical Common Fintype Vrf.Nizk Vrf.Vole Vrf.Core Vrf.Qrom Transparency.Lists Toy Labelling Merkle

/-! ## The audits -/
section
open Agreement Agreement.Small
variable {Z : Type} (V : Z → Type)
/-- A verifier that accepts everything, on any oracles. -/
def lax : System L.rel V (F8 × F8) Unit := bare _ (fun _ w => pure (some w)) fun _ _ => pure true
variable {V} {G α β : Type} {R : G → Type} (E : Env (G ⊕ Z) (Two R V)) (p : World R V β)
theorem lax_wins {o : α} {l win} (h : win o) : wins (lax V) E ((fun _ => o) <$> p) l win = 1 := by
  refine pr_one E (Hop.leaves_bind (P := (· = o)) (Hop.leaves_map _ fun _ => rfl) fun a e =>
    Hop.leaves_bind (P := fun ok => ∀ v ∈ ok, v = true) ?_ fun _ ok => ⟨ok, e ▸ h⟩)
  generalize l a = l
  induction l with
  | nil => exact nofun
  | cons x l ih => rw [System.verdicts_cons]; exact leaves_map_iff.2 (leaves_mono ih fun _ h => List.forall_mem_cons.2 ⟨rfl, h⟩)
theorem no_break (s : α → List _) (B) : E.Pr ((·.isSome) <$> collider s T.Holds B) = 0 := by
  rw [pr_collider]; exact pr_zero E (Hop.leaves_map _ fun _ ⟨b, _, h⟩ => free_safe _ b h)
theorem no_double (B) : doubles L.opens E B = 0 :=
  pr_zero E (Hop.leaves_map _ fun _ ⟨_, _, _, _, n, a, b⟩ => n (F8.E_key _ _ _ (a.trans b.symm)))
/-- A rotation that moves the entry to a false label. -/
def moved : Rn := let o := Agreement.Small.run (some [(3, 2)]) [(2, true)]
  { o with proofs := o.proofs ++ [(.rotate (pub (false, 1)) (pub (true, 3)) [(3, 2)], 1, 3)] }
theorem moved_wins : moved.Passes pub T (moved.proofs.map (·.1)) ∧ ¬ moved.Agrees := by
  have l := looks (some [(3, 2)]) (leaves := [(2, true)]) (by simp)
  have up {s} (m : s ∈ (Agreement.Small.run (some [(3, 2)]) [(2, true)]).proofs.map (·.1)) : s ∈ moved.proofs.map (·.1) :=
    List.map_subset _ (List.subset_append_left ..) m
  refine ⟨⟨⟨fun i _ => Agreement.Small.distinct (some [(3, 2)]) (leaves := [(2, true)]) (by simp) i, fun _ _ => rfl, fun _ _ => nofun, fun i h rows e => ?_⟩, zero_le_one,
    ⟨l.1.1.imp fun _ x => ⟨up x.1, x.2⟩, l.1.2⟩, ⟨l.2.1.1.imp fun _ x => ⟨up x.1, x.2⟩, l.2.1.2⟩⟩, fun h => ?_⟩
  · obtain rfl : i = 0 := Nat.lt_one_iff.1 h
    obtain rfl := Option.some.inj e
    refine ⟨⟨?_, ?_, ?_⟩, fun r m => ⟨_, .tail _ (.tail _ (.tail _ (.head _))), m⟩⟩ <;> simp only [find_eq] <;> decide +kernel
  · have := l.2.2.2.symm.trans (h.1 true l.2.2.1)
    rw [find_eq] at this; revert this; decide +kernel
/-- Control: on any oracles and after any counted queries, a verifier that accepts everything fails each audit at each error below 1,
the second across a rotation. -/
theorem lax_fails (T' E₀ keep sound hide) (q d h : ℕ) (p : World (fun _ : Empty => Unit) V β) (c : Counted all Sum.isRight 1 q d h p) {ε : ℝ} (e : ε < 1) :
    let Ψ : Suite L.rel := ⟨_, _, _, V, lax V, T', E₀, keep, sound, hide⟩
    ¬ AnswersAt L Ψ q d h ε ∧ ¬ StaysAt L Ψ q d h ε := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · obtain ⟨o, ho⟩ : ∃ o : Small.Tw, Looks pub T (o.proofs.map (·.1)) o.root o.u o.a ∧ Looks pub T (o.proofs.map (·.1)) o.root o.u o.a' ∧
      o.a.2.leaf ≠ o.a'.2.leaf := ⟨_, Small.twoLabels_wins (false, 1) (y := 3) (y' := 4) 1 1 (by decide)⟩
    have := a _ _ _ _ _ .closed pub T _ (Core.Proof.whole_fixed _) (c.map fun _ => o)
    have w : Twice.forks L pub T (lax V) (Core.beside .closed E₀) ((fun _ => o) <$> p) = 1 := lax_wins _ p ho
    have w := w.ge.trans (this.trans_eq (congrArg₂ (ε + · + ·) (no_double _ _) (no_break _ _ _)))
    linarith
  · obtain ⟨o, ho⟩ : ∃ o : Rn, o.Passes pub T (o.proofs.map (·.1)) ∧ ¬ o.Agrees := ⟨_, moved_wins⟩
    have := a _ _ _ _ _ .closed pub T _ (Core.Proof.whole_fixed _) free_apart (c.map fun _ => o)
    have w : Run.forks L pub T (lax V) (Core.beside .closed E₀) ((fun _ => o) <$> p) = 1 := lax_wins _ p ho
    have w := w.ge.trans (this.trans_eq (congrArg₂ (ε + · + ·) (no_double _ _) (no_break _ _ _)))
    linarith
/-- A verifier that checks lookups and accepts every rotation. -/
def loose (V : Z → Type) : System L.rel V (F8 × F8) Unit :=
  bare _ (fun _ w => pure (some w)) fun s w => pure (decide (s matches .rotate .. ∨ L.rel s w))
/-- Control: it fails the audited game, where only a rotation can be false. -/
theorem loose_fails (T' E₀ keep sound hide) (q d h : ℕ) (p : World (fun _ : Empty => Unit) V β) (c : Counted all Sum.isRight 1 q d h p) {ε : ℝ}
    (e : ε < 1) : ¬ StaysAt L ⟨_, _, _, V, loose V, T', E₀, keep, sound, hide⟩ q d h ε := fun a => by
  obtain ⟨o, ok, ho⟩ : ∃ o : Rn, (∀ x ∈ o.proofs, x.1 matches .rotate .. ∨ L.rel x.1 x.2) ∧ o.Passes pub T (o.proofs.map (·.1)) ∧ ¬ o.Agrees :=
    ⟨_, fun x m => (List.mem_append.1 m).elim (fun m => .inr (Agreement.Small.proofs _ _ x m)) fun m => .inl (List.mem_singleton.1 m ▸ rfl), moved_wins⟩
  have := a _ _ _ _ _ .closed pub T _ (Core.Proof.whole_fixed _) free_apart (c.map fun _ => o)
  have w : Run.forks L pub T (loose V) (Core.beside .closed E₀) ((fun _ => o) <$> p) = 1 := by
    refine pr_one _ (Hop.leaves_bind (P := (· = o)) (Hop.leaves_map _ fun _ => rfl) fun a e =>
      Hop.leaves_bind (P := fun ok => ∀ v ∈ ok, v = true) ?_ fun _ ok => ⟨ok, e ▸ ho⟩)
    subst e
    dsimp only
    generalize a.proofs = l at ok
    induction l with
    | nil => exact nofun
    | cons x l ih =>
      rw [System.verdicts_cons]
      exact leaves_map_iff.2 (leaves_mono (ih fun y m => ok y (.tail _ m)) fun _ h => List.forall_mem_cons.2 ⟨decide_eq_true (ok x (.head _)), h⟩)
  have w := w.ge.trans (this.trans_eq (congrArg₂ (ε + · + ·) (no_double _ _) (no_break _ _ _)))
  linarith
/-- Witness: one query in superposition is such a program. -/
theorem one_query : Counted all Sum.isRight 1 1 1 0
    (Pins.differ.via fun z => call (Sum.inr z) : World (fun _ : Empty => Unit) (fun _ : Fin 2 => ZMod 2) Prop) :=
  (Pins.differ_needs (A := Two (fun _ : Empty => Unit) fun _ : Fin 2 => ZMod 2) (fun z => call (Sum.inr z)) (fun | .inr z => call z)
    all Sum.isRight (fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩)
    (fun | .inr _ => ⟨rfl, le_rfl, fun _ => trivial⟩) fun _ => rfl).1
end

/-! ## Privacy -/
/-- Pin: on each suite and at all counts the bound has two terms for second keys and four for each generation, and no more. -/
theorem terms {G X U Y Key Pub : Type} {R : G → Type} (L : Labelling R U Y Key Pub) (Ψ : Suite L.rel) (E νX keep) (N : ℕ) [NeZero N]
    (q d h n : ℕ) (ε m : ℝ) (a : PrivateAt (X := X) L Ψ E νX keep (fun _ _ => m) N q d h n ε) :
    0 ≤ ε + 2 * ∑ j : Fin N, lonely L (world E νX Ψ.E₀) j + 4 * N * |m| := by
  have := (abs_nonneg _).trans (a (fun l => [l]) (pure False) (by simp)
    ((Counted.classical (p := pure False) (h := 0) trivial).mono zero_le_one zero_le zero_le zero_le) fun _ => ⟨zero_le, fun _ => trivial⟩)
  simp only [Finset.sum_const, Finset.card_univ, card_bool, card_fin, nsmul_eq_mul] at this
  push_cast at this; linarith

/-! ## The page's claims at one point -/
theorem spent : Core.work (2 ^ 40 : ℕ) (2 ^ 40 : ℕ) ((2 ^ 64 : ℕ) + 2 ^ 65) ≤ 2 ^ 100 := by
  have a : √(((2 ^ 64 : ℕ) : ℝ) + 2 ^ 65) ≤ 2 ^ 33 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
  have b : √(((2 ^ 40 : ℕ) : ℝ) * (2 ^ 40 : ℕ)) = 2 ^ 40 := by rw [Real.sqrt_mul_self (by positivity)]; norm_num
  rw [Core.work, b]
  calc _ ≤ ((2 : ℝ) ^ 33 + 2 * 2 ^ 40) ^ 2 := by gcongr
    _ ≤ _ := by norm_num
/-- Pin: the error of soundness is that of `SoundFigures`. -/
theorem sound_pin (r : ℕ) (W : ℝ) : shapeSound true r W = W / 2 ^ 129 + Select.chainBound W (3 / 2 ^ 128) (2 ^ 256) (r + 4) ∧
    shapeSound false r W = 3 * W / 2 ^ 128 := ⟨rfl, rfl⟩
theorem sound_at (x : Bool) : 5 * shapeSound x 1058 (2 ^ 100) ≤ 1 / 2 ∧ 5 * shapeSound x 1386 (2 ^ 100) ≤ 1 / 2 ∧
    6 * shapeSound x 1812 (2 ^ 100) ≤ 1 / 2 := by
  obtain ⟨a, b, -⟩ := soundFigures.1 (2 ^ 100) (by positivity)
  cases x
  · simp only [(sound_pin _ _).2]; norm_num
  · exact ⟨a (by norm_num), b (by norm_num)⟩
theorem hide_at (x : Bool) : 2 * (6 * shapeErr x (2 ^ 100)) ≤ 1 / 2 ^ 9 ∧ 2 * (5 * shapeErr x (2 ^ 100)) ≤ 1 / 2 ^ 9 := by
  have a := (shape_between x (W := 2 ^ 100) (by positivity) (by norm_num)).2
  have s : √(2 ^ 100 / 2 ^ 128 : ℝ) = 1 / 2 ^ 14 := by rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]; norm_num
  rw [s] at a
  cases x <;> norm_num at a ⊢ <;> constructor <;> linarith
variable (X S : Type) [Fintype S] [Nonempty S]
/-- At `2^40` queries in `2^40` rounds and `2^64` classical ones, with either size of key and in each form, the errors of the proofs are at most
1/2 in the audits and `2^-9` in Theorem 2. -/
theorem ascon (long o e) (φ : Form (asconSet (2 ^ 20) 256) ((asconRotation _ S long).jobs (ν := 18) o 3)) :
    let L := Alternating.labelling (S := S) (Nets.E (long := long)); let Ψ := φ.suite e 1058
    AnswersAt L Ψ (2 ^ 40) (2 ^ 40) (2 ^ 64) (1 / 2) ∧ StaysAt L Ψ (2 ^ 40) (2 ^ 40) (2 ^ 64) (1 / 2) ∧
    PrivateAt (X := X) L Ψ (.random Alternating.keyLaw) (fun _ => unif Math.F320) Ψ.keep
      (fresh L (world (.random Alternating.keyLaw) (fun _ => unif Math.F320) Ψ.E₀)) 12 (2 ^ 40) (2 ^ 40) (2 ^ 64) (2 ^ 40) (1 / 2 ^ 9) :=
  have ⟨a, b, c⟩ := asconPage X S long _ _ _ _ _ _ o e φ le_rfl le_rfl spent
  ⟨a.mono (sound_at _).1, b.mono (sound_at _).1, φ.keep_eq e ▸ c.mono (hide_at _).2⟩
theorem aes (P : Block.Padding X Nets.Block) (o e) (φ : Form (aesSet (2 ^ 20) 256) ((aesRotate _ S P).jobs (ν := 18) o 3)) :
    let L := Block.labelling (S := S) Nets.aesPerm P; let Ψ := φ.suite e 1386; let H := Env.random fun _ : S => unif Nets.Block
    AnswersAt L Ψ (2 ^ 40) (2 ^ 40) (2 ^ 64) (1 / 2) ∧ StaysAt L Ψ (2 ^ 40) (2 ^ 40) (2 ^ 64) (1 / 2) ∧
    PrivateAt L Ψ H (fun x => .pure (P.pad x)) Ψ.keep (fun _ D => prp (world H (fun x => .pure (P.pad x)) Ψ.E₀) (fun k => Nets.aesPerm k)
      (Post.ciphered P D)) 12 (2 ^ 40) (2 ^ 40) (2 ^ 64) (2 ^ 40) (1 / 2 ^ 9) :=
  have ⟨a, b, c⟩ := aesPage X S P _ _ _ _ _ _ _ o e φ le_rfl le_rfl (Core.Proof.whole_random _) spent
  ⟨a.mono (sound_at _).2.1, b.mono (sound_at _).2.1, φ.keep_eq e ▸ c.mono (hide_at _).2⟩
open Anchored in
/-- The same for Theorem 3, over eleven rotations with up to `2^40` links each. -/
theorem history (C Sd A N : Type) [Fintype Sd] [Nonempty Sd] (long o o' e) (H : Anchored.Hash X S Math.F320 C Sd)
    (T : Tree (Pk S Math.F320) Math.F320 Math.F320 N) (φ : Form (asconSet (2 ^ 20) 256) (anchoredJobs _ S long (ν := 18) (ν' := 16) o o' 3)) :
    let Ψ := φ.suite e 1812; let γ := Nets.cipher long
    let V := Core.beside (Core.beside .closed (.random fun _ : Closing S Math.F320 C A => unif ((Fin 4 → Math.F320) × Sd))) Ψ.E₀
    ∀ B, T.Apart → γ.Sums (2 ^ 40) (1 / 2 ^ 128) → Counted all Sum.isRight 1 (2 ^ 40) (2 ^ 40) (2 ^ 64) B →
    Counted all (· matches .inl (.inr _)) 1 (2 ^ 40) (2 ^ 40) (2 ^ 64) B →
    Rooted.forks (n := 11) γ H T Ψ.Γ V B (2 ^ 40) ≤ 1 / 2 + 1 / 2 ^ 28 + doubles (gives γ) V ((bound γ H ·.toFork) <$> B) +
      V.Pr ((·.isSome) <$> collider (rootedClashes γ H T) (Sum.elim (Clash H) T.Holds) B) := fun B a s c c' => by
  refine (historyPage X S C Sd A _ N _ .closed long _ _ 11 _ _ _ (2 ^ 40) (2 ^ 40) (2 ^ 64) _ o o' e H T φ le_rfl le_rfl (Core.Proof.whole_fixed _) spent
    ((Vole.work_le _ _ (by norm_num)).trans spent) B a s c (by convert c' using 2 with x; rcases x with (_ | _) | _ <;> rfl)).trans ?_
  exact add_le_add_left (add_le_add_left (add_le_add (sound_at _).2.2 (by norm_num)) _) _
open Anchored in
/-- And for Theorem 4, with `2^36` registrations and updates, `2^38` audits and lookups, and any hidden names. -/
theorem hidden (C Sd : Type) [Fintype Sd] [Nonempty Sd] [Inhabited C] (long first o o' e dig le cutA cut) (hidden : X → Prop)
    (φ : Form (asconSet (2 ^ 20) 256) (anchoredJobs _ S long (ν := 18) (ν' := 16) o o' 3)) :
    let Ψ := φ.suite e 1812; let γ := Nets.cipher long; let L := Anchored.labelling γ.E; let V := anchoredWorld Ψ.E₀
    ∀ A : Anchored.Attacker X _ S Math.F320 _ C Ψ.P Sd Ψ.V 12, let M b := Anchored.run γ dig le cutA cut first hidden b A
    let B b := stored Ψ.keep (sealed γ (M b))
    (∀ l, ∀ s ∈ cutA l, s ⊆ l) → (∀ l, ∀ s ∈ cut l, s ⊆ l) → (∀ r, r.length ≤ 2 ^ 36 → (cutA r).length ≤ 2 ^ 21) →
    (∀ r, r.length ≤ 2 ^ 36 → (cut r).length ≤ 2 ^ 21) → Orders A (2 ^ 36) (2 ^ 38) (2 ^ 38) → Asks Sum.isRight (2 ^ 40) (2 ^ 40) (2 ^ 64) A →
    |V.Pr (L.real Ψ.Γ (B false)) - V.Pr (L.real Ψ.Γ (B true))| ≤ 1 / 2 ^ 9 + 2 * ∑ j : Fin 12, lonely L V j +
      ∑ b, ∑ t : Fin 12, |fresh L V t (teller L Ψ.T false t (B b))| +
      ∑ b, |sealing V further (fun k => γ.E k) (sealer γ Ψ.T Ψ.keep (M b))| + 2 * (2 ^ 40) ^ 2 / 2 ^ 320 := by
  intro Ψ γ L V A M B h1 h2 h3 h4 h5 h6
  have x := hiddenPage X S C Sd long _ _ _ _ _ _ _ _ _ first _ o o' e dig le cutA cut hidden φ le_rfl le_rfl spent (by norm_num) (by norm_num)
    A h1 h2 h3 h4 h5 h6
  simp only [← φ.keep_eq e (r := 1812)] at x
  exact x.trans (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (hide_at _).1 _) _) _) _)

/-! ## Completeness -/
/-- For each shape of the Ascon directory and any keys there is a true statement, and in each form its honest proof fails with chance at most
`5/2^160`. On trees this also follows from the bound for classical queries. -/
theorem complete (long o e i) (k k' : Nets.KeyBit long → ZMod 2) : let F := asconSet (2 ^ 20) 256
    let J := (asconRotation F.G.K Unit long).jobs (ν := 18) o 3
    ∃ x, (Alternating.labelling (Nets.E (long := long))).rel x.1 x.2 ∧ (∃ t : ((J i).live F).St, (J i).claim t.1 = x.1) ∧
      (∀ φ : Form F J, (φ.suite e 1058).Γ.incomplete (Core.beside .closed (φ.suite e 1058).E₀) (pure x) ≤ 5 / 2 ^ 160) ∧
      ∀ K (a : (i : _) → Laid K (J i)), let A i := (a i).part e
        (Part.system A).incomplete (Core.beside .closed (Part.env A (cipher F))) (pure x) ≤ 5 / 2 ^ 160 := by
  intro F J
  have sv := Witness.served (2 ^ 20) 1 18 3 long o k k' 0
  obtain ⟨s, hs⟩ := sv i
  have st := (stuck_sets (c := 2 ^ 20) (b := 256) le_rfl le_rfl).1
  have cov := (coveredAt (2 ^ 20) 1 256 le_rfl).1
  refine ⟨(_, _), hs, ⟨s, rfl⟩, fun φ => ?_, fun K a => ?_⟩
  · refine (formsComplete F _ _ _ _ _ _ _ e _ J 1058 φ Empty _ .closed all _ 0 0 0 cov
      (fun j => ⟨by
        rcases j with _ | _
        exacts [inferInstanceAs (Finite (Subtype _)), inferInstanceAs (Finite (_ × _))], ⟨(sv j).choose⟩⟩) ⟨(J i).claim s.1, k, k⟩
      (Core.Proof.whole_tabled (Core.Proof.whole_fixed _) _)
      ((Counted.classical (p := pure _) (h := 0) trivial).mono zero_le_one le_rfl le_rfl le_rfl) ⟨i, s, rfl⟩).trans ?_
    simp only [card_option, card_fin, Core.work]; norm_num at st ⊢; linarith
  · refine (cipherComplete F K _ _ _ _ _ _ _ e _ J a Empty _ .closed (pure _) 0 cov.toSized ⟨k⟩ ⟨i, s, rfl⟩ trivial).trans ?_
    simp only [card_option, card_fin]; norm_num at st ⊢; linarith
end Vrf.Transparency.Post.PagePins
