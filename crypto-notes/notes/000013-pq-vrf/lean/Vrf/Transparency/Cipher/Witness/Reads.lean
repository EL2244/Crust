import Vrf.Transparency.Cipher.Main.Forms
import Vrf.Transparency.Quantum.Witness.Histories
import Vrf.Transparency.Quantum.Witness.Hidden
import Vrf.Transparency.Witness.PinsSound
/-! # Corollaries and controls that read Theorems 3 and 4 as they are stated -/
noncomputable section
namespace Vrf.Transparency.Post.Reads
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Vrf.Math Toy Anchored Nets

/-- With proofs that send the witness, single keys and no collision among the listed points, only the term for sums is left, for
any number of rotations, with trees and with paths. -/
theorem sums_left {X Key S F Sh C Sd A N G : Type} {R : G → Type} {E : Env G R} {E₀ : Env Empty fun _ => Unit} (w : Whole E) (w₀ : Whole E₀)
    [Field F] [Fintype F] [AddCommGroup Sh] [Fintype Sd] [Nonempty Sd] (c : Cipher Key F Sh)
    (H : Anchored.Hash X S F C Sd) (T : Merkle.Tree (Pk S F) F F N) (d₀ : Anchored.Says S F Sh × Key × Key) (εs : ℝ) (n links q d h : ℕ)
    (st : Setting F Sh) (h0 : 0 ≤ εs) (hs : c.Sums links εs) (one : ∀ x, ¬ Double (gives c) x) :
    let W := Core.beside (Core.beside E (.random fun _ : Closing S F C A => unif ((Fin 4 → F) × Sd))) E₀
    (∀ B, Counted all (fun | .inl (.inr _) => true | _ => false) 1 q d h B → Leaves (fun o => ∀ x ∈ clashes c H o, ¬ Clash H x) B →
      forks (n := n) c H (sent _) W B links ≤ work q d (h + n + 1) * εs) ∧
    (T.Apart → ∀ B, Counted all (fun | .inl (.inr _) => true | _ => false) 1 q d h B →
      Leaves (fun o => ∀ x ∈ rootedClashes c H T o, ¬ Sum.elim (Clash H) T.Holds x) B →
      Rooted.forks (n := n) c H T (sent _) W B links ≤ work q d (h + n + 1) * εs) := by
  intro W
  obtain ⟨-, p, -⟩ := Small.premises (c.rel (S := S))
  obtain ⟨x, y⟩ := theorem3 X Key S F Sh C Sd A _ _ _ _ N _ _ c H T (sent _) d₀ _ _ εs n links q d h st p w w₀ h0 hs
  have z {α} (B : Prog _ _ α) (f : α → List (F × F)) : doubles (gives c) W (f <$> B) = 0 :=
    pr_zero W (Hop.leaves_bind (Hop.leaves_true _) fun _ _ ⟨x, _, e⟩ => one x e)
  have none' {α β} (B : Prog _ _ α) (f : α → List β) (g : β → Prop) (l : Leaves (fun o => ∀ x ∈ f o, ¬ g x) B) :
      W.Pr ((fun o => ∃ x ∈ f o, g x) <$> B) = 0 := pr_zero W (Hop.leaves_bind l fun _ a ⟨x, m, e⟩ => a x m e)
  refine ⟨fun B k l => ?_, fun ap B k l => ?_⟩
  · have := (x B (by convert k using 2 with x; rcases x with (_ | _) | _ <;> rfl)).1
    rwa [Small.sent_sound, z, pr_collider, none' _ _ _ l, zero_add, zero_add, zero_add] at this
  · have := (y ap B (by convert k using 2 with x; rcases x with (_ | _) | _ <;> rfl)).1
    rwa [Small.sent_sound, z, pr_collider, none' _ _ _ l, zero_add, zero_add, zero_add] at this
open Anchored.Small in
/-- Witness: the honest directory with a rotation and paths meets these premises, and so does the fork that one challenge lets pass. -/
theorem sums_met : (∀ x, ¬ Double (gives c) x) ∧ (∀ x ∈ clashes c H₀ Anchored.Small.late, ¬ Clash H₀ x) ∧ T₀.Apart ∧
    ∀ x ∈ rootedClashes c H₀ T₀ rooted, ¬ Sum.elim (Clash H₀) T₀.Holds x :=
  ⟨Small.single, fun x m e => Small.sums_needed.2.2.1 ⟨x, m, e⟩, free_apart, List.forall_mem_append.2
    ⟨List.forall_mem_map.2 fun x m e => Small.honest_history.2.2.2.1 ⟨x, m, e⟩, List.forall_mem_map.2 fun b _ => free_safe _ b⟩⟩
abbrev level := Anchored.Small.flat
open Anchored.Small in
/-- Pin: the collider lists the clients' entries and paths alone. A hash with collisions elsewhere gives it nothing where no path
is sent, and a collision where the paths collide. -/
theorem rooted_pin : (∃ b, level.Holds b) ∧ (¬ ∃ x ∈ rootedClashes c H₀ level ⟨before, fun _ => (), p₀, p₁, [], []⟩, Sum.elim (Clash H₀) level.Holds x) ∧
    (rootedClashes c H₀ level ⟨before, fun _ => (), p₀, p₁, [], []⟩).length = 6 * 12 ∧
    ∃ x ∈ rootedClashes c H₀ level ⟨before, fun _ => (), p₀, p₁, [], [⟨3, none, [], none⟩]⟩, Sum.elim (Clash H₀) level.Holds x := by
  have e : rootedClashes c H₀ level ⟨before, fun _ => (), p₀, p₁, [], []⟩ = (clashes c H₀ before).map .inl := List.append_nil _
  refine ⟨⟨.zero (.wrap 0), rfl⟩, ?_, by rw [e, List.length_map]; exact Small.bound_pin.2,
    .inr (.zero (.root p₁ ())), List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_right _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_left _ (.head _))))))), rfl⟩
  rw [e]
  rintro ⟨_, m, h⟩
  obtain ⟨x, m', rfl⟩ := List.mem_map.1 m
  exact Small.honest_history.2.2.2.1 ⟨x, m', h⟩
/-- Theorem 3 at each form, with 136-bit keys, eleven rotations and `2^40` links. -/
theorem history_at {X S C Sd A N : Type} [Fintype S] [Nonempty S] [Fintype Sd] [Nonempty Sd] {b} (o o' e) (H : Anchored.Hash X S F320 C Sd)
    (T : Merkle.Tree (Pk S F320) F320 F320 N) (φ : Form (asconSet (2 ^ 20) b) (anchoredJobs _ S true (ν := 18) (ν' := 16) o o' 3))
    (hb : 256 ≤ b) (q d h : ℕ) : let Ψ := φ.suite e 1812; let γ := Nets.cipher true
    let W := Core.beside (Core.beside (.random (R := fun _ : Bool => Bool) fun _ => unif _)
      (.random fun _ : Closing S F320 C A => unif ((Fin 4 → F320) × Sd))) Ψ.E₀
    ∀ B, T.Apart → γ.Sums (2 ^ 40) (1 / 2 ^ 128) → Counted all Sum.isRight 1 q d h B →
      Counted all (fun | .inl (.inr _) => true | _ => false) 1 q d h B →
    Rooted.forks (n := 11) γ H T Ψ.Γ W B (2 ^ 40) ≤ Ψ.sound q d h + doubles (gives γ) W ((bound γ H ·.toFork) <$> B) +
      W.Pr ((·.isSome) <$> collider (rootedClashes γ H T) (Sum.elim (Clash H) T.Holds) B) + work q d (h + 12) / 2 ^ 128 := by
  intro Ψ γ W B ap hs k k'
  have := historyForms X S C Sd A _ N _ _ true (2 ^ 20) b 18 16 3 11 (2 ^ 40) q d h q d h _ o o' e H T φ hb (by norm_num)
    (Core.Proof.whole_random fun _ : Bool => unif Bool) B ap (by positivity) hs k
    (cast (congrArg (Counted all · 1 q d h B) (funext fun x => by rcases x with (_ | _) | _ <;> rfl)) k')
  rwa [mul_one_div, add_assoc (h : ℝ), show ((11 : ℕ) + 1 : ℝ) = 12 by norm_num] at this

section
variable {X Key S F Sh C Sd Z P K : Type} [Field F] [Fintype F] [AddCommGroup Sh] [Fintype Key] [Nonempty Key] [Fintype S] [Nonempty S]
  [Fintype Sd] [Nonempty Sd] [Inhabited C] {V : Z → Type} (c : Cipher Key F Sh) (Γ : System (c.rel (S := S)) V P K)
  (T : Tester (Anchored.Says S F Sh) (Key × Key) P V) (keep : Bool) (dig : Placed S F C → F) (le : F → F → Bool) (E₀ : Env Z V)
  (first : ℕ) (A : Anchored.Attacker X Key S F Sh C P Sd V 2)
/-- The server of two generations with all names hidden and one shard to a list. -/
abbrev allHidden (b : Bool) := Anchored.run c dig le (fun l => [l]) (fun l => [l]) first (fun _ => True) b A
/-- Its advantage, and the terms for the cipher. -/
def gain : ℝ := |(anchoredWorld E₀).Pr ((Anchored.labelling c.E).real Γ (stored keep (sealed c (allHidden c dig le first A false)))) -
  (anchoredWorld E₀).Pr ((Anchored.labelling c.E).real Γ (stored keep (sealed c (allHidden c dig le first A true))))|
def ciphers : ℝ := ∑ b, ∑ t : Fin 2, |fresh (Anchored.labelling c.E) (anchoredWorld E₀) t
    (teller (Anchored.labelling c.E) T false t (stored keep (sealed c (allHidden c dig le first A b))))| +
  ∑ b, |sealing (anchoredWorld E₀) further (fun k => c.E k) (sealer c T keep (allHidden c dig le first A b))|
/-- Theorem 4 with all names hidden, in both of its forms. -/
theorem hidden_at [∀ z, Nonempty (V z)] (st : Setting F Sh) (hc : (unif F).map c.cut = unif Key) (a u l : ℕ) (o : Orders A a u l) :
    let L := Anchored.labelling (S := S) (C := C) (P := P) (Sd := Sd) c.E; let W := anchoredWorld (X := X) E₀
    let M b := sealed c (allHidden c dig le first A b); let last : ℝ := 8 * a ^ 2 / Fintype.card F
    gain c Γ keep dig le E₀ first A ≤ ∑ b, (max (gap Γ T W (only c.rel) (kept keep (asker L Anchored.Says.pubs (M b))))
      (gap Γ T W (only c.rel) (kept keep (asker L Anchored.Says.pubs (Not <$> M b)))) +
      doubles L.opens W (namer L Γ Anchored.Says.pubs keep (M b))) + ciphers c T keep dig le E₀ first A + last ∧
    ∀ ε q d h, Hides Γ T E₀ keep ε → Whole E₀ → Asks Sum.isRight q d h A → gain c Γ keep dig le E₀ first A ≤
      2 * ε q d h (u + l + 5) + 2 * (lonely L W 0 + lonely L W 1) + ciphers c T keep dig le E₀ first A + last := by
  intro L W M last
  have e : 2 * (a * (2 : ℕ) : ℝ) ^ 2 / Fintype.card F = last := by simp only [last]; push_cast; ring
  refine ⟨?_, fun ε q d h x y z => ?_⟩
  · have := hidden X Key S F Sh C Sd Z P K V 2 c Γ T keep dig le (fun l => [l]) (fun l => [l]) first (fun _ => True) E₀ a A st hc
      (by simp) (by simp) o.1
    rw [e] at this; unfold gain ciphers; linarith
  · have := hiddenBound X Key S F Sh C Sd Z P K V 2 c Γ T keep dig le (fun l => [l]) (fun l => [l]) first (fun _ => True) E₀ ε a u l 1 q d h A
      st hc (by simp) (by simp) (by simp) (by simp) x y o z
    rw [e, Fin.sum_univ_two (f := fun j : Fin 2 => lonely _ _ j)] at this; unfold gain ciphers; norm_num at this ⊢; linarith
end
/-- Theorem 4 at each form, with 136-bit keys and all names hidden. -/
theorem hiddenForms_at {X S C Sd : Type} [Fintype S] [Nonempty S] [Fintype Sd] [Nonempty Sd] [Inhabited C] {b} (o o' e)
    (φ : Form (asconSet (2 ^ 20) b) (anchoredJobs _ S true (ν := 18) (ν' := 16) o o' 3)) (hb : 256 ≤ b) (dig le) (first a u l q d h : ℕ) :
    let Ψ := φ.suite e 1812; let γ := Nets.cipher true
    let L := Anchored.labelling (S := S) (C := C) (P := Ψ.P) (Sd := Sd) γ.E; let W := anchoredWorld (X := X) Ψ.E₀
    ∀ A : Anchored.Attacker X _ S F320 _ C Ψ.P Sd Ψ.V 2, Orders A a u l → Asks Sum.isRight q d h A →
    gain γ Ψ.Γ Ψ.keep dig le Ψ.E₀ first A ≤ 2 * Ψ.hide q d h (u + l + 5) + 2 * ∑ j : Fin 2, lonely L W j +
      ciphers γ Ψ.T Ψ.keep dig le Ψ.E₀ first A + 2 * (a * 2) ^ 2 / 2 ^ 320 := by
  intro Ψ γ L W A x y
  exact (hiddenForms X S C Sd true 2 (2 ^ 20) b 18 16 3 a u l 1 q d h first o o' e dig le (fun l => [l]) (fun l => [l]) (fun _ => True) φ hb A
    (by simp) (by simp) (by simp) (by simp) x y).trans_eq (congrArg₂ (· + ·) (add_assoc ..) (by rw [Nat.cast_ofNat]))
end Vrf.Transparency.Post.Reads
