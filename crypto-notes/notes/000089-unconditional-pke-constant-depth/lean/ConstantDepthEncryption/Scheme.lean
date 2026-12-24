import ConstantDepthEncryption.Scheme.Sharing
import ConstantDepthEncryption.Scheme.Trees
import Shared.Cryptography.Definitions.Encryption

/-!
# The basic scheme, and its lossy keys (Section 6.4)

Alice shares the number 1 down a key tree and publishes the leaves. Bob passes his bit down the guess tree: he copies it to each
guess, and splits it into shares below each guess. He publishes what reaches the leaves whose claims are true. Alice takes the OR
of the ciphertext at the leaves that her tree selects.

Here all distributions are exact, and decryption may err. `NoErrors` makes circuits of the scheme.
-/

noncomputable section

namespace ConstantDepthEncryption

open Cryptography

variable {F : Type} [Field F]

/-! ## The scheme -/

open Classical in
/-- Which of the last claims are true, on the paths from the claim that the root has the value `a`. -/
def truthValues (L : List (Level F)) (a : F) (values : Leaf L → F) (u : Path L) : Bool := claimed L a u = values (leafOf L u)

/-- The public key of a key tree whose root has the value `a`. It answers every question that Bob will ask about the leaves, on
his way down from the claim that the root has the value 1. -/
def publicKey (L : List (Level F)) (a : F) (T : KeyTree L) : Path L → Bool := truthValues L 1 (leaves L a T)

/-- The law of the shares of a bit at the level `l`. Any `l.length` of them reveal nothing. -/
def Level.sharing (l : Level F) : Bool → Law (l.points → Bool) := orSharing l.length l.α l.points

/-- At every guess, Bob prepares a sharing of 0 and a sharing of 1. -/
abbrev Sharings : List (Level F) → Type
  | [] => Unit
  | l :: L => l.Mask → (Bool → l.points → Bool) × (l.points → Sharings L)

/-- The share that reaches the end of a path, when the root has the share `b`. -/
def share : (L : List (Level F)) → (b : Bool) → Sharings L → Path L → Bool
  | [], b, _, _ => b
  | _ :: L, b, X, (h, x, u) => share L ((X h).1 b x) ((X h).2 x) u

/-- Bob sends the share at a true claim, and 0 at a false one. -/
def ciphertext (L : List (Level F)) (pk : Path L → Bool) (b : Bool) (X : Sharings L) (u : Path L) : Bool := pk u && share L b X u

open Classical in
/-- One OR, over the selected paths, undoes the sharings of all the levels. -/
def decrypt (L : List (Level F)) (T : KeyTree L) (c : Path L → Bool) : Bool := ∃ u, Selects L T u ∧ c u

variable [Fintype F]

/-- All the sharings are independent. -/
def prepare : (L : List (Level F)) → Law (Sharings L)
  | [] => .pure ()
  | l :: L => ((Law.pi l.sharing).prod ((prepare L).iid l.points)).iid l.Mask

def encrypt (L : List (Level F)) (pk : Path L → Bool) (b : Bool) : Law (Path L → Bool) := (prepare L).map (ciphertext L pk b)

/-- **Construction 6.2**, with `m` independent encryptions of the bit. Alice takes the AND of the results. -/
def basicScheme (L : List (Level F)) (m : ℕ) : Encryption (Path L → Bool) (KeyTree L) Bool (Fin m → Path L → Bool) where
  gen := law fun T => (publicKey L 1 T, T)
  enc pk b := (encrypt L pk b).iid (Fin m)
  dec T c := some (∀ ρ, decrypt L T (c ρ))

/-! ## Lossy keys -/

/-- Encryption is the recursive procedure of Section 2.2. For every guess `h`, Bob shares his bit afresh, and encrypts share `x`
to the claim that `h` makes about child `x`. -/
theorem encrypt_cons (l : Level F) (L : List (Level F)) (pk : Path (l :: L) → Bool) (b : Bool) :
    encrypt (l :: L) pk b =
      (Law.pi fun h => (l.sharing b).bind fun shares => Law.pi fun x => encrypt L (fun u => pk (h, x, u)) (shares x)).map
        fun c u => c u.1 u.2.1 u.2.2 := by
  have guess (h : l.Mask) : ((l.sharing b).bind fun shares => Law.pi fun x => encrypt L (fun u => pk (h, x, u)) (shares x)) =
      ((Law.pi l.sharing).prod ((prepare L).iid l.points)).map
        fun X x => ciphertext L (fun u => pk (h, x, u)) (X.1 b x) (X.2 x) := by
    rw [← Law.pi_map_apply l.sharing b]
    simp only [encrypt, Law.pi_map]
    rfl
  simp only [guess, Law.pi_map]
  rfl

/-- An experiment that looks at few of the shares cannot tell which bit was shared. -/
theorem Level.sharing_hides (l : Level F) (hα : l.α ∈ Set.Ioc 0 (1 / 2)) {β : Type} {f : (l.points → Bool) → Law β}
    {S : Finset l.points} (few : S.card ≤ l.length) (looks : DependsOn f S) (b b' : Bool) :
    (l.sharing b).bind f = (l.sharing b').bind f := by
  have : Nonempty (Law β) := ⟨f default⟩
  obtain ⟨g, rfl⟩ := dependsOn_iff_exists_comp.1 looks
  exact congrArg (Law.bind · g) (orSharing_private l.length_pos hα few b b')

/-- **A bit encrypted to a false claim is lost.** Every guess below a false claim is wrong, so it agrees with the key tree at few
children. The shares at those children reveal nothing, and all the other shares are encrypted to false claims. -/
theorem false_claim_hides (L : List (Level F)) (hα : ∀ l ∈ L, l.α ∈ Set.Ioc 0 (1 / 2)) {a a' : F} (wrong : a ≠ a')
    (T : KeyTree L) (b b' : Bool) :
    encrypt L (truthValues L a (leaves L a' T)) b = encrypt L (truthValues L a (leaves L a' T)) b' := by
  classical
  induction L generalizing a a' b b' with
  | nil => exact Law.map_congr _ fun _ => funext fun _ => by simp [ciphertext, truthValues, claimed, leaves, wrong]
  | cons l L ih =>
    obtain ⟨τ, T⟩ := T
    obtain ⟨hl, hL⟩ := List.forall_mem_cons.1 hα
    rw [encrypt_cons, encrypt_cons]
    congr 2 with h : 1
    let trueChildren := Finset.univ.filter fun x => l.child a h x = l.child a' τ x
    have few : trueChildren.card ≤ l.length := le_of_not_ge fun many =>
      wrong (l.eq_of_agree many fun _ hx => (Finset.mem_filter.1 hx).2).1
    refine l.sharing_hides hl few (fun s s' same => congrArg Law.pi (funext fun x => ?_)) b b'
    by_cases claim : l.child a h x = l.child a' τ x
    · rw [same x (Finset.mem_filter.2 ⟨Finset.mem_univ x, claim⟩)]
    · exact ih hL claim (T x) (s x) (s' x)

/-- **Lemma 6.3.** Under the public key of a tree whose root is not 1, the ciphertext is independent of the bit. -/
theorem lossy_keys (L : List (Level F)) (hα : ∀ l ∈ L, l.α ∈ Set.Ioc 0 (1 / 2)) {a : F} (wrong : a ≠ 1) (T : KeyTree L) :
    encrypt L (publicKey L a T) true = encrypt L (publicKey L a T) false :=
  false_claim_hides L hα wrong.symm T true false

end ConstantDepthEncryption
