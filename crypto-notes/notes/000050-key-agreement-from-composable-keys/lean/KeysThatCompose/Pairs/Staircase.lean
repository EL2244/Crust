import KeysThatCompose.Walk.Relays

/-!
# A staircase from hidden to public (Section 2.1)

Bob's request is a pair of encryptions of the public block, and he knows their *offset*, a key that takes the first to
the second. Alice tries every *move* on the second block. She encrypts each resulting pair under one random key if her
bit is 1, and under independent keys if it is 0. One key for both blocks only renames the letters of the offset, so the
entry for the right move is a pair with a shorter offset. The stairs lead from a random pair to an equal pair.
-/

noncomputable section
namespace KeysThatCompose.Pairs
open Complexity Cryptography

/-! ## Encrypting a pair -/

section
variable (G : Type) {X : Type} [Group G] [Finite G] [MulAction G X]

/-- The same random key twice if `a = 1`, and two independent keys if `a = 0`. -/
def twoKeys (a : F2) : Law (G × G) := if a = 1 then law fun h : G => (h, h) else unif (G × G)

def encryptPair (a : F2) (p : X × X) : Law (X × X) := (twoKeys G a).map fun γ => (γ.1 • p.1, γ.2 • p.2)

/-- Two independent encryptions of `x`. -/
def randomPair (x : X) : Law (X × X) := encryptPair G 0 (x, x)

/-- The problem of comparing keys: a random pair, and its encryption under one key or under two. -/
def challenge (x : X) (a : F2) : Law ((X × X) × (X × X)) :=
  (randomPair G x).bind fun p => (encryptPair G a p).map fun p' => (p, p')

theorem encryptPair_one (p : X × X) : encryptPair G 1 p = law fun h : G => (h • p.1, h • p.2) := rfl

theorem encryptPair_zero (p : X × X) : encryptPair G 0 p = (randomEncryption G p.1).prod (randomEncryption G p.2) :=
  law_pair (fun g : G => g • p.1) fun g : G => g • p.2

variable {G}

theorem randomEncryption_smul (g : G) (x : X) : randomEncryption G (g • x) = randomEncryption G x := by
  simpa only [randomEncryption, mul_smul] using law_comp (law_mul_right g) fun h : G => h • x

/-- Independent keys leave no trace of the offset. -/
theorem encryptPair_zero_smul (g h : G) (x : X) : encryptPair G 0 (g • x, h • x) = randomPair G x := by
  simp only [randomPair, encryptPair_zero, randomEncryption_smul]

end

/-! ## The staircase -/

/-- A set of moves that is closed under renaming the letters, and a way to bring any offset to the identity in the given
number of moves. -/
structure Descent (G : Type) [Group G] (steps : ℕ) where
  moves : Finset G
  conj_mem : ∀ g : G, ∀ u ∈ moves, g * u * g⁻¹ ∈ moves
  /-- A move that shortens the offset. -/
  next : G → {u // u ∈ moves}
  reaches : ∀ o, (fun o => (next o).1 * o)^[steps] o = 1

namespace Descent

section
variable {G X : Type} [Group G] {m : ℕ} (D : Descent G (m + 1))

abbrev Move : Type := {u // u ∈ D.moves}

/-- The offset on stair `j`, if the offset at the top is `o`. -/
def offset (o : G) (j : ℕ) : G := (fun o => (D.next o).1 * o)^[j] o

variable [Finite G] [MulAction G X] [DecidableEq X] (x : X)

/-- Bob's plan is the offset at the top. His coins in a round are the keys of his two blocks, and the right move. -/
def staircase : Staircase G ((G × G) × D.Move) (D.Move → G × G) (X × X) (D.Move → X × X) where
  plan := unif G
  real o j := law fun h : G =>
    ((h, h * D.offset o j), ⟨h * (D.next (D.offset o j)).1 * h⁻¹, D.conj_mem _ _ (D.next _).2⟩)
  dummy _ := law fun γ : G × G => (γ, D.next 1)
  ask _ k := (k.1.1 • x, k.1.2 • x)
  choices _ a := (twoKeys G a).iid D.Move
  reply _ c q u := ((c u).1 • q.1, (c u).2 • u.1 • q.2)
  relay _ k r fresh := (fresh.1.1 • (r k.2).1, fresh.1.1 • (r k.2).2)
  read k r := if (r k.2).1 = (r k.2).2 then 1 else 0

/-- The entry of Alice's list that used the right move, given the coins of the round. -/
def rightEntry (k : (G × G) × D.Move) (c : D.Move → G × G) : X × X :=
  ((c k.2).1 • k.1.1 • x, (c k.2).2 • k.2.1 • k.1.2 • x)

/-- If Alice's bit is 1, that entry is on the next stair. -/
theorem rightEntry_of_one {o : G} {j : ℕ} {k c} (hk : k ∈ ((D.staircase x).real o j).support)
    (hc : c ∈ ((D.staircase x).choices j 1).support) :
    ∃ h : G, D.rightEntry x k c = (h • x, (h * D.offset o (j + 1)) • x) := by
  obtain ⟨bob, rfl⟩ := mem_support_law.1 hk
  have same (u : D.Move) : ∃ alice : G, (alice, alice) = c u := mem_support_law.1 (Law.mem_support_pi.1 hc u)
  choose alice same using same
  obtain rfl : (fun u => (alice u, alice u)) = c := funext same
  refine ⟨_ * bob, Prod.ext (smul_smul ..) ?_⟩
  simp [rightEntry, offset, Function.iterate_succ_apply', smul_smul, mul_assoc, -Function.iterate_succ]

/-- If her bit is 0, it is a random pair. -/
theorem rightEntry_of_zero (j : ℕ) (k) : ((D.staircase x).choices j 0).map (D.rightEntry x k) = randomPair G x := by
  rw [← encryptPair_zero_smul k.1.1 (k.2.1 * k.1.2), mul_smul, encryptPair,
    ← Law.pi_map_apply (fun _ : D.Move => twoKeys G 0) k.2]
  rfl

/-- If Alice's bit is 1, a relay is exactly a step down. -/
theorem relayed_one (j : Fin m) : (D.staircase x).relayed j 1 = (D.staircase x).stop m (j + 1) 1 := by
  refine (D.staircase x).relayed_eq_stop j 1 fun o _ k hk c hc => ?_
  obtain ⟨h, entry⟩ := D.rightEntry_of_one x hk hc
  calc _ = law fun g : G => (g • (D.rightEntry x k c).1, g • (D.rightEntry x k c).2) :=
        law_fst (Ξ := G) fun g : G => (g • (D.rightEntry x k c).1, g • (D.rightEntry x k c).2)
    _ = law fun g : G => ((g * h) • x, (g * h * D.offset o (j + 1)) • x) := by simp only [entry, mul_smul]
    _ = _ := law_comp (law_mul_right h) fun g : G => (g • x, (g * D.offset o (j + 1)) • x)

/-- Read is wrong only if Alice's bit is 0 and a random pair happens to be equal. -/
theorem misread_eq : (D.staircase x).misread m = (randomPair G x).pr fun p => p.1 = p.2 := by
  have last (a : F2) : ((D.staircase x).coins m m a).pr ((D.staircase x).reading · ≠ a) =
      (unif G).ex fun o => ((D.staircase x).real o m).ex fun k =>
        (((D.staircase x).choices m a).map (D.rightEntry x k)).pr fun p => (if p.1 = p.2 then 1 else 0) ≠ a := by
    refine (unif G).ex_congr fun o => (Law.pr_pi_apply ((D.staircase x).roundCoins o m a) (Fin.last m)
      fun kc => (if (D.rightEntry x kc.1 kc.2).1 = (D.rightEntry x kc.1 kc.2).2 then 1 else 0) ≠ a).trans ?_
    rw [Staircase.roundCoins, ite_eq_left (by simp)]
    rfl
  have never (o : G) : ∀ k ∈ ((D.staircase x).real o m).support,
      ((((D.staircase x).choices m 1).map (D.rightEntry x k)).pr fun p =>
        (if p.1 = p.2 then 1 else 0) ≠ (1 : F2)) = 0 := by
    refine fun k hk => (Law.pr_map ..).trans (Law.pr_eq_zero_iff.2 fun c hc => ?_)
    obtain ⟨h, entry⟩ := D.rightEntry_of_one x hk hc
    simp [entry, show D.offset o (m + 1) = 1 from D.reaches o]
  rw [Staircase.misread, F2.sum_univ, last, last, (unif G).ex_congr fun o => Law.ex_congr_support _ (never o)]
  simp [rightEntry_of_zero]

end

/-! ## Running time -/

variable {α : Type} {e : α → Tree} {G X : α → Type} [∀ a, Coded (G a)] [∀ a, Coded (X a)] [∀ a, Group (G a)] {m : α → ℕ}

/-- The parties can compute in the group, draw keys, list the moves, and find the next move. -/
structure Efficient (e : α → Tree) (D : ∀ a, Descent (G a) (m a + 1)) : Prop where
  group : PGroup e G
  draw : PUniform e G
  steps : PTime e m
  moves : PTime e fun a => (D a).moves
  next : PTime (ext e G) fun p => (D p.1).next p.2

theorem Efficient.listed {D : ∀ a, Descent (G a) (m a + 1)} (h : Efficient e D) : Listed e fun a => (D a).Move :=
  .coeFinset h.moves

theorem Efficient.staircase [∀ a, Finite (G a)] [∀ a, MulAction (G a) (X a)] [∀ a, DecidableEq (X a)]
    {D : ∀ a, Descent (G a) (m a + 1)} (h : Efficient e D) (action : PAction e G X) :
    PStaircase (ext e X) fun p => (D p.1).staircase p.2 := by
  have moves := h.listed
  obtain ⟨group, draw, -, -, next⟩ := h
  have short := group.bounded
  constructor <;> dsimp only [Descent.staircase, offset, twoKeys] <;> ptime

end Descent
end KeysThatCompose.Pairs
