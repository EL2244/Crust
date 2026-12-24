import PathHiding.Encryption.Worlds
import Shared.Probability.LeftoverHash

/-!
# The lie can be taken back (Section 4.3, and Step 4 of Theorem 9.3b)

The string `v` is loaded with the keys and the target, masked under the key `q[x] + H x`. The hidden branch then tells the
lie by itself, so a real encoding can replace the simulation. After that, `v` is made uniform again.

The key has to be secret at both moments. While the simulation may reveal `x`, it is hidden by `q[x]`, because `q` is
punctured at `x`. When `q` is whole again, `x` occurs nowhere else, and the key is hidden by `H x`.
-/

noncomputable section
set_option synthInstance.maxSize 4096
namespace PathHiding
open Complexity Cryptography

variable {N : ℕ}

theorem bind_branch {Z : Type} (f : Branch N → Law Z) : (unif (Branch N)).bind f =
    (unif (Str N)).bind fun q => (unif (HashMatrix N)).bind fun H => (unif (Trigger N)).bind fun v => f (q, H, v) := by
  rw [← unif_prod_unif, ← unif_prod_unif (Ξ := HashMatrix N)]
  simp only [Law.prod_bind]

namespace Generators
variable (G : Generators N)

/-- The string `v` that, under the key `a`, tells the hidden branch to steer to `t`. -/
def load (k : Keys N) (t : Tag N) (a : Str N) : Trigger N := (0, k, t) + G.mask a

theorem value_loaded (k : Keys N) (t : Tag N) (q : Str N) (H : HashMatrix N) (x : Secret N) :
    G.start.value (0, k 0, q, H, G.load k t (G.branchKey q H x)) x = G.firstTag k t x :=
  (G.value_start _ _ x (w := (0, k, t)) (LinearBits.add_add_cancel_right _ _)).trans (ite_eq_left rfl)

/-- The key of the branch is a hash of `3 N` bits to `N` bits, so it is almost uniform. -/
theorem branchKey_close (q : Str N) :
    Close (1 / 2 ^ N) ((unif (HashMatrix N)).bind fun H => (unif (Secret N)).map fun x => (H, G.branchKey q H x))
      ((unif (HashMatrix N)).prod (unif (Str N))) := by
  have universal : (law (G.branchKey q)).IsUniversalHash := isUniversalHash_of_law_sub fun x x' ne => by
    have rows : (law fun (H : HashMatrix N) j => H j ⬝ᵥ (x - x')) = unif (Str N) := by
      rw [law_pi_eq_pi fun (_ : Fin N) (w : Secret N) => w ⬝ᵥ (x - x'), law_dotProduct_left (sub_ne_zero.2 ne), ← unif_pi]
    refine (law_congr fun H => ?_).trans ((law_comp rows _).trans
      (law_add_left (G.tree.walk q (List.ofFn x) - G.tree.walk q (List.ofFn x'))))
    rw [branchKey, branchKey, add_sub_add_comm]
    simp only [dotProduct_sub]
    rfl
  refine (leftover_hash universal (p := 1 / 2 ^ (3 * N))
    (Law.ex_le_const _ fun x => by rw [mass_unif, card_strings])).mono ?_
  have square : (2 : ℝ) ^ N * (1 / 2 ^ (3 * N)) = (1 / 2 ^ N) ^ 2 := by
    rw [pow_mul']
    field_simp
  rw [card_strings, square, Real.sqrt_sq (by positivity)]
  exact half_le_self (by positivity)

end Generators

namespace Scheme

/-- A real encoding of Start, with the hidden branch loaded for the secret `x`. -/
def loadedStart (K : Scheme N) (k : Keys N) (t : Tag N) (x : Secret N) : Law (Str K.startEncoding.length) :=
  (unif (HashMatrix N)).bind fun H => (unif (Str N)).bind fun q =>
    law (K.startEncoding.enc (whole (0, k 0, q, H, K.load k t (K.branchKey q H x))))

/-- Under a uniform key, a loaded string looks uniform. -/
theorem load_alike : ∃ e, ∀ {N : ℕ} {A : Budget} {K : Scheme N}, K.Sound A → ∀ k t, law (K.load k t) ∼[A, e] unif _ :=
  ⟨_, fun {N _ _} h k t => ((Alike.of_indist h.secure.mask).map (((0, k, t) : Trigger N) + ·) (by small)).congr
    (law_map _ _).symm (law_add_left _).symm⟩

/-- It still looks uniform if its key is `q[x] + H x`, and `q` is given punctured at `x`. -/
theorem load_punctured_alike : ∃ e, ∀ {N : ℕ} {A : Budget} {K : Scheme N}, K.Sound A → ∀ k t H (x : Secret N),
    (law fun q => K.tree.coPath q x).prod (unif (Trigger N)) ∼[A, e]
      law fun q => (K.tree.coPath q x, K.load k t (K.branchKey q H x)) := by
  obtain ⟨_, punctured⟩ : ∃ e, ∀ {N : ℕ} {A : Budget} {K : Scheme N}, K.Sound A → ∀ x : Secret N,
      (law fun q => (K.tree.coPath q x, K.tree.walk q (List.ofFn x))) ∼[A, e] unif _ :=
    ⟨_, fun {_ A K} h => punctured_alike.choose_spec (TreeProgram.Generates.intro (P := ⟨K.children, fun a => a⟩) (A := A)
      (by small) (by small) (.of_indist h.secure.children) (.of_eq law_id)) (by small)⟩
  apply Exists.intro
  intro N A K h k t H x
  exact calc (law fun q => K.tree.coPath q x).prod (unif (Trigger N))
    _ ∼[A, _] (unif (Fin (3 * N) → Str N)).prod (law (K.load k t)) :=
      .prod (((punctured h x).map _ Small.id.fst).congr (by rw [law_map]) (by rw [← unif_prod_unif, Law.prod_map_fst]))
        (load_alike.choose_spec h k t).symm
    _ = (unif ((Fin (3 * N) → Str N) × Str N)).map fun p => (p.1, K.load k t (p.2 + fun j => H j ⬝ᵥ x)) := by
      rw [unif_map, law_pair (fun L => L) fun a => K.load k t (a + fun j => H j ⬝ᵥ x), law_id,
        law_comp (law_add_right _) (K.load k t)]
    _ ∼[A, _] _ := ((punctured h x).symm.map _ (by small)).congr rfl (by rw [law_map]; rfl)

/-- **Loading the branch.** The simulation that lies looks like a real encoding whose hidden branch tells the same lie. -/
theorem load_branch : ∃ e, ∀ {N : ℕ} {A : Budget} {K : Scheme N}, K.Sound A → ∀ k t x,
    K.startSaying k x (K.firstTag k t x) ∼[A, e] K.loadedStart k t x := by
  apply Exists.intro
  intro N A K h k t x
  have siblings (b : Branch N) : K.start.coPath (0, k 0, b) x = fun n =>
      ((sibling x n).foldl shiftIn 0, K.tree.coPath (k 0) x n, K.tree.coPath b.1 x n, b.2) :=
    funext fun n => K.walk_start _ _
  rw [startSaying, bind_branch, Law.bind_comm]
  exact .fix fun H => .trans
    (((load_punctured_alike.choose_spec h k t H x).bind (.of_small (unif _) (F := fun p => K.startEncoding.enc (dummy x
      (fun n => ((sibling x n).foldl shiftIn 0, K.tree.coPath (k 0) x n, p.1 n, H, p.2)) (K.firstTag k t x)))
      (by small))).congr (by simp only [Law.prod_bind, law_bind, siblings, unif_map])
        (by simp only [law_bind, siblings, unif_map, K.value_loaded]))
    (Alike.fix fun q => h.secure.start.alike (0, k 0, q, H, K.load k t (K.branchKey q H x)) x).symm

/-- **Unloading it.** For a uniform secret, the loaded program looks like the honest one. -/
theorem unload_branch : ∃ e, ∀ {N : ℕ} {A : Budget} {K : Scheme N}, K.Sound A → ∀ k t,
    (unif (Secret N)).bind (K.loadedStart k t) ∼[A, e] K.publishStart k := by
  obtain ⟨_, uniform⟩ : ∃ e, ∀ {N : ℕ} {A : Budget} {K : Scheme N}, K.Sound A → ∀ k t q,
      ((unif (HashMatrix N)).bind fun H => law fun x : Secret N => (H, K.load k t (K.branchKey q H x))) ∼[A, e]
        (unif (HashMatrix N)).prod (unif (Trigger N)) :=
    ⟨_, fun {_ _ K} h k t q => .trans (.of_close (by
        simpa only [Law.prod, Law.bind_map, unif_map, law_map] using
          (K.branchKey_close q).map fun p => (p.1, K.load k t p.2)) h.rare)
      ((load_alike.choose_spec h k t).prod_right _)⟩
  apply Exists.intro
  intro N A K h k t
  exact (Alike.fix (ρ := unif (Str N)) fun q => (uniform h k t q).bind
    (.of_small (unif _) (F := fun Hv => K.startEncoding.enc (whole (0, k 0, q, Hv))) (by small))).congr
      (by
        unfold loadedStart
        rw [Law.bind_comm]
        simp only [Law.bind_bind, law_bind, unif_map, Law.bind_comm _ (unif (Str N))])
      (by simp only [publishStart, bind_branch, Law.prod_bind, unif_map])

/-- **Step 4.** A lie at a uniform secret cannot be seen. -/
theorem take_back_the_lie : ∃ e, ∀ {N : ℕ} {A : Budget} {K : Scheme N}, K.Sound A → K.middle ∼[A, e] K.ideal := by
  apply Exists.intro
  intro N A K h
  rw [middle, ideal_eq]
  exact .fix fun k => .fix fun t =>
    (((Alike.fix (load_branch.choose_spec h k t)).trans (unload_branch.choose_spec h k t)).prod_left _).prod_left _

end Scheme
end PathHiding
