import LpnToLwe.Circuits.Programming
import Shared.Cryptography.Indist

/-!
# From one more bit to many

Step 4 of Proposition 14.4. A *link* stretches a secret of `ℓ` bits to a longer pseudorandom string, with the help of a
public string. Its secret is not uniform, so its output cannot serve as the secret of another link. Instead the next
secret is drawn independently and published in encrypted form.

One lemma is used twice. A chain of links that each give one more bit doubles the length, and a binary tree of such
chains has exponentially many outputs. An output bit is computed by walking down the tree with one secret in hand.
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography Finset

/-- A joint law of a public string and a secret of `ℓ` bits, with output bits indexed by `O`. -/
structure Link (ℓ : ℕ) (O : Type) where
  Pub : Type
  [fintype : Fintype Pub]
  law : Law ((Pub → F2) × Str ℓ)
  out : (Pub → F2) → Str ℓ → O → F2

attribute [instance] Link.fintype

variable {ℓ s n c P P' S t t' : ℕ} {ε ε' : ℝ} {C O T : Type} [Fintype C]

namespace Link

/-- The public string, and the message `m` masked by the output. -/
def encrypt (L : Link ℓ O) (m : O → F2) : Law ((L.Pub → F2) × (O → F2)) := L.law.map fun z => (z.1, L.out z.1 z.2 + m)

/-- The output hides any message. This form of pseudorandomness spares us the ideal distributions. -/
def Hides [Fintype O] (L : Link ℓ O) (s : ℕ) (ε : ℝ) : Prop := ∀ m m', L.encrypt m ≈[s, ε] L.encrypt m'

theorem hides_of_pseudorandom [Fintype O] {L : Link ℓ O} {ν : Law (L.Pub → F2)}
    (h : (L.law.map fun z => (z.1, L.out z.1 z.2)) ≈[s, ε] ν.prod (unif _)) : L.Hides s (ε + ε) := by
  have ideal (m : O → F2) : L.encrypt m ≈[s, ε] ν.prod (unif _) := by
    have shifted := h.map_shift (f := fun x => (x.1, x.2 + m)) (by fun_prop)
    rw [← law_add_right m]
    exact shifted
  exact fun m m' => (ideal m).trans (ideal m').symm

theorem Hides.pseudorandom [Fintype O] {L : Link ℓ O} (h : L.Hides s ε) :
    (L.law.map fun z => (z.1, L.out z.1 z.2)) ≈[s, ε] L.law.bind fun z => _root_.law fun u : O → F2 => (z.1, u) := by
  convert Indist.bind (unif (O → F2)) (h 0) using 1
  · simp [encrypt]
  · exact (Law.bind_congr _ fun z => (law_comp (law_add_left (L.out z.1 z.2)) _).symm).trans (Law.bind_comm _ _ _)

variable (L : Link ℓ (C × Fin ℓ ⊕ T)) (E : Link ℓ O)

/-- Give `L` one child `E` for each `c : C`. The secret of the child is published under the `c`-th *head* of `L`, and
the outputs are those of the children and the *tail* of `L`. -/
@[reducible] def graft : Link ℓ (C × O ⊕ T) where
  Pub := L.Pub ⊕ C × Fin ℓ ⊕ C × E.Pub
  law := (E.law.iid C).bind fun w => L.law.map fun z =>
    (Sum.elim z.1 (Sum.elim (fun p => L.out z.1 z.2 (.inl p) + (w p.1).2 p.2) fun p => (w p.1).1 p.2), z.2)
  out pub σ := Sum.elim
    (fun p => E.out (fun q => pub (.inr (.inr (p.1, q))))
      (fun r => pub (.inr (.inl (p.1, r))) - L.out (fun q => pub (.inl q)) σ (.inl (p.1, r))) p.2)
    fun o => L.out (fun q => pub (.inl q)) σ (.inr o)

variable {L E}

/-- The parent hides the secrets of the children, and then the children hide their messages. -/
theorem Hides.graft [Fintype O] [Fintype T] (parent : L.Hides s ε) (child : E.Hides s ε') :
    (L.graft E).Hides s (ε + Fintype.card C * ε' + ε) := by
  let pack (x : (L.Pub → F2) × (C × Fin ℓ ⊕ T → F2)) (v : C → (E.Pub → F2) × (O → F2)) :
      ((L.graft E).Pub → F2) × (C × O ⊕ T → F2) :=
    (Sum.elim x.1 (Sum.elim (fun p => x.2 (.inl p)) fun p => (v p.1).1 p.2),
      Sum.elim (fun p => (v p.1).2 p.2) fun o => x.2 (.inr o))
  let cut (m : C × O ⊕ T → F2) :=
    (L.encrypt 0).bind fun x => (Law.pi fun c => E.encrypt fun o => m (.inl (c, o))).map (pack x)
  have erase (m : C × O ⊕ T → F2) : (L.graft E).encrypt m ≈[s, ε] cut m := by
    convert Indist.bind (E.law.iid C) fun w =>
      (parent (Sum.elim (fun p => (w p.1).2 p.2) fun o => m (.inr o)) 0).map_proj
        (f := (pack · fun c => ((w c).1, E.out (w c).1 (w c).2 + fun o => m (.inl (c, o)))))
        (by dsimp only [pack]; fun_prop) using 1
    · simp only [encrypt, Law.bind_map, Law.map_map]
      refine Law.bind_congr _ fun w => Law.map_congr _ fun z => ?_
      refine Prod.ext rfl (funext ?_)
      rintro (p | o) <;> simp only [pack, Pi.add_apply, Sum.elim_inl, Sum.elim_inr, add_sub_cancel_left]
    · ext φ
      simp only [cut, encrypt, Law.pi_map, Law.ex_bind, Law.ex_map]
      exact Law.ex_comm _ _ _
  refine fun m m' => ((erase m).trans (Indist.bind _ fun x => ?_)).trans (erase m').symm
  exact ((Indist.pi fun c => child _ _).mono le_rfl (by simp)).map_proj (by dsimp only [pack]; fun_prop)

/-- Decrypt the secret of the child, forget that of the parent, and go on. -/
theorem inPlace_graft (parent : ComputableIn L.out S t) (child : InPlace E.out (2 * ℓ + S + 1) t') :
    InPlace (L.graft E).out (2 * ℓ + S + 1) ((ℓ + 1) * (t + 1) + t') := by
  rintro Y A pub seed τ hp hs (⟨c, o⟩ | o)
  · have decrypt (r : Fin ℓ) := (parent (A := A ∪ bitsOf seed) (pub := fun y q => pub y (.inl q))
      (bitsOf_subset.2 fun _ => .inl (hp ⟨_, rfl⟩)) Set.subset_union_right (.inl (c, r))).trans
        (.op (· - ·) (.inr (.inl (.inl (hp ⟨.inr (.inl (c, r)), rfl⟩)))) (.inr (.inr rfl)))
    have secret := hs.thenUse (Computes.family decrypt) (by rw [Fintype.card_fin]; omega)
    exact (child (pub := fun y q => pub y (.inr (.inr (c, q)))) (bitsOf_subset.2 fun _ => hp ⟨_, rfl⟩) secret o).le
      le_rfl (by rw [Fintype.card_fin]; linarith)
  · exact (parent.inPlace (by omega) (pub := fun y q => pub y (.inl q)) (bitsOf_subset.2 fun _ => hp ⟨_, rfl⟩) hs
      (.inr o)).le le_rfl (by nlinarith)

end Link

/-- There are links with up to `n` output bits and at most `P` public bits that run in `S` registers and `t` steps. -/
def HasLink (ℓ s n : ℕ) (ε : ℝ) (P S t : ℕ) : Prop := ∀ (O : Type) [Fintype O], Fintype.card O ≤ n →
  ∃ L : Link ℓ O, L.Hides s ε ∧ Fintype.card L.Pub ≤ P ∧ InPlace L.out S t

/-- Output bits can be dropped. -/
theorem Link.Hides.hasLink [Fintype O] {L : Link ℓ O} (hides : L.Hides s ε) (runs : InPlace L.out S t)
    (hn : n ≤ Fintype.card O) (hP : Fintype.card L.Pub ≤ P) : HasLink ℓ s n ε P S t := fun O' _ few => by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (few.trans hn)
  refine ⟨⟨L.Pub, L.law, fun p σ o => L.out p σ (e o)⟩, fun m m' => ?_, hP, fun _ _ _ _ _ hp hs o => runs hp hs (e o)⟩
  have := (hides (Function.extend e m 0) (Function.extend e m' 0)).map_proj (f := fun x => (x.1, fun o => x.2 (e o)))
    (by fun_prop)
  simp only [Link.encrypt, Law.map_map, Pi.add_apply, e.injective.extend_apply] at this
  exact this

namespace HasLink

theorem mono {n' : ℕ} (h : HasLink ℓ s n ε P S t) (hn : n' ≤ n) (hε : ε ≤ ε') (hP : P ≤ P') (ht : t ≤ t') :
    HasLink ℓ s n' ε' P' S t' := fun O _ few =>
  let ⟨L, hides, length, runs⟩ := h O (few.trans hn)
  ⟨L, fun m m' => (hides m m').mono le_rfl hε, length.trans hP,
    fun _ _ _ _ _ hp hs o => (runs hp hs o).le le_rfl (by omega)⟩

/-- A tree of depth `d` in which each link has `c` children and outputs one bit. -/
theorem tree (h : HasLink ℓ s (c * ℓ + 1) ε P S t) (d : ℕ) (nodes : ∑ i ∈ range d, c ^ i = n) :
    HasLink ℓ s n (n * (2 * ε)) (n * (P + c * ℓ)) (2 * ℓ + S + 1) (d * ((ℓ + 1) * (t + 1))) := by
  induction d generalizing n with
  | zero =>
    subst nodes
    exact Link.Hides.hasLink (O := Empty) (L := ⟨Empty, .pure 0, 0⟩)
      (fun m m' => (Indist.of_eq (Subsingleton.elim _ _)).mono le_rfl (by simp)) (fun _ _ _ _ _ _ _ o => o.elim)
      (by simp) (by simp)
  | succ d ih =>
    rw [geom_sum_succ] at nodes
    generalize ∑ i ∈ range d, c ^ i = m at ih nodes
    subst nodes
    obtain ⟨L, hidesL, lengthL, runsL⟩ := h (Fin c × Fin ℓ ⊕ Unit) (by simp)
    obtain ⟨E, hidesE, lengthE, runsE⟩ := ih rfl (Fin m) (by simp)
    refine ((hidesL.graft hidesE).hasLink (Link.inPlace_graft runsL.computableIn runsE) le_rfl le_rfl).mono (by simp)
      ?_ ?_ (by linarith)
    · rw [Fintype.card_fin]; push_cast; linarith
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      linarith [Nat.mul_le_mul_left c lengthE]

/-- **Step 4.** A chain of `2 ℓ + 1` links doubles the length, and a binary tree of chains gives `2 ^ d - 1` bits. -/
theorem stretch (h : HasLink ℓ s (ℓ + 1) ε P S t) (d : ℕ) (nodes : n + 1 = 2 ^ d) :
    HasLink ℓ s n (4 * n * (2 * ℓ + 1) * ε) (n * ((2 * ℓ + 1) * (P + ℓ) + 2 * ℓ)) (4 * ℓ + S + 2)
      (d * ((ℓ + 1) * ((2 * ℓ + 1) * ((ℓ + 1) * (t + 1)) + 1))) := by
  have chain := tree (c := 1) (n := 2 * ℓ + 1) (by rwa [one_mul]) (2 * ℓ + 1) (by simp)
  have count : (∑ i ∈ range d, 2 ^ i) * 1 + 1 = 2 ^ d := geom_sum_mul_add 1 d
  convert chain.tree (n := n) d (by omega) using 1 <;> push_cast <;> ring

end HasLink
end LpnToLwe
