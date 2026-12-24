import TweakableRounds.Time.Routines

/-!
# A circuit for the network

A circuit does not know in advance whether a query will encrypt or decrypt, so it prepares for both. It still needs only `w` lookups
in one S-box of our choice, the one that will be the reduction's own oracle. It runs up to that S-box from both ends, selects the
state for the direction that was asked, looks it up once, and again goes on both ways.
-/

noncomputable section
namespace TweakableRounds
open Complexity Cryptography Equiv

variable {X Tw M : Type} [Bits X] [Bits Tw] [Bits M] {w r ℓ c c₁ c₂ : ℕ} {m m₁ m₂ : Fin r → ℕ}
  {F G H : (Fin r → Perm X) → Tweakable Tw M}

/-- Pass the state on, with the same tweak and direction. -/
private theorem Routine.pass {f g : (Fin r → Perm X) → Tw × Bool × M → M} (hf : Routine m₁ c₁ f) (hg : Routine m₂ c₂ g) :
    Routine (m₁ + m₂) (c₁ + c₂) fun S z => g S (z.1, z.2.1, f S z) :=
  (((Routine.of_hasCirc (IsProj.id.hasCirc (s := 0))).prodMk hf).andThen
    (hg.comp_proj fun p : (Tw × Bool × M) × M => (p.1.1, p.1.2.1, p.2))).mono (by simp) (by simp)

/-- There is one routine that encrypts with `F`, and another that decrypts. -/
def EachWay (m : Fin r → ℕ) (c : ℕ) (F : (Fin r → Perm X) → Tweakable Tw M) : Prop :=
  ∀ forward, Routine m c fun S (z : Tw × Bool × M) => access (F S) (z.1, forward, z.2.2)

theorem Routine.eachWay (h : Routine m c fun S => access (F S)) : EachWay m c F :=
  fun forward => h.comp_proj fun z : Tw × Bool × M => (z.1, forward, z.2.2)

theorem EachWay.mul (hG : EachWay m₁ c₁ G) (hH : EachWay m₂ c₂ H) : EachWay (m₁ + m₂) (c₁ + c₂) fun S t => G S t * H S t
  | true => ((hH true).pass (hG true)).mono (fun _ => (Nat.add_comm ..).le) (by omega)
  | false => (hG false).pass (hH false)

/-- The outer parts are evaluated in both directions, and the middle only once. -/
theorem Routine.between (hF : Routine m c fun S => access (F S)) (hG : EachWay m₁ c₁ G) (hH : EachWay m₂ c₂ H) :
    Routine (fun k => m k + 2 * (m₁ k + m₂ k)) (c + 2 * (c₁ + c₂) + 6 * len M)
      fun S => access fun t => G S t * F S t * H S t := by
  have direction := Routine.of_hasCirc (X := X) (r := r) ((IsProj.id (α := Tw × Bool × M)).snd.fst.hasCirc (s := 0))
  have select : HasCirc (fun p : Bool × M × M => if p.1 then p.2.1 else p.2.2) (0 + 0 + 0 + 3 * len M) :=
    .ifThenElse (by simpa using IsProj.id.fst.hasCirc) IsProj.id.snd.fst.hasCirc IsProj.id.snd.snd.hasCirc
  have inward := (direction.prodMk ((hH true).prodMk (hG false))).then_gates select
  have outward := (direction.prodMk ((hG true).prodMk (hH false))).then_gates select
  refine (((inward.pass hF).pass outward).mono (fun k => by simp only [Pi.add_apply, Pi.zero_apply]; omega) (by omega)).congr ?_
  rintro S ⟨t, _ | _, x⟩ <;> rfl

/-- An S-box on all the blocks, in the direction that the query names. -/
theorem routine_blockwise (k : Fin r) :
    Routine (fun j => if j = k then w else 0) 0 fun S : Fin r → Perm X => access fun _ : Tw => blockwise (w := w) (S k) := by
  refine ((Routine.pi fun a => (Routine.lookup k).comp_proj fun z : Tw × Bool × (Fin w → X) => (z.2.1, z.2.2 a)).mono
    (by simp [Pi.single_apply]) le_rfl).congr ?_
  rintro S ⟨t, _ | _, x⟩ <;> rfl

/-- For each round `i`, a circuit answers a query to the cipher `C` with `w` lookups in S-box `i` and `2 w` in each of the others. It
evaluates `r + 1` layers of `ℓ` gates twice, and makes two selections. -/
def Answerable (w ℓ : ℕ) (C : (Fin r → Perm X) → Tweakable Tw M) : Prop :=
  ∀ i, Routine (fun k => if k = i then w else 2 * w) (2 * (r + 1) * ℓ + 6 * w * len X) fun S => access (C S)

theorem answerable_network {T : Fin (r + 1) → Layer Tw X w} (cheap : ∀ i, HasCirc (access (T i)) ℓ) :
    Answerable w ℓ (network T) := fun i => by
  have layer (k) : EachWay 0 ℓ fun _ : Fin r → Perm X => T k := (Routine.of_hasCirc (cheap k)).eachWay
  have rounds (l : List (Fin r)) :
      EachWay (fun k => w * l.count k) (l.length * ℓ) fun S t => (l.map fun k => T k.succ t * blockwise (S k)).prod := by
    induction l with
    | nil => exact fun forward => (Routine.of_hasCirc IsProj.id.snd.snd.hasCirc).congr fun _ _ => by cases forward <;> rfl
    | cons k l ih =>
      refine fun forward => (((layer k.succ).mul (routine_blockwise k).eachWay).mul ih forward).mono (fun j => ?_) ?_
      · rcases eq_or_ne j k with rfl | other
        · simp [mul_add, add_comm]
        · simp [other, other.symm]
      · simp [add_mul, add_comm]
  obtain ⟨later, earlier, split⟩ := List.append_of_mem (List.mem_reverse.2 (List.mem_finRange i))
  refine (((routine_blockwise i).between ((rounds later).mul (layer i.succ)) ((rounds earlier).mul (layer 0))).mono
    (fun k => ?_) ?_).congr fun S z => congrArg (access · z) (funext fun t => ?_)
  · have once := List.nodup_iff_count.1 (split ▸ List.nodup_reverse.2 (List.nodup_finRange r)) k
    simp only [Pi.add_apply, Pi.zero_apply, add_zero, ← mul_add]
    split_ifs with middle
    · simp [show later.count k + earlier.count k = 0 by grind]
    · simpa using Nat.mul_le_mul_left w (show later.count k + earlier.count k ≤ 1 by grind)
  · have length : r = later.length + (earlier.length + 1) := by simpa using congrArg List.length split
    rw [len_fun, Fintype.card_fin]
    exact le_of_eq (by grind)
  · rw [network, inOrder, List.ofFn_eq_map, ← List.map_reverse, split]
    simp [mul_assoc]

end TweakableRounds
