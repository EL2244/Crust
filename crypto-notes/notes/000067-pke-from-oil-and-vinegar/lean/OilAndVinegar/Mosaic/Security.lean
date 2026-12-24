import OilAndVinegar.Mosaic.Hybrid
import OilAndVinegar.Mosaic.Time

/-!
# The noisy mosaics look random (Sections 3 and 7.3)

One image looks random, because the blocks of `X` are a few random inputs to its key. By the hybrid argument the whole
square does. The square is *some* mosaic plus the noise. Adding a fresh random mosaic makes the tiles uniform and
independent of the noise, and the sum still looks random.
-/

-- The index types are long products, and so are the instances that say how they are written down.
set_option synthInstance.maxSize 1024

noncomputable section
namespace OilAndVinegar.Mosaic
open Complexity Cryptography

variable {F : Type}

/-- A matrix is made by wires alone if each of its entries is. -/
theorem isProj_matrix_iff {X R C : Type} [Bits F] [Bits X] [Finite R] [Finite C] {f : X → Matrix R C F} :
    IsProj f ↔ ∀ r c, IsProj fun x => f x r c :=
  ⟨fun wires r c i => wires ⟨r, c, i⟩, fun wires ⟨r, c, i⟩ => wires r c i⟩

/-! ## One image -/

section OneImage
variable {L B S T R : Type} [Finite L] [Finite B] [Finite R]

/-- The blocks `x (l, u, v)`, put together into one matrix for each `l`. -/
def ofBlocks (x : L × B × B → Matrix S S F) : L → Tiled F S B := fun l => mosaic (fun u v => (l, u, v)) x

theorem isProj_ofBlocks [Bits F] [Finite S] : IsProj (ofBlocks : _ → L → Tiled F S B) :=
  .pi fun l => isProj_matrix_iff.2 fun r c => isProj_matrix_iff.1 (.apply (l, r.2, c.2)) r.1 c.1

variable [Field F] [Finite F]

theorem law_ofBlocks [Finite S] : law ofBlocks = unif (L → Tiled F S B) :=
  law_eq_unif_of_inverse (fun X (l, u, v) => (X l).submatrix (·, u) (·, v)) (fun _ => rfl) fun _ => rfl

/-- Distinct rows and columns of the images of a key look random, even next to the matrices `X l` themselves. -/
theorem pseudorandom_image [Bits F] [Fintype S] [Finite T] {keys : Law (Operator F S T)} {size : ℕ} {ε : ℝ}
    (random : Pseudorandom (keys.bind fun key => samples (L × B × B) key.apply) size ε) {keep : R → T × B}
    (distinct : Function.Injective keep) :
    Pseudorandom (keys.bind fun key =>
      law fun X : L → Tiled F S B => (X, fun l => (insideTiles key (X l)).submatrix keep keep)) size ε := by
  -- The reduction puts the inputs together into matrices, does the same to the outputs, and cuts those down.
  let cut (Y : L → Tiled F T B) (l : L) : Matrix R R F := (Y l).submatrix keep keep
  let arrange (pairs : L × B × B → Matrix S S F × Matrix T T F) :=
    (ofBlocks fun u => (pairs u).1, cut (ofBlocks fun u => (pairs u).2))
  have cut_wires : IsProj cut := .pi fun l => .submatrix keep keep (f := fun Y : L → Tiled F T B => Y l) (.apply l)
  have wires : IsProj arrange :=
    (isProj_ofBlocks.comp (by fun_prop)).prodMk (cut_wires.comp (isProj_ofBlocks.comp (by fun_prop)))
  have uniform : law arrange = unif _ :=
    law_family_pair law_ofBlocks ((law_comp law_ofBlocks cut).trans
      (law_pi_unif fun _ => law_submatrix_eq_unif distinct distinct))
  have real (key : Operator F S T) :
      (samples (L × B × B) key.apply).map arrange = law fun X => (X, cut fun l => insideTiles key (X l)) :=
    law_comp law_ofBlocks fun X => (X, cut fun l => insideTiles key (X l))
  simpa only [Pseudorandom, Law.bind_map, real, unif_map, uniform, cut] using Indist.map_proj random wires

end OneImage

variable [Field F] [Fintype F] [Coded F] [Bits F] [Faithful F] {L : ℕ → Type} [∀ n, Fintype (L n)] [∀ n, Coded (L n)]

/-! ## The square -/

/-- **The squares look random together.** They have the same keys, and each has an `X` of its own. -/
theorem squares_look_random {m Q : ℕ} {d z D s t : ℕ → ℕ} {design : ∀ n, Design F m (d n) (z n) Q (D n) (s n) (t n)}
    (fast : Tractable design) (hL : Listed enc L) {keys : ∀ n, Law (Operator F (Fin (s n)) (Fin (t n)))}
    (random : LooksRandom fun n =>
      (keys n).bind fun key => samples (L n × Box (m + 1) (d n) × Box (m + 1) (d n)) key.apply) :
    LooksRandom fun n =>
      ((keys n).iid (Cell Q (D n))).bind fun f => law fun (X : L n → _) l => (design n).square f (X l) := by
  obtain ⟨⟩ := fast.sizes
  -- A cell of the hybrid argument holds that cell of every square.
  have cells := looksRandom_by_grades keys (fun _ j => (grade j).val)
    (fun n j key (X : L n → _) l => (design n).keptImage j key (X l)) (fun n f X j l => (design n).cross f (X l) j)
    (fun n f f' X j same => funext fun l => (design n).cross_congr (X l) j same)
    (Polynomially.imp random (.of_forall fun n _ _ h j => pseudorandom_image h ((design n).keptRow_injective j)))
    (by polytime [fast.keptImage]) (by polytime [fast.cross])
  -- Laying the cells out in squares only rearranges their entries.
  refine cells.rewire (fun n cells l => ofCells fun j => cells j l) (fun n => ?_) fun n => ?_
  · exact .pi fun l => isProj_matrix_iff.2 fun (p, a, Z) (p', b, Z') =>
      isProj_matrix_iff.1 ((IsProj.apply l).comp (.apply (a, b))) (p, Z) (p', Z')
  · exact law_eq_unif_of_inverse (fun U (a, b) l => (U l).submatrix (fun (p, Z) => (p, a, Z)) fun (p, Z) => (p, b, Z))
      (fun _ => rfl) fun _ => rfl

/-! ## Working backwards -/

/-- **Working backwards.** If random-looking matrices differ from mosaics by some noise, then that noise hides fresh
random mosaics in the same pattern. Nothing is asked of the tiles of the first mosaics. -/
theorem noisyMosaics_look_random {P G Color Ω : ℕ → Type} [∀ n, Fintype (P n)] [∀ n, Coded (P n)] [∀ n, Fintype (G n)]
    [∀ n, Coded (G n)] [∀ n, Finite (Color n)] {pattern : ∀ n, G n → G n → Color n} (coins : ∀ n, Law (Ω n))
    (square noise : ∀ n, Ω n → L n → Tiled F (P n) (G n)) (random : LooksRandom fun n => (coins n).map (square n))
    (near : ∀ n ω l, ∃ W, square n ω l = mosaic (pattern n) W + noise n ω l) (hL : Listed enc L := by polytime)
    (hP : Listed enc P := by polytime) (hG : Listed enc G := by polytime) :
    LooksRandom fun n => noisyMosaics (pattern n) ((coins n).map (noise n)) := by
  choose W near using near
  refine random.reduction (fun n => law fun (Y : L n → Color n → Matrix (P n) (P n) F) l => mosaic (pattern n) (Y l))
    (fun n U fresh => U + fresh) (by polytime) (fun n => ?_) fun n => ?_
  · -- A square plus a fresh mosaic has the tiles `Y + W`, which are uniform whatever `W` is.
    ext φ
    simp only [noisyMosaics, Law.ex_bind, Law.ex_map, ex_law, Law.ex_comm (unif _) (coins n)]
    refine Law.ex_congr _ fun ω => ?_
    conv_rhs => rw [← ex_unif_add (W n ω)]
    refine Law.ex_congr _ fun Y => congrArg φ (funext fun l => ?_)
    simp only [Pi.add_apply, near, mosaic_add]
    abel
  · -- A uniform matrix plus a mosaic is uniform.
    ext φ
    simp only [Law.ex_bind, Law.ex_map]
    rw [Law.ex_comm]
    simp only [ex_unif_add, Law.ex_const]

end OilAndVinegar.Mosaic
