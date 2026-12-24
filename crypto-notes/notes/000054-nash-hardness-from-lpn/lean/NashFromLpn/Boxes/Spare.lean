import NashFromLpn.Boxes.Encodings
import NashFromLpn.Boxes.PuncturedKeys

/-!
# The spare box (Section 7)

Path hiding compares programs that compute the same function. To change the output at a random and secret leaf as well, we give
the program a random string `v`, its spare box. At the leaf `z` it tries to decrypt `v` with the key `κ[z] + H z`, and a plaintext
that begins with `2 N` zeros overrides the usual output.
-/

noncomputable section
namespace NashFromLpn.Spare
open Complexity Cryptography PathHiding Matrix

variable {N D : ℕ} {X Out : Type}

/-- The string `v` has room for `2 N` zeros and an output. -/
abbrev Box (N : ℕ) (Out : Type) : Type := Str (2 * N) × Out

/-- The key `κ`, the matrix `H` and the string `v`. -/
abbrev Extra (N D : ℕ) (Out : Type) : Type := Str N × Matrix (Fin N) (Fin D) F2 × Box N Out

/-- A state of the original program, the input so far, and those three. -/
abbrev State (N D : ℕ) (X Out : Type) : Type := X × Str D × Extra N D Out

/-- The co-path of a state with a spare box, put together from the co-paths `L` of the original state and `K` of the key. -/
def siblings (z : Str D) (L : Fin D → X) (K : Fin D → Str N) (H : Matrix (Fin N) (Fin D) F2) (v : Box N Out) :
    Fin D → State N D X Out := fun j => (L j, (sibling z j).foldl shiftIn 0, K j, H, v)

variable (G : Generator N) (P : TreeProgram X Out) (E : SimEncoding (State N D X Out) Out D)

abbrev Coins : Type := Extra N D Out × Str E.coins

/-- The paper's `Enc⁺`, as a function of its coins. It adds a random spare box and encodes the result. -/
def publish (a : X) (c : Coins E) : Str E.length := E.enc (a, 0, c.1) c.2

/-- The paper's `Sim⁺`. -/
def simulate (z : Str D) (L : Fin D → X) (o : Out) (c : Coins E) : Str E.length :=
  E.sim z (siblings z L (puncture G D c.1.1 (List.ofFn z)) c.1.2.1 c.1.2.2) o c.2

/-- A reduction can run the simulator, even on a leaf that it has to compute. -/
theorem small_simulate : ∃ e, ∀ {N D B : ℕ} {X Out : Type} [Bits X] [Bits Out] (G : Generator N)
    {E : SimEncoding (State N D X Out) Out D}, E.HasSize B →
      ∀ c, Small (N + D + G.1 + B) e fun q : Str D × (Fin D → X) × Out => simulate G E q.1 q.2.1 q.2.2 c := by
  obtain ⟨_, input⟩ : ∃ e, ∀ {D : ℕ} (j : Fin D), Small D e fun z : Str D => (sibling z j).foldl shiftIn (0 : Str D) :=
    ⟨_, fun {D} _ =>
      .walk_sibling (P := ⟨shiftIn, id⟩) (a := fun _ => (0 : Str D)) (z := fun z => z) (by small) (by small) (by small)⟩
  apply Exists.intro
  intro N D B X Out _ _ G E size c
  simp only [simulate, puncture_ofFn]
  unfold siblings tree
  small [size.sim]

variable [Bits Out] [AddCommGroup Out] [LinearBits Out] [Coded (Idx Out)]

/-- **Definition 7.1.** The program `P⁺`. -/
def program (D : ℕ) : TreeProgram (State N D X Out) Out where
  next := fun (a, y, κ, H, v) b => (P.next a b, shiftIn y b, (tree G).next κ b, H, v)
  out := fun (a, y, κ, H, v) =>
    let plaintext := v + expand G (Box N Out) (κ + H *ᵥ y)
    if plaintext.1 = 0 then plaintext.2 else P.out a

section
variable (a : X) (κ : Str N) (H : Matrix (Fin N) (Fin D) F2) (v : Box N Out) (z : Str D)

theorem walk_eq (y : Str D) (p : List F2) :
    (program G P D).walk (a, y, κ, H, v) p = (P.walk a p, p.foldl shiftIn y, (tree G).walk κ p, H, v) := by
  induction p generalizing a y κ with
  | nil => rfl
  | cons b p ih => exact ih ..

theorem coPath_eq :
    (program G P D).coPath (a, 0, κ, H, v) z = siblings z (P.coPath a z) (puncture G D κ (List.ofFn z)) H v := by
  rw [puncture_ofFn]
  exact funext fun _ => walk_eq ..

theorem value_eq : (program G P D).value (a, 0, κ, H, v) z =
    let plaintext := v + expand G (Box N Out) ((tree G).walk κ (List.ofFn z) + H *ᵥ z)
    if plaintext.1 = 0 then plaintext.2 else P.value a z := by
  rw [TreeProgram.value, walk_eq, foldl_shiftIn]
  rfl

/-- A spare box that holds `o` and opens with the key `k`. -/
def filled (o : Out) (k : Str N) : Box N Out := (0, o) + expand G _ k

theorem value_filled (o : Out) :
    (program G P D).value (a, 0, κ, H, filled G o ((tree G).walk κ (List.ofFn z) + H *ᵥ z)) z = o := by
  rw [value_eq, filled, LinearBits.add_add_cancel_right]
  exact ite_eq_left rfl

/-! ## A random spare box never opens -/

/-- Some key opens `v`. -/
def Opens : Prop := ∃ k, (v + expand G (Box N Out) k).1 = 0

theorem value_of_not_opens (shut : ¬Opens G v) : (program G P D).value (a, 0, κ, H, v) z = P.value a z :=
  (value_eq ..).trans (ite_eq_right fun h => shut ⟨_, h⟩)

end

variable [Finite Out]

/-- There are only `2 ^ N` keys, and each opens a fraction `2 ^ (-2 N)` of the strings. -/
theorem rarely_opens : ((unif (Extra N D Out)).pr fun s => Opens G s.2.2) ≤ 1 / 2 ^ N := by
  have one (k : Str N) : ((unif (Box N Out)).pr fun v => (v + expand G (Box N Out) k).1 = 0) ≤ 1 / 2 ^ (2 * N) := by
    show ((law fun v : Box N Out => v + expand G _ k).map Prod.fst).mass 0 ≤ _
    rw [law_add_right, ← unif_prod_unif, Law.prod_map_fst, mass_unif]
    simp
  show (((unif (Extra N D Out)).map Prod.snd).map Prod.snd).pr (Opens G) ≤ _
  rw [← unif_prod_unif, Law.prod_map_snd, ← unif_prod_unif, Law.prod_map_snd]
  refine (Law.pr_exists_le_card_mul_const _ one).trans_eq ?_
  simp [two_mul, pow_add]

variable {G P E}

/-- **Lemma 7.2(a).** So the published program almost always computes the original one. -/
theorem publish_correct (correct : E.Correct (program G P D)) (a : X) :
    ((law (publish E a)).pr fun text => E.read text ≠ P.value a) ≤ 1 / 2 ^ N := by
  refine le_trans ?_ (rarely_opens (D := D) (Out := Out) G)
  rw [← (unif (Extra N D Out)).prod_map_fst (unif (Str E.coins)), unif_prod_unif]
  exact (unif _).pr_mono fun c wrong => by_contra fun shut =>
    wrong (funext fun z => (correct _ _ z).trans (value_of_not_opens G P a _ _ _ z shut))

end NashFromLpn.Spare
