import ShannonKEM.Bridge.Decapsulation
import ShannonKEM.ManyKeys.MasterSeeds
/-!
# The general games draw the same worlds

Both games of the general form draw keys and ciphertexts in the same way. For ShannonKEM the result is
the world before the blocks of the master seeds are planted, with the bits in another order.
-/
noncomputable section
namespace ShannonKEM.KEM.ManyKeys
open Classical Sum Function Params Bridge
open Transform (Encryption DecapsAnswer SharedKey CorruptingAttacker Name)
variable {P : Params} {U S lm n : ℕ} {Pk C : Type}
attribute [local irreducible] Scheme.Parameters.keyVectors avg

/-- The blocks `rest`, with the two halves `a` and `b` of the key seed and the string `z` at their
start. -/
def joined (a b z : Fin U → Seed) (rest : Blocks U) : Blocks U := fun u i =>
  if i.1 < 320 then bitAt (a u) i else if i.1 < 640 then bitAt (b u) (i - 320)
  else if i.1 < 960 then bitAt (z u) (i - 640) else rest u i

theorem joined_parts (a b z : Fin U → Seed) (rest : Blocks U) :
    a = (fun u => slice (bitAt (joined a b z rest u)) 0) ∧
    b = (fun u => slice (bitAt (joined a b z rest u)) 320) ∧
    z = fun u => slice (bitAt (joined a b z rest u)) 640 := by
  refine ⟨?_, ?_, ?_⟩ <;> funext u i <;> rw [slice, bitAt_of_lt _ (by omega), joined] <;>
    dsimp only <;> split_ifs <;> first | omega | simp

theorem ex_joined (φ : Blocks U → ℝ) : ((unif _).ex fun rest => (unif _).ex fun a =>
    (unif _).ex fun b => (unif _).ex fun z => φ (joined a b z rest)) = (unif _).ex φ := by
  have add (x y : Seed) (i : ℕ) : bitAt (x + y) i = bitAt x i + bitAt y i := by
    unfold bitAt; split <;> simp
  let join : Blocks U × (Fin U → Seed) × (Fin U → Seed) × (Fin U → Seed) →+ Blocks U :=
    .mk' (fun p => joined p.2.1 p.2.2.1 p.2.2.2 p.1) fun p q => by
      funext u i
      simp only [joined, Prod.fst_add, Prod.snd_add, Pi.add_apply, add]
      split_ifs <;> rfl
  have onto : Surjective join := fun x => by
    refine ⟨(x, fun u => slice (bitAt (x u)) 0, fun u => slice (bitAt (x u)) 320,
      fun u => slice (bitAt (x u)) 640), funext₂ fun u i => ?_⟩
    simp only [join, AddMonoidHom.mk'_apply, joined]
    split_ifs
    rotate_right
    · rfl
    all_goals rw [bitAt_slice _ _ (by omega), ← bitAt_val (x u)]; exact congrArg _ (by omega)
  rw [← ex_unif_comp (law_of_surjective join onto) φ]
  simp only [ex_unif_pair, join, AddMonoidHom.mk'_apply]

theorem cast_parts {A B B' C : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] [Finite B']
    [Nonempty B'] [Finite C] [Nonempty C] {f : Blocks U → (a b z : Fin U → Seed) → A → B → C → Prop}
    {g : Blocks U × C × A × B' → Prop} (e : B → B') (uniform : law e = unif B')
    (same : ∀ rest a b z w fresh H, f rest a b z w fresh H = g (joined a b z rest, H, w, e fresh)) :
    (unif (Blocks U)).ex (fun rest => ((avg fun a => avg fun b => avg fun z => avg fun w =>
      avg fun fresh => Pr fun H => f rest a b z w fresh H : ℚ) : ℝ)) = (unif _).pr g := by
  simp only [cast_avg, cast_Pr, same, pr_unif_prod]
  refine (ex_joined fun master => (unif A).ex fun w => (unif B).ex fun fresh =>
    (unif C).pr fun H => g (master, H, w, e fresh)).trans (Law.ex_congr _ fun master => ?_)
  rw [Law.ex_comm (unif C)]
  exact Law.ex_congr _ fun w => (Law.ex_comm ..).trans
    (Law.ex_congr _ fun H => pr_unif_comp uniform fun random => g (master, H, w, random))

variable [Transform.KeyLength]

/-- What the general games draw. -/
structure View (lm : ℕ) (Pk C : Type) (U S : ℕ) where
  H : Transform.Hash lm
  (a b z seed : Fin U → Seed)
  pk : Fin U → Bits Pk
  ct : Fin S → Bits C
  (sent shown : Fin S → SharedKey)
  oracle : Fin U → Bits C → Bits DecapsAnswer

/-- The attacker's input in the game without corruptions. -/
def View.input (v : View lm Pk C U S) :
    Bits ((Fin U × (Fin 320 ⊕ Pk) ⊕ Fin S × (C ⊕ Fin keyBits)) ⊕ Fin U × Fin 320) :=
  ((fun p => (v.seed p.1 ⧺ v.pk p.1) p.2) ⧺ fun p => (v.ct p.1 ⧺ v.shown p.1) p.2) ⧺
    fun p => v.z p.1 p.2

/-- Her input in the game with corruptions. -/
def View.publicData (v : View lm Pk C U S) : Bits (Fin U × (Fin 320 ⊕ Pk ⊕ Fin 320) ⊕ Fin S × C) :=
  (fun p => (v.seed p.1 ⧺ v.pk p.1 ⧺ v.z p.1) p.2) ⧺ fun p => v.ct p.1 p.2

/-- The output and the requests of an attacker in that game. -/
def View.run (v : View lm Pk C U S) (nu : Fin U → Name) (ns : Fin S → Name)
    (M : CorruptingAttacker lm Empty C (Fin U × (Fin 320 ⊕ Pk ⊕ Fin 320) ⊕ Fin S × C))
    (long : Transform.LongHash Empty) : Bit × List (Transform.Request × Name) :=
  M.run v.H long (fun name ct => Transform.named nu (v.oracle · ct) name)
    (Transform.answerRequest nu ns (fun u => v.a u ⧺ v.b u) v.sent v.shown) v.publicData fun _ => []

section
variable (G : Encryption lm) [G.RelabelPositions] (dig : G.Digest)
  (φ : (Fin n → Transform.Block) → G.Sk) (dest : Fin S → Fin U) (real : Prop)

/-- The view for given keys and core ciphertexts. -/
def viewFrom (H : Transform.Hash lm) (a b z seed : Fin U → Seed) (sk : Fin U → G.Sk)
    (w : Fin S → Bits (Transform.SaltAndMessage lm)) (fresh : Fin S → SharedKey)
    (pk : Fin U → Bits G.Pk) (ct : Fin S → Bits G.Ciphertext) : View lm G.Pk G.Ciphertext U S :=
  let turn u := dig.relabel (seed u) (pk u)
  let sent s := G.sharedKey dig H (seed (dest s)) (pk (dest s))
    (Transform.first40 (G.coins H (seed (dest s)) (w s) 0)) (ct s)
  { H, a, b, z, seed, pk, sent
    ct s := turn (dest s) (ct s)
    shown s := if real then sent s else fresh s
    oracle u y := G.decapsOracle dig H (seed u) (sk u) (z u) (∃ s, dest s = u ∧ ct s = turn u y)
      (turn u y) }

def viewOf (a b z : Fin U → Seed) (w : Fin S → Bits (Transform.SaltAndMessage lm))
    (fresh : Fin S → SharedKey) (H : Transform.Hash lm) : View lm G.Pk G.Ciphertext U S :=
  let x u := Transform.hashStream H 4 (n + 1) (a u) (Transform.zeroPad (b u))
  let seed u := Transform.first40 (x u 0)
  let sk u := φ fun j => x u j.succ
  let pk u := G.publicKey (G.matrix H (seed u)) (sk u)
  viewFrom G dig dest real H a b z seed sk w fresh pk fun s =>
    G.encryptWith H (seed (dest s)) (pk (dest s)) (G.coins H (seed (dest s)) (w s)) (w s)

/-- The probability that the view has the property `Φ`. -/
def viewPr (Φ : View lm G.Pk G.Ciphertext U S → Prop) : ℚ :=
  avg fun a => avg fun b => avg fun z => avg fun w => avg fun fresh => Pr fun H =>
    Φ (viewOf G dig φ dest real a b z w fresh H)

theorem ccaGame_eq_viewPr (A : Transform.Attacker lm Empty (Fin U) G.Ciphertext Unit (G.AttackerInput U S))
    (Φ : View lm G.Pk G.Ciphertext U S → Prop)
    (same : ∀ v long, A.run v.H long v.oracle v.input (fun _ => []) () = 1 ↔ Φ v) :
    G.ccaGame (fun _ => dig) φ dest id (fun H long D y => ind (A.run H long D y (fun _ => []) () = 1))
      real = viewPr G dig φ dest real Φ :=
  (avg_congr fun long => avg_congr fun a => avg_congr fun b => avg_congr fun z => avg_congr fun w =>
    avg_congr fun fresh => avg_congr fun H =>
      ind_congr (same (viewOf G dig φ dest real a b z w fresh H) long)).trans
    (avg_const (viewPr G dig φ dest real Φ))

theorem corruptionGame_eq_viewPr (nu : Fin U → Name) (ns : Fin S → Name) (can : Fin S → Prop)
    (M : CorruptingAttacker lm Empty G.Ciphertext (G.PublicData U S))
    (Φ : View lm G.Pk G.Ciphertext U S → Prop) (same : ∀ (v : View lm G.Pk G.Ciphertext U S) long,
      (v.run nu ns M long).1 = 1 ∧ Transform.Fair nu ns dest can (v.run nu ns M long).2 ↔ Φ v) :
    G.corruptionGame (fun _ => dig) φ nu ns dest can M real = viewPr G dig φ dest real Φ :=
  (avg_congr fun long => avg_congr fun a => avg_congr fun b => avg_congr fun z => avg_congr fun w =>
    avg_congr fun fresh => avg_congr fun H =>
      ind_congr (same (viewOf G dig φ dest real a b z w fresh H) long)).trans
    (avg_const (viewPr G dig φ dest real Φ))

end

/-! ## The views of ShannonKEM -/

abbrev SchemeView (P : Params) (U S : ℕ) : Type := View P.m (Fin P.ℓA × Fin P.k) (Layout P) U S

variable (length : P.keyLength = keyBits)

def worldOf (v : SchemeView P U S) : World P U S where
  H := v.H
  masterSeed := 0
  user u := (v.seed u ⧺ v.pk u) ⧺ v.z u
  ciphertext s := v.ct s ∘ layout
  key s := v.sent s ∘ Fin.cast length
  challenge s := v.shown s ∘ Fin.cast length
  decaps u ct := v.oracle u (ct ∘ position) ∘ answerPosition length

attribute [local ext] World

variable [Scheme.Coding] (X : P.Implementation) (same : SameDecoder X) (dest : Fin S → Fin U)
include same

theorem worldOf_viewFrom (real : Bool) (H : P.Hash) (sk : Fin U → P.SecretKey) (x : Fin S → P.Point)
    (fresh : Fin S → SharedKey) {a b seed : Fin U → Seed}
    {blocks : Fin U → Fin (dimensions P).keyBlocks → Bits (Fin 1088)}
    (hseed : seed = fun u => (sk u).seed) (key : ∀ u, (dimensions P).keyVectors (blocks u) = (sk u).vectors)
    {y : Fin U → Bits (general P).Pk} {ct : Fin S → Bits (general P).Ciphertext}
    (hy : y = fun u => (general P).publicKey ((general P).matrix H (seed u)) (blocks u))
    (hct : ct = fun s => (general P).encryptWith H (seed (dest s)) (y (dest s))
      ((general P).coins H (seed (dest s)) (x s)) (x s)) :
    worldOf length (viewFrom (general P) (digestOf X) dest (real = true) H a b (fun u => (sk u).ζ) seed
      blocks x fresh y ct) = X.world dest real H 0 sk x fun s => fresh s ∘ Fin.cast length := by
  subst hseed
  obtain rfl := hy.trans (funext fun u => publicKey_eq H (key u))
  obtain rfl := hct.trans
    (funext fun s => encrypt_eq H same.toSameCode (publicKey H (sk (dest s))) (x s))
  have sent (s : Fin S) := (sharedKey_eq X H length (publicKey H (sk (dest s))) _ _).trans
    (congrArg (X.derive H (publicKey H (sk (dest s))) · (encrypt H (publicKey H (sk (dest s))) (x s)))
      (preKey_eq H (publicKey H (sk (dest s))) (x s)))
  refine World.ext rfl rfl (funext fun u => rfl) (funext fun s => ?_) (funext sent)
    (funext fun s => ?_) (funext₂ fun u q => ?_)
  · exact (congrArg (· ∘ layout) (relabel_eq X (publicKey H (sk (dest s)))
      (encrypt H (publicKey H (sk (dest s))) (x s)))).trans (comp_position_layout _)
  · have choice {_ : Decidable (real = true)} {k f : SharedKey} {k'} (e : k ∘ Fin.cast length = k') :
        (if real = true then k else f) ∘ Fin.cast length =
          @ite _ (real = true) (instDecidableEqBool ..) k' (f ∘ Fin.cast length) := by
      cases real <;> simp [e]
    exact choice (sent s)
  · refine (congrArg (fun c => (general P).decapsOracle (digestOf X) H (sk u).seed (blocks u) (sk u).ζ
      (∃ s, dest s = u ∧ encrypt H (publicKey H (sk (dest s))) (x s) ∘ position = c) c ∘
        answerPosition length) (relabel_eq X (publicKey H (sk u)) q)).trans ?_
    refine oracle_of_parts H length (general P) _ _
      (X.derive H (publicKey H (sk u)) · (X.relabel (publicKey H (sk u)) q)) (publicKey_eq H (key u))
      (exists_congr fun s => and_congr_right ?_) (check_eq X H same (key u) _)
      fun k => sharedKey_eq X H length (publicKey H (sk u)) k _
    rintro rfl
    refine comp_position_inj.trans ⟨fun e => ?_, fun e => ?_⟩
    · exact (congrArg _ e).trans (Correctness.relabel_relabel X _ q)
    · exact (Correctness.relabel_relabel X (publicKey H (sk (dest s))) _).symm.trans (congrArg _ e)

theorem worldOf_viewOf (real : Bool) (H : P.Hash) (x : Fin S → P.Point) (fresh : Fin S → SharedKey)
    {a b z : Fin U → Seed} (master : Blocks U) (parts : a = (fun u => slice (bitAt (master u)) 0) ∧
      b = (fun u => slice (bitAt (master u)) 320) ∧ z = fun u => slice (bitAt (master u)) 640) :
    worldOf length (viewOf (n := (dimensions P).keyBlocks) (general P) (digestOf X) id dest (real = true)
      a b z x fresh H) = drawn X dest real (master, H, x, fun s => fresh s ∘ Fin.cast length) := by
  obtain ⟨rfl, rfl, rfl⟩ := parts
  exact worldOf_viewFrom length X same dest real H (fun u => expand H (master u)) x fresh
    (funext fun u => seed_eq H (master u)) (fun u => keyVectors_eq H same.weight (master u)) rfl rfl

/-- A bound for the general games, for each fixed end of the blocks, bounds the advantage in the drawn
worlds. -/
theorem drawn_advantage_le (Ψ : Blocks U → World P U S → Prop) {ε : ℚ}
    (bound : ∀ rest : Blocks U,
      let Φ (v : SchemeView P U S) := Ψ (joined v.a v.b v.z rest) (worldOf length v)
      |viewPr (n := (dimensions P).keyBlocks) (general P) (digestOf X) id dest True Φ -
        viewPr (n := (dimensions P).keyBlocks) (general P) (digestOf X) id dest False Φ| ≤ ε) :
    |(unif (Draw P U S)).pr (fun ω => Ψ ω.1 (drawn X dest true ω)) -
      (unif (Draw P U S)).pr fun ω => Ψ ω.1 (drawn X dest false ω)| ≤ ε := by
  have game (real : Bool) (r : Prop) (hr : r = (real = true)) : (unif (Blocks U)).ex (fun rest =>
      (viewPr (n := (dimensions P).keyBlocks) (general P) (digestOf X) id dest r
        fun v : SchemeView P U S => Ψ (joined v.a v.b v.z rest) (worldOf length v) : ℝ)) =
      (unif (Draw P U S)).pr fun ω => Ψ ω.1 (drawn X dest real ω) := by
    subst hr
    unfold viewPr
    exact cast_parts (fun (fresh : Fin S → SharedKey) s => fresh s ∘ Fin.cast length)
      (law_bijective (bijective_iff_has_inverse.2
        ⟨fun random s => random s ∘ Fin.cast length.symm, fun _ => rfl, fun _ => rfl⟩))
      fun rest a b z x fresh H => congrArg (Ψ (joined a b z rest))
        (worldOf_viewOf length X same dest real H x fresh _ (joined_parts a b z rest))
  rw [← game true True (by simp), ← game false False (by simp)]
  refine Law.abs_ex_sub_le_const _ fun rest => ?_
  rw [← Rat.cast_sub, ← Rat.cast_abs]
  exact Rat.cast_le.2 (bound rest)

end ShannonKEM.KEM.ManyKeys
