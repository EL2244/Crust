import Vrf.Ring.Quantum.Proof.Trees.ForgeRoot
import Vrf.Ring.Quantum.Witness.AnyKey
import Vrf.Ring.Proof.PresetsCode
/-! # Witnesses, broken schemes and pins for extraction and for rings under a root -/
noncomputable section
namespace Vrf.Ring.Opened.Witness
open Common Classical Function Vrf.Ideal Vrf.Qrom Vrf.Ring.Scheme Vrf.Ring.Witness Vrf.Ring.Owned.Witness
open Vrf.Vole (val fixed_eq_val)
variable (f : Bool → Option Unit → Bool) (loose lax : Prop)
/-- The proof is the key. One inverse call returns its input, and a blind extractor gives nothing. -/
def opener (blind : Bool) : (toy f loose lax).Opener :=
  ⟨Bool, fun _ => Bool, .ret, fun _ k => .ask (.inr k) fun k : Bool => .ret (if blind then none else some k)⟩
def kit (blind : Bool) : Rooted .none Bool Unit Unit Bool :=
  ⟨toy f loose lax, anyList .., opener f loose lax blind, mute .., 0, 1, plain, ⟨fun _ => trivial, fun _ _ _ => trivial,
    fun _ _ => ⟨le_rfl, fun _ => trivial⟩, fun _ _ => ⟨le_rfl, fun _ => trivial⟩⟩, (Quantum.Lifting.mixtures.1 _ _ _).1 _⟩
abbrev missed (blind) (A : Hands f loose lax) := (opener f loose lax blind).missed (outerHash Unit Bool Bool) (mute ..) ((anyList ..).prover A)
abbrev strays (blind) (A : Hands f loose lax) :=
  qstray (lists loose) ((opener f loose lax blind).side (Y := Bool) (mute ..)) ((anyList ..).strayer (opener f loose lax blind) A)
abbrev collided (blind) (A : Hands f loose lax) :=
  qcoll (toy f loose lax).F ((opener f loose lax blind).side (Y := Bool) (mute ..)) ((anyList ..).collider (opener f loose lax blind) A)
variable {f loose lax}
theorem chance_never {W : Ideal.World} {G α : Type} {RG : G → Type} (E : Env G RG) (B : Prog _ (Two W.R RG) α) {φ : W.Ω → α → Prop}
    (h : ∀ ω a, ¬ φ ω a) : (chanceBy W E fun ω => φ ω <$> B) = 0 := le_antisymm ((chance_mono E B (ψ := fun _ _ => False) h).trans_eq (by
  simp only [chanceBy, ← mean_ind_true, mean_bind, law_map, mean_map]; simp)) ENNReal.toReal_nonneg
theorem never {G : Type} {RG : G → Type} (E : Env G RG) (B) : (opener f loose False false).missed E (mute ..) B = 0 := by
  have one (l : List ((toy f loose False).St × Bool)) : Leaves Not (Core.anyOf l (opener f loose False false).misses : (toy f loose False).Wide RG Prop) := by
    induction l with
    | nil => exact id
    | cons x l ih =>
      refine (?_ : Leaves Not (_ >>= fun w => pure (_ ∨ w)))
      exact Hop.leaves_bind ih fun w hw u => u.elim (fun u => u.2 ⟨x.2, rfl, (@of_decide_eq_true _ (_) u.1).resolve_left id⟩) hw
  exact congrArg ENNReal.toReal (pr_never _ (Hop.leaves_bind (Hop.leaves_true B) fun l _ => one l))
theorem extracts : (opener f loose False false).Extracts (mute ..) fun _ _ _ _ => 0 := fun _ _ _ _ _ _ _ _ _ _ _ => (never ..).le
theorem miss_zero (A : Hands f loose False) : missed f loose False false A = 0 := never ..
theorem stray_zero (b) (A : Hands f False lax) : strays f False lax b A = 0 := chance_never _ _ fun _ _ ⟨_, _, _, _, n, o⟩ => n (o.resolve_left id)
theorem chance_le_one {W : Ideal.World} {G : Type} {RG : G → Type} (E : Env G RG) (p) : chanceBy W E p ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one ((PMF.coe_le_one _ _).trans_eq ENNReal.ofReal_one.symm)
/-- **The premises hold together.** In the sound toy scheme the extractor misses nothing, no path is stray, and no keys collide. -/
theorem sound_root : (kit same False False false).Bounds (fun _ _ _ _ => 0) Bool (fun _ => 0) ∧
    ∀ A : Hands same False False, missed _ _ _ false A = 0 ∧ strays _ _ _ false A = 0 ∧ collided _ _ _ false A = 0 :=
  ⟨rootedBound _ _ _ _ _ _ _ _ _ extracts fun _ => (chance_never _ _ fun _ _ ⟨_, _, _, _, n, o⟩ => n (o.resolve_left id)).le,
    fun A => ⟨miss_zero A, stray_zero _ A, chance_never _ _ fun _ _ ⟨_, _, _, _, n, e⟩ => n e⟩⟩
/-- **Each term is needed.** With paths for unlisted keys the finder of stray paths wins, with a verifier that accepts all the extractor
misses, and with two keys under one public key the finder of collisions wins. The other terms vanish. -/
theorem broken_root :
    (let A : Hands same True False := .ret [claim [] true true]; missed _ _ _ false A = 0 ∧ strays _ _ _ false A = 1) ∧
    (let A : Hands same False True := .ret [claim [] true true]; strays _ _ _ false A = 0 ∧ missed _ _ _ false A = 1) ∧
    let A : Hands onePk False False := .ret [claim [true] true true, claim [true] false false]
    missed _ _ _ false A = 0 ∧ strays _ _ _ false A = 0 ∧ 1 / 2 ≤ collided _ _ _ false A := by
  refine ⟨⟨miss_zero _, le_antisymm (chance_le_one ..) ?_⟩, ⟨stray_zero .., le_antisymm (Env.pr_le_one ..) ?_⟩, miss_zero _, stray_zero .., ?_⟩
  · have := ((qRooted _ _ _ _ _ Bool (kit same True False false)).1 fun _ => .ret [claim [] true true]).1
    change _ ≤ missed same True False false _ + strays same True False false _ + Owned.Witness.twins same True False _ at this
    erw [loose_kit.1, miss_zero, twin_same] at this; linarith!
  · have := ((qRooted _ _ _ _ _ Bool (kit same False True false)).1 fun _ => .ret [claim [] true true]).1
    change _ ≤ missed same False True false _ + strays same False True false _ + Owned.Witness.twins same False True _ at this
    erw [lax_kit.1, stray_zero, twin_same] at this; linarith!
  · have := ((qRooted _ _ _ _ _ Bool (kit onePk False False false)).1 fun _ => .ret [claim [true] true true, claim [true] false false]).2
    change _ ≤ missed onePk False False false _ + strays onePk False False false _ + collided onePk False False false _ at this
    erw [shared_kit.1, miss_zero, stray_zero] at this; linarith!
/-- **An extractor that gives nothing** misses a true proof, alone and beside the simulator. A simulated statement does not count. -/
theorem blind_root : let S := toy same False False; let x : S.St × S.Pf := (⟨[true], (), (), true⟩, true)
    let T : S.Told := ⟨Unit, (), fun _ _ => .ret (), fun _ _ => .ret (none, ())⟩
    (opener same False False true).missed .closed (mute ..) (.ret [x]) = 1 ∧ (opener same False False false).missed .closed (mute ..) (.ret [x]) = 0 ∧
    T.missed (opener same False False true) .closed (mute ..) (.ret x) = 1 ∧ T.missed (opener same False False false) .closed (mute ..) (.ret x) = 0 ∧
    T.missed (opener same False False true) .closed (mute ..) (.ask (.prove x.1 ()) fun _ => .ret x) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> refine (Math.pr_pure ..).trans ?_ <;> simp [toyRel]
/-- Pins for the games, the wrappers and the marks. -/
theorem root_pins {W : Ideal.World} {K X M V Y : Type} [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y] (S : Scheme W K X M V) (L : S.Listed)
    (O : S.Opener) (E₀ o z p i a s) :
    (O.expand (.inl p) = call p ∧ O.expand (.inr i) = O.answer i ∧ (O.world E₀).start = E₀.start ∧
      (O.world E₀).answer (.inr i) s = lawWith E₀.answer (O.answer i) s ∧ O.side (Y := Y) E₀ = Core.beside (O.world E₀) (.random fun _ : X × V => unif Y)) ∧
    (O.onProof (.inl z) = false ∧ O.onProof (.inr (.inl (.inl p))) = true ∧ O.onProof (.inr (.inl (.inr i))) = true ∧ O.onProof (.inr (.inr a)) = false) ∧
    (O.onWorld o (.inl z) = o z ∧ O.onWorld o (.inr (.inl (.inl p))) = false ∧ O.onWorld o (.inr (.inr a)) = false) ∧
    (L.prover (Y := Y) (.ret []) = .ret [] ∧ L.strayer (Y := Y) O (.ret []) = .ret none ∧ L.collider (Y := Y) O (.ret []) = .ret none) ∧
    (anyList same False False).prover (.ret [claim [true] false true, ([false], (), (), none)] : Hands ..) = .ret [(⟨[true], (), (), false⟩, true)] ∧
    (∀ nv q d h n, openErr nv q d h n = Core.work q d (h + n * nv + 1) / 2 ^ 129 + Select.chainBound (Core.work q d (h + n * nv + 1)) (3 / 2 ^ 128) (2 ^ 256) 4) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, fun _ _ _ _ _ => rfl⟩
/-- Pins for the cipher: a leaf makes one forward call under its own key, an inverse call makes one inverse call, which undoes it, and
other points pass. An inverse call of the random oracle returns a seed with the commitment. -/
theorem cipher_pins (F : Vole.Whole) (e : F.Seed ↪ F.Com) (π : LeafPlace F → Equiv.Perm F.Com) (g σ i j s h) :
    let G := Math.join (fun x : LeafPlace F × Bool × F.Com => Core.both (π x.1) x.2) g
    val G (byCipher F e (.inl (.leaf σ i j s))) = (π (σ, ⟨i, j⟩) (e s), (g (.leaf σ i j s)).2) ∧
    val G (byCipher F e (.inr (σ, ⟨i, j⟩, π (σ, ⟨i, j⟩) (e s)))) = s ∧ val G (byCipher F e (.inl (.one h))) = g (.one h) ∧
    (g (.leaf σ i j (val g (invertCom F.ops (σ, ⟨i, j⟩, (g (.leaf σ i j s)).1))))).1 = (g (.leaf σ i j s)).1 ∧
    onMiddle (Z := Unit) (P := Unit) (G := Unit) (.inr (.inl ())) = true ∧ onMiddle (Z := Unit) (P := Unit) (G := Unit) (.inl ()) = false ∧
      onMiddle (Z := Unit) (P := Unit) (G := Unit) (.inr (.inr ())) = false := by
  refine ⟨rfl, ?_, rfl, ?_, rfl, rfl, rfl⟩
  · have x : ∃ t, e t = (π (σ, ⟨i, j⟩)).symm (π (σ, ⟨i, j⟩) (e s)) := ⟨s, (Equiv.symm_apply_apply ..).symm⟩
    exact (dif_pos x).trans (e.injective (x.choose_spec.trans (Equiv.symm_apply_apply ..)))
  · have x : ∃ t, (val g (F.ops.leaf σ i j t)).1 = (g (.leaf σ i j s)).1 := ⟨s, rfl⟩
    have : val g (invertCom F.ops (σ, ⟨i, j⟩, (g (.leaf σ i j s)).1)) = x.choose := by
      simp only [invertCom, Vole.val_map, Vole.val_all]; exact dif_pos x
    rw [this]; exact x.choose_spec
/-- Pins for the ideal run. With no member, the run hands on what the attacker returns. -/
theorem form_pins :
    let T : (toy same False False).Told := ⟨Unit, (), fun _ _ => .ret (), fun _ _ => .ret (none, ())⟩; let L := anyList same False False
    (L.forged (Y := Bool) (U := 0) T fun _ => .ret (claim [true] true true)) = .draw (unif (Fin 0 × Option Unit → Bool)) (fun _ => .ret [claim [true] true true]) ∧
    L.provedOn (Y := Bool) (U := 0) (fun _ => .ret (claim [true] true true)) = fun _ => .ret ([true], []) :=
  ⟨rfl, rfl⟩
/-- The leaves are at most a quarter of the count for a verification. At 2^40 queries in 2^40 layers, 2^64 calls and 2^20 claims the move
to a cipher turns ε' into at most (√ε' + 2^-22)². -/
theorem lift_figure : (∀ (S : Setup) (X M : Type), 4 * leafCount S.G ≤ S.nv X M) ∧
    √(Core.work (2 ^ 40 : ℕ) (2 ^ 40 : ℕ) ((2 ^ 64 : ℕ) + (2 ^ 20 : ℕ) * (90752 + 90752)) / 2 ^ 128) ≤ 1 / 2 ^ 22 := by
  refine ⟨fun S X M => le_trans (by change _ ≤ 4 * leafCount S.G + _ + _ + _; omega) (Vole.le_nv (S.whole X M).S (S.whole X M).R), ?_⟩
  have a : √(((2 ^ 64 : ℕ) : ℝ) + (2 ^ 20 : ℕ) * (90752 + 90752)) ≤ 2 ^ 33 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
  have b : √(((2 ^ 40 : ℕ) : ℝ) * (2 ^ 40 : ℕ)) ≤ 2 ^ 40 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
  exact Real.sqrt_le_iff.2 ⟨by positivity, le_trans (b := (2 ^ 33 + 2 * 2 ^ 40) ^ 2 / 2 ^ 128) (by unfold Core.work; gcongr) (by norm_num)⟩
instance : Nonempty (Rooted .none Bool Unit Unit Bool) := ⟨kit same False False false⟩
end Vrf.Ring.Opened.Witness
