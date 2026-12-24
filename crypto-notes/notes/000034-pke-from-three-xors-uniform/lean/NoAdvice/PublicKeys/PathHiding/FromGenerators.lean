import NoAdvice.PublicKeys.PathHiding.Components
import NoAdvice.PublicKeys.Garbling
import NoAdvice.PublicKeys.KeyTrees

/-! # Path hiding: the components are secure

All the components of the encoding but the obfuscator are made from ten pseudorandom generators, through trees of keys
and garbled circuits. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 8192
namespace NoAdvice.PathHiding
open Pke Pke.Path Pke.Path.Pass Pke.Garble Unif Fast
reuse Pke.Path.Pass in ThreeXors.PublicKeys.PathHiding.GarblingTheObfuscator : pieces
reuse Pke.Path.Pass.Generators in ThreeXors.PublicKeys.PathHiding.GarblingTheObfuscator :
  garbling expand piece_wiring sim_eq
reuse Pke.Path.Pass.Kit.Computed in ThreeXors.PublicKeys.PathHiding.NodeProgramRunningTime : toParts

/-- A garbled net, with the pads `act` for the public input y, can be simulated from its value. -/
def garblingGame {n : ℕ} {X I Γ O : Type} [Fintype I] [Fintype Γ] [DecidableEq Γ] (pad : V n → Pads n Γ)
    (N : Net X I Γ O) (f : (X → F2) → (I → F2) → O → F2) : (X → F2) × (I → F2) × (I → Pads n Γ) → Game (Garbled n Γ O)
  | (x, y, act) =>
    { left := law fun q : Garble.Coins n Γ × _ => garble pad N q.1 x (plant₂ act y q.2)
      right := law fun q : (Γ → Label n) × (Row Γ → Label n) => Garble.simulate pad N y act q.1 q.2 (f x y) }

theorem secure_garblingGame {α : Type} [HasInput α] {e : α → Unif.Tree} {n : α → ℕ} {X I Γ O : α → Type}
    [∀ a, Coded (X a)] [∀ a, Coded (I a)] [∀ a, Coded (Γ a)] [∀ a, Coded (O a)] [∀ a, Finite (X a)] [∀ a, Fintype (I a)]
    [∀ a, Fintype (Γ a)] [∀ a, Finite (O a)] [∀ a, DecidableEq (Γ a)] {pad : ∀ a, V (n a) → Pads (n a) (Γ a)}
    {N : ∀ a, Net (X a) (I a) (Γ a) (O a)} {f : ∀ a, (X a → F2) → (I a → F2) → O a → F2}
    (computes : ∀ a, (N a).Computes (f a)) (safe : LooksUniform e pad) (hN : UNet e N) (hn : PTime e n)
    (hΓ : Listed e Γ) (hO : Listed e O) (hpad : PTime (ext e fun a => V (n a)) fun p => pad p.1 p.2) :
    SecureGame e fun a => garblingGame (pad a) (N a) (f a) := by
  have all := Garbling.secure (e := ext e fun a => (X a → F2) × (I a → F2) × (I a → Pads (n a) (Γ a)))
    (pad := fun p => pad p.1) (N := fun p => N p.1) (f := fun p => f p.1) (x := fun p => p.2.1) (y := fun p => p.2.2.1)
    (act := fun p => p.2.2.2) (fun p => computes p.1) safe.weaken (hN.pull _ ptree_ext) hn.weaken
    (hΓ.pull _ ptree_ext) (hO.pull _ ptree_ext) (by ptime) (by ptime) (by ptime) (by ptime)
  exact ⟨all.restrict⟩

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {n u w σ o b : α → ℕ} {Γ : α → Type} [∀ a, Coded (Γ a)]
  [∀ a, Fintype (Γ a)] {K : ∀ a, Kit (n a) (u a) (w a) (σ a) (o a) (Γ a)}
  {M : ∀ a, Maker (n a) (u a) (w a) (σ a) (o a) (b a) (Γ a)}

variable (e K) in
/-- The ten generators are pseudorandom for algorithms. -/
structure SecureKit : Prop where
  double : LooksUniform e fun a => (K a).double
  label : LooksUniform e fun a => (K a).label
  gate : LooksUniform e fun a => (K a).gate
  coin : LooksUniform e fun a => (K a).coin
  block : LooksUniform e fun a => (K a).block
  seed : LooksUniform e fun a => (K a).seed
  lab : LooksUniform e fun a => (K a).lab
  pad : LooksUniform e fun a => (K a).pad
  innerCoins : LooksUniform e fun a => (K a).innerCoins
  innerPads : LooksUniform e fun a => (K a).innerPads

namespace SecureKit
variable (h : SecureKit e K) (hK : Kit.Computed e K)
include h hK

omit h [HasInput α] in
/-- The tree of keys with the output map f. -/
theorem doubling {Y : α → Type} [∀ a, Coded (Y a)] (f : ∀ a, V (n a) → Y a)
    (hf : PTime (ext e fun a => V (n a)) fun p => f p.1 p.2) :
    Program.Computed e fun a => Program.mk (K a).double (f a) :=
  ⟨by have := hK.double; ptime, hf⟩

/-- A punctured key consists of the keys beside a path. They look uniform, with or without the leaf at its end. -/
theorem leafKey : SecureGame e fun a => leafKeyGame ((K a).system (M a)) := by
  have := hK.hn
  have := hK.hu
  have := hK.hw
  have := hK.double
  have beside : SecureGame e fun a (g : Pass.Group (u a) (w a)) =>
      { left := law fun k => ((seeds (K a).double).leaving k (Fin.append g.1 g.2), (K a).frame.leaf k g)
        right := unif _ } :=
    have all := Generator.leaving (e := ext e fun a => Pass.Group (u a) (w a)) (P := fun p => seeds (K p.1).double)
      (z := fun p => Fin.append p.2.1 p.2.2) h.double.weaken (.refl _) ⟨by unfold seeds; ptime, .var⟩ (by ptime)
      (by ptime) (by ptime) (by ptime)
    ⟨all.restrict⟩
  refine .via (fun a g => law fun y : _ × V (n a) => ((Path.cut (Fin.append g.1 g.2) y.1 0 : Key _ _ _), y.2)) ?_ ?_
  · exact beside.through (fun _ g => g) (fun _ g y => (Path.cut (Fin.append g.1 g.2) y.1 0, y.2))
      (fun _ _ _ => ⟨trivial, rfl, rfl⟩) (hf := by unfold Path.cut; ptime)
  · exact beside.symm.reduction (fun a => V (n a)) (fun _ g _ => g)
      (fun _ g leaf y => (Path.cut (Fin.append g.1 g.2) y.1 0, leaf))
      (fun a _ _ => ⟨fun _ => trivial,
        (law_prod' _).trans (Law.bind_congr _ fun _ => (law_fst (Ξ := V (n a)) _).symm), law_prod' _⟩)
      (hf := by unfold Path.cut; ptime)

variable (hM : Maker.Computed e M)
include hM

/-- One key gives an output for every gate, through a tree of keys. -/
theorem table {Y : α → Type} [∀ a, Coded (Y a)] [∀ a, Finite (Y a)] [∀ a, Nonempty (Y a)] {out : ∀ a, V (n a) → Y a}
    (safe : LooksUniform e out) (time : PTime (ext e fun a => V (n a)) fun p => out p.1 p.2) (hY : Coins e Y) :
    LooksUniform e fun a k (j : V (w a)) => (Program.mk (K a).double (out a)).value k j :=
  have := hK.hn
  Generator.leaves (P := fun a => ⟨_, _⟩) h.double safe (doubling hK _ time) hK.hw (by ptime) hY hM.addresses

omit h [HasInput α] in
theorem ptime_pads : PTime (ext e fun a => V (n a)) fun p => (K p.1).pads (w := w p.1) p.2 := by
  have := Listed.cube hK.hw hM.addresses
  exact .lam (by ptime) (by ptime [hK.toComputed.pads])

/-- The pads of a key are some of the leaves of a tree. -/
theorem pads : LooksUniform e fun a => (K a).pads (w := w a) := by
  have := hK.hn
  have := hK.hw
  have := Listed.cube hK.hw hM.addresses
  exact Generator.image (Generator.leaves (P := fun a => ⟨_, _⟩) (d := fun a => w a + 3) h.double h.label
    (doubling hK _ hK.label) (by ptime) (by ptime) (by ptime)
    ((hM.addresses.mul (.const (2 ^ 3))).of_le fun _ => (pow_add ..).le))
    (fun a y (q : Row (V (w a)) × F2) => y (Fin.cons q.2 (Fin.cons q.1.2.1 (Fin.cons q.1.2.2 q.1.1))))
    fun _ => law_restrict fun q q' eq => by
      simp only [Fin.cons_inj] at eq
      exact Prod.ext (Prod.ext eq.2.2.2 (Prod.ext eq.2.1 eq.2.2.1)) eq.1

/-- A seed is expanded into the keys of the children, the coins of the obfuscator and the coins of its garbling. -/
theorem expanded : LooksUniform e fun a k => expand (w := w a) (K a).toGenerators ((K a).seed k) := by
  have := hK.hn
  have := hK.hw
  have := Listed.cube hK.hw hM.addresses
  have := ptime_pads hK hM
  have := hK.toComputed.gates
  have := hK.toComputed.coins
  have coins : LooksUniform e fun a => (K a).coins (w := w a) := h.table hK hM h.coin hK.coin (.const F2)
  have gates : LooksUniform e fun a => (K a).toGenerators.gates (w := w a) := h.table hK hM h.gate hK.gate (by ptime)
  have two := LooksUniform.pi (e := e) (ι := fun _ => F2) (fun a _ => (K a).pads (w := w a)) (h.pads hK hM).weaken
  have four := LooksUniform.pi (e := e) (ι := fun _ => F2)
    (fun a _ (k : F2 → V (n a)) v => (K a).pads (w := w a) (k v)) two.weaken
  have garbling := Generator.beside gates four (hG := .lam (by ptime) (by ptime))
  have all := Generator.beside (G := fun a (τ : Kids (n a)) => τ) (.refl _)
    (Generator.beside coins garbling (hG := .lam (by ptime) (by ptime)))
  exact Generator.derive h.seed (fun a => expand (w := w a) (K a).toGenerators) all
    (.pair (by ptime) (.pair (.lam (by ptime) (by ptime)) (.pair (.lam (by ptime) (by ptime)) (by ptime))))

/-- The garbled obfuscator can be simulated from the program that it outputs. First its coins become uniform. -/
theorem outer (serves : ∀ a, (K a).Serves (M a)) : SecureGame e fun a => outerGame ((K a).system (M a)) := by
  choose f hf eq using fun a => (serves a).net
  have := hK.hn
  have := hK.hw
  have := hM.hb
  have := hK.place
  have := hK.normal
  have all := Listed.cube hK.hw hM.addresses
  have := ptime_garble (pad := fun a => (K a).pads) hM.net hK.hn all (.fin hM.hb) hK.toComputed.pads
  obtain ⟨_, _, -⟩ := hK.pSpace_short
  have cutUp : PTime (ext e fun a => Garbled (n a) (V (w a)) (Fin (b a))) fun p => pieces (M p.1).net p.2 := by
    have out : PTime e fun a => (M a).net.out := .lam (.fin hM.hb) hM.net.out
    have := PTime.extend (e := ext e fun a => Garbled (n a) (V (w a)) (Fin (b a))) (c := fun p => (M p.1).net.out)
      (f := fun p => p.2.2) (g := fun _ => 0) out.weaken (fun p => (hf p.1).injective) (by ptime) (by ptime)
    have := this.unlam
    unfold pieces
    ptime
  have simulated := secure_garblingGame hf (h.pads hK hM) hM.net hK.hn all (.fin hM.hb) (ptime_pads hK hM)
  refine .via (fun a (l, s, k) => law fun coins =>
    pieces (M a).net (garbling (K a).toGenerators (M a).net (K a).place ((K a).frame.normal l s k) coins)) ?_ ?_
  · refine (SecureGame.single (h.expanded hK hM)).through (fun _ _ => ()) (fun a (l, s, k) coins =>
        pieces (M a).net (garbling (K a).toGenerators (M a).net (K a).place ((K a).frame.normal l s k) coins))
      (fun a (l, s, k) _ => ⟨trivial, ?_, rfl⟩) (hf := by unfold garbling Pass.source; ptime)
    dsimp only [outerGame]
    rw [law_map]
    exact law_congr (piece_wiring (K a).toGenerators (M a).net (hf a).injective (K a).place ((K a).frame.normal l s k))
  · refine simulated.reduction (fun a => Kids (n a) × (V (w a) → F2))
      (fun a (l, s, k) (kids, ρ) => (Pass.source (K a).place ((K a).frame.normal l s k kids) ρ, 0, 0))
      (fun a _ _ => pieces (M a).net)
      (fun a (l, s, k) _ => ⟨fun _ => trivial, (law_equiv (Equiv.prodAssoc ..) _).symm.trans (law_prod _),
        (law_prod _).trans (Law.bind_congr _ fun ξ => law_congr fun q => ?_)⟩) (by unfold Pass.source; ptime)
    exact (sim_eq (hf a) ..).trans (by dsimp only [Kit.system]; rw [← eq]; rfl)

omit hM in
/-- Both inner garblings can be simulated from their common value. -/
theorem inner (fits : ∀ a, (K a).Fits) : SecureGame e fun a => innerGame ((K a).system (M a)) := by
  classical
  choose f hf eq using fits
  obtain ⟨_, _, -⟩ := hK.pSpace_hid
  obtain ⟨_, _, -⟩ := hK.pSpace_wiring.prod hK.pSpace_piece
  have simulated := secure_garblingGame hf h.innerPads hK.net hK.hn hK.gates hK.pSpace_piece.idx hK.innerPads
  refine .via (fun a (x, _, p, act) => (garblingGame (K a).innerPads (K a).net (f a) (bits x, bits p, act)).right) ?_ ?_
  · exact simulated.special (fun _ (x, _, p, act) => (bits x, bits p, act)) fun _ _ _ => ⟨trivial, rfl, rfl⟩
  · refine simulated.symm.special (fun _ (_, x', p, act) => (bits x', bits p, act))
      fun a (x, x', p, act) same => ⟨trivial, ?_, rfl⟩
    dsimp only [garblingGame]
    rw [eq, eq, show Pass.choose (K a).toBase.piece x p = Pass.choose (K a).toBase.piece x' p from same]

/-- The components of the encoding are secure if the generators and the obfuscator are. -/
theorem components (fits : ∀ a, (K a).Fits) (serves : ∀ a, (K a).Serves (M a))
    (hides : SecureGame e fun a => obfuscatorGame ((K a).system (M a))) : Components e fun a => (K a).system (M a) := by
  have := hK.hn
  have := hK.hu
  have := hK.hw
  have := hK.hσ
  have := hM.hb
  have := hK.gates
  have := Listed.cube hK.hw hM.addresses
  refine ⟨toParts hK, hK.system hM, hK.tree, by ptime, hK.pSpace_key.bounded, hK.pSpace_piece.pAdd,
    hK.pSpace_data.pAdd.zero.snd, ⟨by ptime, by ptime, by ptime, by ptime, by ptime⟩, hK.whole, ?punc, hM.obf, ?pieces,
    ?sim, hides, h.leafKey hK, h.inner hK fits, h.outer hK hM serves, h.lab, h.pad, h.innerCoins,
    h.table hK hM h.block hK.block (by ptime)⟩
  · have := (doubling hK (fun _ k => k) .var).leaving (d := fun a => u a + w a) (by ptime) (by ptime)
    show PTime _ fun p : Σ a, Pass.Group (u a) (w a) × V (n a) => (Path.cut (Fin.append p.2.1.1 p.2.1.2)
      ((Program.mk (K p.1).double fun k => k).leaving p.2.2 (Fin.append p.2.1.1 p.2.1.2)) 0 : Key _ _ _)
    unfold Path.cut
    ptime
  · have := hK.piece
    have := ptime_wiring hM.net hK.hw (.fin hM.hb)
    show PTime _ fun (p : Σ a, Seed (n a) (u a) (V (σ a)) (Key (n a) (u a) (w a))) j =>
      (K p.1).toBase.piece p.2 j (wiring (M p.1).net j)
    ptime
  · have := hK.toComputed.pads
    obtain ⟨_, _, _, _⟩ := hM.net
    show PTime _ fun p : Σ a, ((V (w a) → Label (n a)) × (Row (V (w a)) → Label (n a))) × V (b a) =>
      (K p.1).sim (M p.1).net p.2.1 p.2.2
    unfold Generators.sim Garble.simulate activePad activeRow
    dsimp only [Pi.zero_apply]
    ptime

end SecureKit
end NoAdvice.PathHiding
