import Shared.Cryptography.PublicKey.Programs

/-!
# Hybrid arguments about obfuscated functions

`O.ofFunction f` is the obfuscation of a smallest circuit for `f`, so it depends only on the function. A proof first
replaces the circuit that the scheme really obfuscates by this one. From then on, a step that keeps the function is an
equality, and a step that changes the key inside the program is `Indistinguishable.obfuscate`.
-/

noncomputable section
namespace Cryptography
open Complexity Filter Shared

section
variable {X Y P : Type} [Bits X] [Bits Y] {s t S : ℕ} {ε δ : ℝ}

theorem Implements.hasCirc {C : Netlist (Idx X) (Idx Y)} {f : X → Y} (h : Implements C f) : HasCirc f C.1 :=
  hasCirc_iff_gates.2 ⟨C.2, h⟩

theorem exists_smallest (f : X → Y) :
    ∃ C : Netlist (Idx X) (Idx Y), ∀ s, HasCirc f s → C.1 ≤ s ∧ Implements C f := by
  classical
  by_cases h : ∃ s, HasCirc f s
  · obtain ⟨C, run⟩ := hasCirc_iff_gates.1 (Nat.find_spec h)
    exact ⟨⟨_, C⟩, fun s hs => ⟨Nat.find_min' h hs, run⟩⟩
  · exact ⟨⟨0, nofun, nofun, nofun, fun _ => .inr (.inl 0)⟩, fun s hs => absurd ⟨s, hs⟩ h⟩

namespace ProgramObfuscator
variable (O : ProgramObfuscator X Y P)

/-- The obfuscation of a smallest circuit for `f`. -/
def ofFunction (f : X → Y) : Law P := O.obf (exists_smallest f).choose

/-- A circuit of size `t` can wire its input `h` into any program of size `s`, and obfuscate the result. -/
def HasCost [Bits P] (s t : ℕ) : Prop :=
  ∀ {H : Type} [Bits H] (G : H → X → Y), HasCirc (Function.uncurry G) s →
    ∃ C : H → Netlist (Idx X) (Idx Y), (∀ h, (C h).1 ≤ s ∧ Implements (C h) (G h)) ∧
      HasRandomCirc (fun h => O.obf (C h)) t

variable {O}

theorem Correct.ofFunction (h : O.Correct s δ) {f : X → Y} (hf : HasCirc f s) :
    ((O.ofFunction f).pr fun p => O.eval p ≠ f) ≤ δ :=
  let ⟨le, eq⟩ := (exists_smallest f).choose_spec s hf
  h _ f le eq

variable [Bits P]

/-- The obfuscation of a circuit looks like that of its function. -/
theorem Hides.ofFunction (h : O.Hides s S δ) {C} {f : X → Y} (le : C.1 ≤ s) (eq : Implements C f) :
    O.obf C ≈[S, δ] O.ofFunction f :=
  let ⟨le', eq'⟩ := (exists_smallest f).choose_spec s (eq.hasCirc.mono le)
  h C _ f le le' eq eq'

/-- Indistinguishable keys stay so beside the obfuscation of a program that contains them. -/
theorem Hides.replace (hides : O.Hides s S δ) (cost : O.HasCost s t) {H : Type} [Bits H] {G : H → X → Y}
    (hG : HasCirc (Function.uncurry G) s) {μ ν : Law H} (h : μ ≈[S + t, ε] ν) :
    (μ.bind fun h => (O.ofFunction (G h)).map (h, ·)) ≈[S, δ + ε + δ] ν.bind fun h => (O.ofFunction (G h)).map (h, ·) := by
  obtain ⟨C, hC, r, le, g, circ, eq⟩ := cost G hG
  have switch (π : Law H) : (π.bind fun h => (O.obf (C h)).map (h, ·)) ≈[S, δ]
      π.bind fun h => (O.ofFunction (G h)).map (h, ·) :=
    .bind π fun h => (hides.ofFunction (hC h).1 (hC h).2).map_proj (by fun_prop)
  have sample : HasRandomCirc (fun h => (O.obf (C h)).map (h, ·)) t :=
    ⟨r, le, fun p => (p.1, g p), ((IsProj.id.fst.hasCirc (s := 0)).prodMk circ).mono (by omega),
      fun h => congrArg (Law.map · (h, ·)) (eq h)⟩
  exact ((switch μ).symm.trans (h.bind_random sample le_rfl)).trans (switch ν)

end ProgramObfuscator
end

variable {X Y P : ℕ → Type} [∀ n, Bits (X n)] [∀ n, Coded (X n)] [∀ n, Coded (Idx (X n))] [∀ n, Bits (Y n)]
  [∀ n, Coded (Y n)] [∀ n, Coded (Idx (Y n))] [∀ n, Bits (P n)] [∀ n, Coded (P n)] [∀ n, Coded (Idx (P n))]
  {O : ∀ n, ProgramObfuscator (X n) (Y n) (P n)} {s : ℕ → ℕ}

/-- The circuit that a scheme obfuscates: given `k`, an algorithm writes a circuit of polynomial size for `F n k`. -/
theorem Efficient.exists_netlist {K : ℕ → Type} [∀ n, Coded (K n)] {F : ∀ n, K n → X n → Y n}
    (h : Efficient fun n => Function.uncurry (F n)) (hK : Bounded enc K := by ptime) (hX : PSpace enc X := by ptime)
    (hY : PSpace enc Y := by ptime) :
    ∃ (s : ℕ → ℕ) (C : ∀ n, K n → Netlist (Idx (X n)) (Idx (Y n))), PolyBounded s ∧ Efficient C ∧
      ∀ n k, (C n k).1 ≤ s n ∧ Implements (C n k) (F n k) := by
  obtain ⟨C, hC, eq⟩ := exists_netlist_of_ptime (e := ext enc K) (f := fun p => F p.1 p.2) (by ptime [h.call₂])
    (hX.pull _ ptree_ext) (hY.pull _ ptree_ext)
  obtain ⟨s, hs, le⟩ := (PTime.pbound (n := fun p => (C p).1) (PTree.fst hC)).exists_forall_le hK
  exact ⟨s, fun n k => C ⟨n, k⟩, polyBounded_of_pbound hs, efficient_iff.2 hC, fun n k => ⟨le ⟨n, k⟩, eq ⟨n, k⟩⟩⟩

/-- The same circuit, padded to any large enough square shape. It reads only the start of its input. -/
theorem Efficient.exists_square {K : ℕ → Type} [∀ n, Coded (K n)] {F : ∀ n, K n → X n → Y n}
    (h : Efficient fun n => Function.uncurry (F n)) (hK : Bounded enc K := by ptime) (hX : PSpace enc X := by ptime)
    (hY : PSpace enc Y := by ptime) :
    ∃ s, PolyBounded s ∧ ∀ N : ℕ → ℕ, PTime enc N → (∀ n, s n ≤ N n) →
      ∃ C : ∀ n, K n → Gates (Fin (N n)) (Fin (N n)) (N n), Efficient C ∧
        ∀ n k z (x : X n), Padding.read z = bits x → (C n k).run z = Padding.write (N n) (bits (F n k x)) := by
  obtain ⟨s, C, hs, hC, eq⟩ := h.exists_netlist hK hX hY
  rw [efficient_iff] at hC
  refine ⟨s, hs, fun N hN le => ⟨fun n k => Padding.circuit (N n) (C n k).2, efficient_iff.2 ?_, fun n k z x same => ?_⟩⟩
  · exact Padding.ptime_circuit (hX.idx.pull _ ptree_ext) (hY.idx.pull _ ptree_ext) (PTree.fst hC) hN.weaken (PTree.snd hC)
  · rw [Padding.run_circuit ((eq n k).1.trans (le n)), same]
    exact congrArg _ ((eq n k).2 x)

theorem ProgramObfuscator.IsEfficient.hasCost (h : ProgramObfuscator.IsEfficient O) (hs : PolyBounded s)
    (hX : PSpace enc X := by ptime) (hY : PSpace enc Y := by ptime) (hP : PSpace enc P := by ptime) :
    ∃ t, PolyBounded t ∧ ∀ n, (O n).HasCost (s n) (t n) := by
  -- The size `s n` and the shape of the circuit are advice, and its constants are the input.
  obtain ⟨e, hn, size, short⟩ : ∃ e : ℕ → Tree, (PTime e fun n => n) ∧ PTime e s ∧ PBound enc fun n => (e n).size :=
    ⟨fun n => .node (enc n) (enc (s n)), PTree.self.fst, PTree.self.snd,
      (PBound.size.add (pbound_of_polyBounded hs).size_enc_nat).add (.const 1)⟩
  have idxX : Listed e fun n => Idx (X n) := hX.idx.pull id hn
  have idxY : Listed e fun n => Idx (Y n) := hY.idx.pull id hn
  have space : PSpace e P := hP.pull id hn
  have shapes := Padding.bounded_gates idxX.bounded idxY size
  obtain ⟨r, g, hr, hg, eq⟩ := PSample.common (e := e) (Z := fun n _ => P n)
    (X := fun n => Gates (Idx (X n)) (Idx (Y n)) (s n) × Constants (Idx (Y n)) (s n))
    (f := fun n p => (O n).obf ⟨s n, withConstants p.1 p.2⟩)
    (h.obf.call hn.weaken (PTree.node size.weaken
      (ptime_withConstants (idxY.pull _ ptree_ext) size.weaken PTime.var.fst PTime.var.snd)))
    (shapes.prod (by ptime))
  obtain ⟨u, hu, circ⟩ := PTime.hasCirc (e := ext e fun n => Gates (Idx (X n)) (Idx (Y n)) (s n))
    (f := fun q (p : Constants (Idx (Y q.1)) (s q.1) × Str (r q.1)) => g q.1 (q.2, p.1) p.2) (by ptime) (by ptime)
    (space.pull _ ptree_ext)
  obtain ⟨t, ht, le⟩ := hu.exists_forall_le shapes
  refine ⟨fun n => r n + t n, polyBounded_of_pbound ((hr.pbound.add ht).pull_of_size id short), fun n H _ G hG => ?_⟩
  obtain ⟨C, run⟩ := hasCirc_iff_gates.1 hG
  obtain ⟨c, proj, same⟩ := exists_constants (H := H) (ι := Idx (X n)) C
  refine ⟨fun h => ⟨s n, hardwire C (bits h)⟩, fun h => ⟨le_rfl, implements_hardwire run h⟩, r n, Nat.le_add_right ..,
    _, ((circ ⟨n, hardwire C 0⟩).comp_proj ((proj.comp IsProj.id.fst).prodMk IsProj.id.snd)).mono
      ((le _).trans (Nat.le_add_left ..)), fun h => ?_⟩
  exact (congrArg (fun C => (O n).obf ⟨s n, C⟩) (same h)).trans (eq n (hardwire C 0, c h))

/-- **Changing the key inside an obfuscated program.** If `h` drawn from `μ` looks like `h` drawn from `ν`, then it still
does beside the obfuscation of `G h`. -/
theorem Indistinguishable.obfuscate {L : Level} [L.IsStandard] {H : ℕ → Type} [∀ n, Bits (H n)] {μ ν : ∀ n, Law (H n)}
    (h : Indistinguishable μ ν L) (efficient : ProgramObfuscator.IsEfficient O) (hides : L fun n => (O n).Hides (s n))
    (hs : PolyBounded s) {G : ∀ n, H n → X n → Y n} (hG : ∀ n, HasCirc (Function.uncurry (G n)) (s n))
    (hX : PSpace enc X := by ptime) (hY : PSpace enc Y := by ptime) (hP : PSpace enc P := by ptime) :
    Indistinguishable (fun n => (μ n).bind fun h => ((O n).ofFunction (G n h)).map (h, ·))
      (fun n => (ν n).bind fun h => ((O n).ofFunction (G n h)).map (h, ·)) L := by
  obtain ⟨t, ht, cost⟩ := efficient.hasCost hs hX hY hP
  refine Level.of_reduces (Level.and hides h (by monotonic) (by monotonic)) <|
    .linear (by monotonic) (by monotonic) (.const 1) ht (.const 3) <| .of_forall fun n S ε _ ⟨hides, h⟩ => ?_
  rw [one_mul] at hides h
  exact ((hides.mono (Nat.le_add_right ..) le_rfl).replace (cost n) (hG n) h).mono le_rfl (by push_cast; linarith)

end Cryptography
