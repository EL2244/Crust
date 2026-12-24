import AnyHardCode.Definitions
import Shared.Complexity.Bits.Strings
import Shared.Complexity.PolyTime.Calculus.Parse
import Shared.Cryptography.Approximate
import Shared.Cryptography.Efficient

/-! # Circuits that read the code of a value

A circuit reads a value of a coded type as the eavesdropper reads a transcript: it is given as many bits of the code as
it likes, with zeros after the end. Polynomial time gives circuits of polynomial size in this sense too, so it preserves
indistinguishability. -/

noncomputable section
namespace AnyHardCode
open Complexity Cryptography

section
variable {X : Type} [Coded X] {m k S S' : ℕ} {ε δ : ℝ} {μ ν : Law X}

/-- The first `m` bits of the code of `x`. -/
def codeBits (m : ℕ) (x : X) : Str m := firstBits m (encode x)

theorem ofFn_firstBits (w : Word) (m : ℕ) (le : w.length ≤ m) :
    (List.ofFn fun i => decide (firstBits m w i = 1)) = w ++ List.replicate (m - w.length) false := by
  refine List.ext_getElem (by simp; omega) fun i _ _ => ?_
  by_cases hi : i < w.length <;> simp [firstBits, List.getElem_append, hi]

theorem resize_codeBits {x : X} (h : codeLength x ≤ m) : resize m k (codeBits m x) = codeBits k x := by
  funext i
  by_cases hi : i.1 < m
  · exact dite_eq_left hi
  · have : (encode x)[i.1]? = none := List.getElem?_eq_none (h.trans (not_lt.1 hi))
    simp [resize_apply, hi, codeBits, firstBits, this]

/-- No circuit of size `S` tells `μ` from `ν` with a gap above `ε`. -/
def Alike (S : ℕ) (ε : ℝ) (μ ν : Law X) : Prop := ∀ m, μ.map (codeBits m) ≈[S, ε] ν.map (codeBits m)

theorem Alike.mono (h : Alike S ε μ ν) (hS : S' ≤ S) (hε : ε ≤ δ) : Alike S' δ μ ν := fun m => (h m).mono hS hε

theorem Alike.bind {Z : Type} (ρ : Law Z) {f g : Z → Law X} (h : ∀ z, Alike S ε (f z) (g z)) :
    Alike S ε (ρ.bind f) (ρ.bind g) := fun m => Indist.bind ρ fun z => h z m

end

/-! ## Polynomial time gives circuits -/

variable {α : Type} {e : α → Tree} {X Y Z W : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)] [∀ a, Coded (Z a)]
  [∀ a, Bits (W a)] [∀ a, Coded (W a)] [∀ a, Coded (Idx (W a))]

/-- A value is recovered from its padded code. -/
theorem _root_.Complexity.PTime.of_codeBits {m : α → ℕ} {x : ∀ a, X a} (h : PTime e fun a => codeBits (m a) (x a))
    (short : ∀ a, codeLength (x a) ≤ m a) : PTime e x := by
  have list {v : ∀ a, Str (m a)} (hv : PTime e v) : PTime e fun a => List.ofFn fun i => decide (v a i = 1) := by
    have hl := hv.listed
    have hm := PTime.of_listed_fin hl
    ptime
  refine (PTree.parse (list h)).fst.congr fun a => ?_
  rw [codeBits, ofFn_firstBits _ _ (short a), encode, Tree.parse_word_append]
  rfl

/-- If `y` is computed in polynomial time from the bit string `w`, then small circuits compute its code from `w`. -/
theorem _root_.Complexity.PTime.exists_circuit_from {T : α → Type} {w : ∀ a, T a → W a} {y : ∀ a, T a → Y a}
    (h : PTime (fun p : Σ a, T a => ext e W ⟨p.1, w p.1 p.2⟩) fun p => y p.1 p.2) (hW : PSpace e W) :
    ∃ s, PBound e s ∧ ∀ a k, ∃ C : W a → Str k, HasCirc C (s a) ∧ ∀ t, C (w a t) = codeBits k (y a t) := by
  let e' (p : Σ a, T a) : Tree := .node (e p.1) (enc (bits (w p.1 p.2)))
  have base : PTree e' fun p => e p.1 := (PTree.self (e := e')).fst
  have hw : PTime e' fun p => w p.1 p.2 :=
    PTime.pull hW.write (fun p : Σ a, T a => (⟨p.1, w p.1 p.2⟩ : Σ a, W a)) (PTree.self (e := e'))
  have hy : PTime e' fun p => y p.1 p.2 := h.pull (fun p => p) (base.node hw)
  obtain ⟨m, hm, short⟩ : ∃ m, PTime e m ∧ ∀ a t, codeLength (y a t) ≤ m a := by
    obtain ⟨b, hb, le⟩ : Bounded e fun a => Idx (W a) → F2 := by
      have := hW.idx
      ptime
    obtain ⟨c, hc⟩ := hy.size
    obtain ⟨m, hm, le'⟩ := ((((PBound.size.add hb).add (.const 1)).add (.const 1)).pow c).exists_ptime
    refine ⟨m, hm, fun a t => (codeLength_eq _).le.trans <| (hc ⟨a, t⟩).trans <| (Nat.pow_le_pow_left ?_ c).trans (le' a)⟩
    have := le a (bits (w a t))
    simp only [e', Tree.size]
    omega
  have out : PTime e' fun p => codeBits (m p.1) (y p.1 p.2) := by
    have hm' : PTime e' fun p => m p.1 := hm.pull _ base
    unfold codeBits firstBits
    ptime
  obtain ⟨s, C, hC, run⟩ := PTime.exists_uGates_on (e := e) (val := fun a t => bits (w a t))
    (f := fun a t => codeBits (m a) (y a t)) out hW.idx (.fin hm)
  refine ⟨s, hC.size.pbound, fun a k => ⟨fun v => resize _ k ((C a).run (bits v)), isProj_resize.comp_circ ?_, fun t => ?_⟩⟩
  · exact hasCirc_iff_gates.2 ⟨(C a).rename id Sigma.fst, fun v => Gates.run_rename ..⟩
  · exact (congrArg _ (run a t)).trans (resize_codeBits (short a t))

/-- From a bit string to a code. -/
theorem _root_.Complexity.PTime.hasCirc_codeBits {f : ∀ a, W a → Y a} (hf : PTime (ext e W) fun p => f p.1 p.2)
    (hW : PSpace e W) : ∃ s, PBound e s ∧ ∀ a k, HasCirc (fun w => codeBits k (f a w)) (s a) :=
  let ⟨s, hs, h⟩ := PTime.exists_circuit_from (w := fun _ w => w) (y := f) hf hW
  ⟨s, hs, fun a k => let ⟨_, hC, eq⟩ := h a k; hC.congr fun w => (eq w).symm⟩

/-- From a code and a bit string to a code. -/
theorem _root_.Complexity.PTime.exists_codeCircuit₂ {f : ∀ a, X a → W a → Y a}
    (hf : PTime (ext (ext e X) fun p => W p.1) fun p => f p.1.1 p.1.2 p.2) (hX : Bounded e X) (hW : PSpace e W) :
    ∃ s m : α → ℕ, PBound e s ∧ (∀ a (x : X a), codeLength x ≤ m a) ∧ ∀ a k, ∃ C : Str (m a) × W a → Str k,
      HasCirc C (s a) ∧ ∀ x w, C (codeBits _ x, w) = codeBits k (f a x w) := by
  obtain ⟨b, hb, le⟩ := hX
  obtain ⟨m, hm, le'⟩ := hb.exists_ptime
  have short (a) (x : X a) : codeLength x ≤ m a := (codeLength_eq x).le.trans ((le a x).trans (le' a))
  let e' (p : Σ a, X a × W a) : Tree := .node (e p.1) (enc (codeBits (m p.1) p.2.1, p.2.2))
  have self := PTree.self (e := e')
  have padded : PTime e' fun p => codeBits (m p.1) p.2.1 := self.snd.fst
  have hx : PTime e' fun p => p.2.1 := padded.of_codeBits fun _ => short _ _
  obtain ⟨s, hs, h⟩ := PTime.exists_circuit_from (e := e) (T := fun a => X a × W a) (W := fun a => Str (m a) × W a)
    (w := fun a t => (codeBits (m a) t.1, t.2)) (y := fun a t => f a t.1 t.2)
    (hf.pull (e' := e') (fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩) ((self.fst.node hx).node self.snd.snd)) ((PSpace.cube hm).prod hW)
  exact ⟨s, m, hs, short, fun a k => let ⟨C, hC, eq⟩ := h a k; ⟨C, hC, fun x w => eq (x, w)⟩⟩

/-- From a code to a code. -/
theorem _root_.Complexity.PTime.exists_codeCircuit {f : ∀ a, X a → Y a} (hf : PTime (ext e X) fun p => f p.1 p.2)
    (hX : Bounded e X) : ∃ s m : α → ℕ, PBound e s ∧ (∀ a (x : X a), codeLength x ≤ m a) ∧
      ∀ a k, ∃ C : Str (m a) → Str k, HasCirc C (s a) ∧ ∀ x, C (codeBits _ x) = codeBits k (f a x) := by
  obtain ⟨s, m, hs, short, h⟩ :=
    PTime.exists_codeCircuit₂ (W := fun _ => F2) (f := fun a x _ => f a x) hf.weaken hX (.const F2)
  refine ⟨s, m, hs, short, fun a k => ?_⟩
  obtain ⟨C, hC, eq⟩ := h a k
  exact ⟨fun v => C (v, 0), hC.comp_proj (IsProj.id.prodMk (.const 0)), fun x => eq x 0⟩

/-! ## Polynomial time preserves indistinguishability -/

theorem _root_.Complexity.PTime.alike {f : ∀ a, X a → Y a} (hf : PTime (ext e X) fun p => f p.1 p.2) (hX : Bounded e X) :
    ∃ s, PBound e s ∧ ∀ a {S ε μ ν}, Alike (S + s a) ε μ ν → Alike S ε (μ.map (f a)) (ν.map (f a)) := by
  obtain ⟨s, m, hs, -, h⟩ := PTime.exists_codeCircuit (f := f) hf hX
  refine ⟨s, hs, fun a S ε μ ν alike k => ?_⟩
  obtain ⟨C, hC, eq⟩ := h a k
  simpa only [Law.map_map, eq] using (alike (m a)).map hC le_rfl

/-- The map may take advice of polynomial length. -/
theorem _root_.Complexity.PTime.alike_advice {f : ∀ a, Z a → X a → Y a}
    (hf : PTime (ext (ext e Z) fun p => X p.1) fun p => f p.1.1 p.1.2 p.2) (hZ : Bounded e Z) (hX : Bounded e X) :
    ∃ s, PBound e s ∧ ∀ a z {S ε μ ν}, Alike (S + s a) ε μ ν → Alike S ε (μ.map (f a z)) (ν.map (f a z)) := by
  obtain ⟨s, hs, h⟩ := PTime.alike (e := ext e Z) (f := fun p => f p.1 p.2) hf (hX.pull _ ptree_ext)
  obtain ⟨b, hb, le⟩ := hs.exists_forall_le hZ
  exact ⟨b, hb, fun a z S ε μ ν alike => h ⟨a, z⟩ (alike.mono (Nat.add_le_add_left (le ⟨a, z⟩) S) le_rfl)⟩

/-- A polynomial-time property, with advice, that is constant under each of two indistinguishable laws is the same under
both. -/
theorem _root_.Complexity.PDec.iff_of_alike {p : ∀ a, Z a → X a → Prop}
    (hp : PDec (ext (ext e Z) fun q => X q.1) fun q => p q.1.1 q.1.2 q.2) (hZ : Bounded e Z) (hX : Bounded e X) :
    ∃ s, PBound e s ∧ ∀ a z {ε μ ν} {P Q : Prop}, Alike (s a) ε μ ν → ε < 1 →
      (∀ x ∈ μ.support, p a z x ↔ P) → (∀ x ∈ ν.support, p a z x ↔ Q) → (P ↔ Q) := by
  classical
  obtain ⟨s, hs, h⟩ := PTime.alike_advice (Y := fun _ => Bool) (f := fun a z x => decide (p a z x)) (.decide hp) hZ hX
  refine ⟨s, hs, fun a z ε μ ν P Q alike hε hP hQ => ?_⟩
  have gap := h a z (S := 0) (alike.mono (Nat.zero_add _).le le_rfl) 1 (fun v => v 0) (IsProj.apply 0).hasCirc
  have first (b : Bool) : codeBits 1 b 0 = 1 ↔ b = true := by
    cases b
    · exact iff_of_false (by decide : (0 : F2) ≠ 1) Bool.false_ne_true
    · exact iff_of_true rfl rfl
  have value {μ : Law (X a)} {P : Prop} (hP : ∀ x ∈ μ.support, p a z x ↔ P) : μ.pr (p a z) = if P then 1 else 0 :=
    (μ.ex_congr_support fun x hx => by simp only [hP x hx]).trans (μ.ex_const _)
  simp only [Law.pr_map, first, decide_eq_true_eq] at gap
  rw [value hP, value hQ] at gap
  by_cases yes : P <;> by_cases yes' : Q <;> simp [yes, yes'] at gap ⊢ <;> linarith

end AnyHardCode
