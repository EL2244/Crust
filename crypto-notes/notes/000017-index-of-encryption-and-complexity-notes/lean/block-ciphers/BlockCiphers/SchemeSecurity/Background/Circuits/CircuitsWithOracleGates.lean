/-! Circuits (`Circ`) are straight-line programs built from NAND gates, constants and oracle gates; each gate costs
1, while wiring and fan-out are free. A circuit is plain when its oracle returns no bits. The predicates `Comp` and
`PComp` bound the size needed to compute a function, and sizes add under composition. -/

namespace SizeModel

/-- An oracle maps queries in Q to answers in A. -/
abbrev Oracle (Q A : Type) := Q → A

end SizeModel

namespace SizeModel.Code
open Classical

abbrev Bits (I : Type) := I → Bool
/-- An oracle taking bit strings indexed by Qb to bit strings indexed by Ab. -/
abbrev Orc (Qb Ab : Type) := Oracle (Bits Qb) (Bits Ab)

/-- Circuits whose input wires are indexed by I and whose output wires are indexed by O. -/
inductive Circ (Qb Ab O : Type) : Type → Type 1 where
  | out {I : Type} : (O → I) → Circ Qb Ab O I
  | nand {I : Type} : I → I → Circ Qb Ab O (Option I) → Circ Qb Ab O I
  | const {I : Type} : Bool → Circ Qb Ab O (Option I) → Circ Qb Ab O I
  | orc {I : Type} : (Qb → I) → Circ Qb Ab O (I ⊕ Ab) → Circ Qb Ab O I

/-- Oracle-free circuits: the answer of an oracle gate has no bits. -/
abbrev Plain (O I : Type) := Circ Empty Empty O I
def noOrc : Orc Empty Empty := fun _ e => e.elim

def ext {I : Type} (x : Bits I) (v : Bool) : Bits (Option I)
  | none => v
  | some i => x i

namespace Circ
variable {Qb Ab O P : Type}

def eval (H : Orc Qb Ab) : {I : Type} → Circ Qb Ab O I → Bits I → Bits O
  | _, out f, x => fun o => x (f o)
  | _, nand a b k, x => eval H k (ext x (!(x a && x b)))
  | _, const v k, x => eval H k (ext x v)
  | _, orc q k, x => eval H k (Sum.elim x (H (fun j => x (q j))))

def size : {I : Type} → Circ Qb Ab O I → Nat
  | _, out _ => 0
  | _, nand _ _ k => size k + 1
  | _, const _ k => size k + 1
  | _, orc _ k => size k + 1

/-- How many oracle gates the circuit contains. -/
def nq : {I : Type} → Circ Qb Ab O I → Nat
  | _, out _ => 0
  | _, nand _ _ k => nq k
  | _, const _ k => nq k
  | _, orc _ k => nq k + 1

def rename : {I J : Type} → (I → J) → Circ Qb Ab O I → Circ Qb Ab O J
  | _, _, ρ, out f => out (fun o => ρ (f o))
  | _, _, ρ, nand a b k => nand (ρ a) (ρ b) (rename (Option.map ρ) k)
  | _, _, ρ, const v k => const v (rename (Option.map ρ) k)
  | _, _, ρ, orc q k => orc (fun j => ρ (q j)) (rename (Sum.map ρ id) k)

theorem rename_spec (H : Orc Qb Ab) {I : Type} (C : Circ Qb Ab O I) :
    ∀ {J : Type} (ρ : I → J), (C.rename ρ).size = C.size ∧ (C.rename ρ).nq = C.nq ∧
      ∀ x, (C.rename ρ).eval H x = C.eval H (fun i => x (ρ i)) := by
  induction C with
  | out f => intro J ρ; exact ⟨rfl, rfl, fun _ => rfl⟩
  | nand a b k ih =>
    intro J ρ
    obtain ⟨h1, h2, h3⟩ := ih (Option.map ρ)
    refine ⟨by simp [rename, size, h1], by simp [rename, nq, h2], fun x => ?_⟩
    simp only [rename, eval, h3]; congr 1; funext i; cases i <;> rfl
  | const v k ih =>
    intro J ρ
    obtain ⟨h1, h2, h3⟩ := ih (Option.map ρ)
    refine ⟨by simp [rename, size, h1], by simp [rename, nq, h2], fun x => ?_⟩
    simp only [rename, eval, h3]; congr 1; funext i; cases i <;> rfl
  | orc q k ih =>
    intro J ρ
    obtain ⟨h1, h2, h3⟩ := ih (Sum.map ρ id)
    refine ⟨by simp [rename, size, h1], by simp [rename, nq, h2], fun x => ?_⟩
    simp only [rename, eval, h3]; congr 1; funext i; cases i <;> rfl

/-- Sequential composition: first a circuit C, then D, which reads the earlier wires (via ρ) together with
the outputs of C. -/
def seq {J : Type} (D : Circ Qb Ab P (J ⊕ O)) : {I : Type} → Circ Qb Ab O I → (J → I) → Circ Qb Ab P I
  | _, out f, ρ => D.rename (Sum.elim ρ f)
  | _, nand a b k, ρ => nand a b (seq D k (fun j => some (ρ j)))
  | _, const v k, ρ => const v (seq D k (fun j => some (ρ j)))
  | _, orc q k, ρ => orc q (seq D k (fun j => Sum.inl (ρ j)))

theorem seq_spec (H : Orc Qb Ab) {J : Type} (D : Circ Qb Ab P (J ⊕ O)) {I : Type} (C : Circ Qb Ab O I) :
    ∀ ρ : J → I, (seq D C ρ).size = C.size + D.size ∧ (seq D C ρ).nq = C.nq + D.nq ∧
      ∀ x, (seq D C ρ).eval H x = D.eval H (Sum.elim (fun j => x (ρ j)) (C.eval H x)) := by
  induction C with
  | out f =>
    intro ρ
    obtain ⟨h1, h2, h3⟩ := rename_spec H D (Sum.elim ρ f)
    refine ⟨by simp [seq, size, h1], by simp [seq, nq, h2], fun x => ?_⟩
    simp only [seq, h3, eval]; congr 1; funext i; cases i <;> rfl
  | nand a b k ih =>
    intro ρ
    obtain ⟨h1, h2, h3⟩ := ih (fun j => some (ρ j))
    exact ⟨by simp only [seq, size, h1]; omega, by simp only [seq, nq, h2], fun x => h3 _⟩
  | const v k ih =>
    intro ρ
    obtain ⟨h1, h2, h3⟩ := ih (fun j => some (ρ j))
    exact ⟨by simp only [seq, size, h1]; omega, by simp only [seq, nq, h2], fun x => h3 _⟩
  | orc q k ih =>
    intro ρ
    obtain ⟨h1, h2, h3⟩ := ih (fun j => Sum.inl (ρ j))
    exact ⟨by simp only [seq, size, h1]; omega, by simp only [seq, nq, h2]; omega, fun x => h3 _⟩

end Circ

/-- A single circuit with at most s gates, of which at most n are oracle gates, computes F for all oracles. -/
def Comp {Qb Ab O I : Type} (s n : Nat) (F : Orc Qb Ab → Bits I → Bits O) : Prop :=
  ∃ C : Circ Qb Ab O I, C.size ≤ s ∧ C.nq ≤ n ∧ ∀ H x, C.eval H x = F H x

/-- Some plain circuit of at most s gates computes f. -/
def PComp {O I : Type} (s : Nat) (f : Bits I → Bits O) : Prop :=
  ∃ C : Plain O I, C.size ≤ s ∧ ∀ x, C.eval noOrc x = f x

namespace Comp
variable {Qb Ab O P I J : Type} {s s' n n' : Nat}

theorem mono {F G : Orc Qb Ab → Bits I → Bits O} (h : Comp s n F) (hs : s ≤ s') (hn : n ≤ n')
    (e : ∀ H x, F H x = G H x) : Comp s' n' G := by
  obtain ⟨C, h1, h2, h3⟩ := h
  exact ⟨C, by omega, by omega, fun H x => (h3 H x).trans (e H x)⟩

theorem wires (f : O → I) : Comp (Qb := Qb) (Ab := Ab) 0 0 (fun _ x o => x (f o)) :=
  ⟨.out f, Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl⟩

theorem rename {F : Orc Qb Ab → Bits I → Bits O} (h : Comp s n F) (ρ : I → J) :
    Comp s n (fun H x => F H (fun i => x (ρ i))) := by
  obtain ⟨C, h1, h2, h3⟩ := h
  have := fun H => C.rename_spec H ρ
  exact ⟨C.rename ρ, by rw [(this (fun _ _ => false)).1]; exact h1,
    by rw [(this (fun _ _ => false)).2.1]; exact h2, fun H x => by rw [(this H).2.2, h3]⟩

theorem seq {F : Orc Qb Ab → Bits I → Bits O} {G : Orc Qb Ab → Bits (I ⊕ O) → Bits P}
    (h : Comp s n F) (g : Comp s' n' G) :
    Comp (s + s') (n + n') (fun H x => G H (Sum.elim x (F H x))) := by
  obtain ⟨C, h1, h2, h3⟩ := h
  obtain ⟨D, g1, g2, g3⟩ := g
  have := fun H => Circ.seq_spec H D C id
  refine ⟨Circ.seq D C id, ?_, ?_, fun H x => ?_⟩
  · rw [(this (fun _ _ => false)).1]; omega
  · rw [(this (fun _ _ => false)).2.1]; omega
  · rw [(this H).2.2, g3, h3]; rfl

theorem comp {F : Orc Qb Ab → Bits I → Bits O} {G : Orc Qb Ab → Bits O → Bits P}
    (h : Comp s n F) (g : Comp s' n' G) : Comp (s + s') (n + n') (fun H x => G H (F H x)) :=
  (h.seq (g.rename Sum.inr)).mono (Nat.le_refl _) (Nat.le_refl _) (fun _ _ => rfl)

theorem post {F : Orc Qb Ab → Bits I → Bits O} (h : Comp s n F) (g : P → O) :
    Comp s n (fun H x p => F H x (g p)) := h.comp (wires g)

theorem pair {F : Orc Qb Ab → Bits I → Bits O} {G : Orc Qb Ab → Bits I → Bits P}
    (h : Comp s n F) (g : Comp s' n' G) :
    Comp (s + s') (n + n') (fun H x => Sum.elim (F H x) (G H x)) := by
  have := h.seq ((g.rename (Sum.inl : I → I ⊕ O)).seq
    (wires (O := O ⊕ P) (Sum.elim (fun o => Sum.inl (Sum.inr o)) Sum.inr)))
  exact this.mono (by omega) (by omega) (fun H x => by funext o; cases o <;> rfl)

theorem nand (a b : I) : Comp (Qb := Qb) (Ab := Ab) 1 0 (fun _ x (_ : Unit) => !(x a && x b)) :=
  ⟨.nand a b (.out fun _ => none), Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl⟩

/-- Two gates suffice to output any fixed string. -/
theorem consts (v : Bits O) : Comp (Qb := Qb) (Ab := Ab) (I := I) 2 0 (fun _ _ => v) :=
  ⟨.const false (.const true (.out fun o => if v o then none else some none)),
    Nat.le_refl _, Nat.le_refl _, fun _ _ => by
      funext o; simp only [Circ.eval]; cases v o <;> rfl⟩

theorem and (a b : I) : Comp (Qb := Qb) (Ab := Ab) 2 0 (fun _ x (_ : Unit) => x a && x b) :=
  ⟨.nand a b (.nand none none (.out fun _ => none)), Nat.le_refl _, Nat.le_refl _, fun _ x => by
    funext _; simp only [Circ.eval, ext]; cases x a <;> cases x b <;> rfl⟩

theorem or (a b : I) : Comp (Qb := Qb) (Ab := Ab) 3 0 (fun _ x (_ : Unit) => x a || x b) :=
  ⟨.nand a a (.nand (some b) (some b) (.nand none (some none) (.out fun _ => none))),
    Nat.le_refl _, Nat.le_refl _, fun _ x => by
    funext _; simp only [Circ.eval, ext]; cases x a <;> cases x b <;> rfl⟩

theorem mux (c a b : I) :
    Comp (Qb := Qb) (Ab := Ab) 4 0 (fun _ x (_ : Unit) => if x c then x a else x b) :=
  ⟨.nand c c (.nand (some c) (some a) (.nand (some none) (some (some b))
      (.nand none (some none) (.out fun _ => none)))),
    Nat.le_refl _, Nat.le_refl _, fun _ x => by
    funext _; simp only [Circ.eval, ext]; cases x a <;> cases x b <;> cases x c <;> rfl⟩

theorem xnor (a b : I) : Comp (Qb := Qb) (Ab := Ab) 5 0 (fun _ x (_ : Unit) => x a == x b) := by
  have := (nand (Qb := Qb) (Ab := Ab) b b).seq (mux (Sum.inl a) (Sum.inl b) (Sum.inr ()))
  exact this.mono (by omega) (by omega) (fun H x => by
    funext _; by_cases h : x a = true <;> by_cases h' : x b = true <;> simp [h, h'])

/-- **Hardwiring**: fixing part of the input adds two gates. -/
theorem hardwire {F : Orc Qb Ab → Bits (I ⊕ J) → Bits O} (h : Comp s n F) (v : Bits J) :
    Comp (s + 2) n (fun H x => F H (Sum.elim x v)) :=
  ((consts v).seq h).mono (by omega) (by omega) (fun _ _ => rfl)

end Comp

theorem Circ.nq_le_size {Qb Ab O I : Type} (C : Circ Qb Ab O I) : C.nq ≤ C.size := by
  induction C <;> simp only [Circ.nq, Circ.size] <;> omega

theorem pcomp_iff {O I : Type} {s : Nat} {f : Bits I → Bits O} :
    PComp s f ↔ Comp (Qb := Empty) (Ab := Empty) s s (fun _ x => f x) := by
  constructor
  · rintro ⟨C, h1, h2⟩
    refine ⟨C, h1, Nat.le_trans C.nq_le_size h1, fun H x => ?_⟩
    have : H = noOrc := by funext _ e; exact e.elim
    rw [this, h2]
  · rintro ⟨C, h1, _, h3⟩; exact ⟨C, h1, fun x => h3 _ x⟩

theorem Comp.plain {O I : Type} {s n : Nat} {F : Orc Empty Empty → Bits I → Bits O} (h : Comp s n F) :
    PComp s (F noOrc) := by
  obtain ⟨C, h1, _, h3⟩ := h; exact ⟨C, h1, h3 _⟩

end SizeModel.Code
