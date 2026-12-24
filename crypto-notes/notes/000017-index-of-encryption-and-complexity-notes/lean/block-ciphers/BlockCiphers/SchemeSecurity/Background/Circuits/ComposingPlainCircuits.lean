import BlockCiphers.SchemeSecurity.Background.Circuits.CircuitsWithOracleGates

/-! The circuit-size predicate `PComp` is monotone and closed under wiring, renaming of inputs and sequential
composition, with additive size. If each input of a single-output circuit of size S is computed by s gates, then the
composition needs at most S(2s+1)+s gates, however many inputs there are (`cells`). -/

namespace SizeModel.KeyShrink
open Classical SizeModel.Code

theorem pseq {I O P : Type} {s s' : Nat} {f : Bits I → Bits O} {g : Bits (I ⊕ O) → Bits P}
    (h : PComp s f) (k : PComp s' g) : PComp (s + s') (fun x => g (Sum.elim x (f x))) :=
  Comp.plain (Comp.seq (pcomp_iff.1 h) (pcomp_iff.1 k))

theorem pren {I J O : Type} {s : Nat} {f : Bits I → Bits O} (h : PComp s f) (ρ : I → J) :
    PComp s (fun x => f (fun i => x (ρ i))) := Comp.plain ((pcomp_iff.1 h).rename ρ)

theorem pmono {I O : Type} {s s' : Nat} {f g : Bits I → Bits O} (h : PComp s f) (hs : s ≤ s')
    (e : ∀ x, f x = g x) : PComp s' g :=
  let ⟨C, a, b⟩ := h; ⟨C, by omega, fun x => (b x).trans (e x)⟩

theorem pwire {I O : Type} (s : Nat) (f : O → I) : PComp s (fun (x : Bits I) o => x (f o)) :=
  ⟨.out f, Nat.zero_le _, fun _ => rfl⟩

/-- A circuit with one output, each of whose input wires is computed by s gates. The cost counts only the
wires actually read, independently of the number of input wires. -/
theorem cells_circ (s : Nat) {I : Type} (C : Plain Unit I) : ∀ {J : Type} (w : Bits J → Bits I),
    (∀ i, PComp s (fun x (_ : Unit) => w x i)) →
    PComp (C.size * (2 * s + 1) + s) (fun x => C.eval noOrc (w x)) := by
  induction C with
  | out f => intro J w h; exact pmono (h (f ())) (by omega) fun x => rfl
  | nand a b k ih =>
    intro J w h
    have v : PComp (s + s + 1) (fun x (_ : Unit) => !(w x a && w x b)) :=
      pmono (Comp.plain (((pcomp_iff.1 (h a)).pair (pcomp_iff.1 (h b))).comp
        (Comp.nand (Sum.inl ()) (Sum.inr ())))) (Nat.le_refl _) fun _ => rfl
    have r := ih (J := J ⊕ Unit) (fun z => ext (w fun j => z (.inl j)) (z (.inr ()))) fun i => by
      cases i with
      | none => exact pmono (pwire s fun _ : Unit => (Sum.inr () : J ⊕ Unit)) (Nat.le_refl _) fun _ => rfl
      | some i => exact pren (h i) Sum.inl
    exact pmono (pseq v r) (by simp only [Circ.size, Nat.add_mul]; omega) fun x => rfl
  | const c k ih =>
    intro J w h
    have v : PComp 1 (fun (_ : Bits J) (_ : Unit) => c) :=
      ⟨.const c (.out fun _ => none), Nat.le_refl _, fun _ => rfl⟩
    have r := ih (J := J ⊕ Unit) (fun z => ext (w fun j => z (.inl j)) (z (.inr ()))) fun i => by
      cases i with
      | none => exact pmono (pwire s fun _ : Unit => (Sum.inr () : J ⊕ Unit)) (Nat.le_refl _) fun _ => rfl
      | some i => exact pren (h i) Sum.inl
    exact pmono (pseq v r) (by simp only [Circ.size, Nat.add_mul]; omega) fun x => rfl
  | orc q k ih =>
    intro J w h
    have r := ih (J := J) (fun x => Sum.elim (w x) (noOrc fun j => w x (q j))) fun i => by
      cases i with
      | inl i => exact h i
      | inr e => exact e.elim
    exact pmono r (by simp only [Circ.size, Nat.add_mul]; omega) fun x => rfl

theorem cells {I J : Type} {S s : Nat} {D : Bits I → Bits Unit} (hD : PComp S D) (w : Bits J → Bits I)
    (h : ∀ i, PComp s (fun x (_ : Unit) => w x i)) :
    PComp (S * (2 * s + 1) + s) (fun x => D (w x)) := by
  obtain ⟨C, a, b⟩ := hD
  exact pmono (cells_circ s C w h) (Nat.add_le_add_right (Nat.mul_le_mul_right _ a) _) fun x => b _

end SizeModel.KeyShrink
