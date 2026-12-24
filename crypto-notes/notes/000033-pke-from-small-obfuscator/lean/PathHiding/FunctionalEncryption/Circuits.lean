import PathHiding.Netlists
import Shared.Complexity.PolyTime.Circuit.Sized
import Shared.Cryptography.PublicKey.Hardwiring

/-! # Two facts about writing circuits -/

noncomputable section
namespace PathHiding.FunctionalEncryption
open Complexity Cryptography

private theorem run_one_output {ι κ : Type} {s : ℕ} (C : Gates ι κ s) (k : κ) (x : ι → F2) :
    Gates.run ⟨C.op, C.left, C.right, fun _ : Unit => C.out k⟩ x () = C.run x k :=
  congrArg (fun v => (C.out k).elim x (Sum.elim id v))
    (Gates.value_unique ⟨C.op, C.left, C.right, fun _ : Unit => C.out k⟩ x (w := C.value x) (C.value_eq x))

variable {α : Type} {e e' : α → Tree} {X : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (X a)] [∀ a, Coded (Idx (X a))]

/-- A bit that is computed in polynomial time has a circuit of the shape that the scheme takes, for every large enough
security parameter `τ`. -/
theorem exists_padded_circuit (f : ∀ a, X a → F2) (hf : PTime (ext e X) fun p => f p.1 p.2) (hX : PSpace e X) :
    ∃ b, PBound e b ∧ ∀ τ : α → ℕ, PTime e τ → (∀ a, b a ≤ τ a) → ∃ C : ∀ a, Gates (Fin (τ a)) Unit (τ a),
      PTime e C ∧ ∀ a x, (C a).run (Padding.write (τ a) (bits x)) () = f a x := by
  obtain ⟨C, hC, implements⟩ := exists_netlist_of_ptime (Y := fun _ => F2) (f := f) hf hX (.const F2)
  have size : PTime e fun a => (C a).1 := PTree.fst hC
  refine ⟨fun a => (C a).1 + len (X a) + 1, (size.pbound.add (PTime.len hX.idx).pbound).add (.const 1), fun τ hτ large => ?_⟩
  replace large (a) : (C a).1 ≤ τ a ∧ len (X a) ≤ τ a ∧ 0 < τ a := by have := large a; beta_reduce at this; omega
  obtain ⟨D, hD, run⟩ : ∃ D : ∀ a, Gates (Fin (τ a)) (Fin (τ a)) (τ a), PTime e D ∧
      ∀ a x, (D a).run (Padding.write (τ a) (bits x)) ⟨0, (large a).2.2⟩ = f a x := by
    refine ⟨_, Padding.ptime_circuit (C := fun a => (C a).2) hX.idx (.const _) size hτ (PTree.snd hC), fun a x => ?_⟩
    rw [Padding.run_circuit (large a).1, Padding.read_write (large a).2.1, Padding.write,
      List.getElem?_eq_getElem (List.length_pos_of_mem (mem_allOf (β := Idx F2) ()))]
    exact congrFun (implements a x) _
  refine ⟨fun a => ⟨(D a).op, (D a).left, (D a).right, fun _ => (D a).out ⟨0, (large a).2.2⟩⟩, by ptime, fun a x => ?_⟩
  exact (run_one_output (D a) _ _).trans (run a x)

variable {K Y ι : α → Type} [∀ a, Bits (K a)] [∀ a, Coded (K a)] [∀ a, Coded (Idx (K a))] [∀ a, Bits (Y a)]
  [∀ a, Coded (Y a)] [∀ a, Coded (Idx (Y a))] [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] [∀ a, Nonempty (ι a)]

/-- Draw a key, and then an independent piece for each `i : ι`. One circuit does this with a small number `w` of coins,
gates and outputs per piece. Here small means polynomial in `e`, while writing the circuit takes time polynomial in `e'`. -/
theorem exists_circuit_of_pieces (setup : ∀ a, Law (K a)) (piece : ∀ a, X a → K a → ι a → Law (Y a))
    (hsetup : PSample e setup) (hpiece : PSample (ext e fun a => (X a × K a) × ι a) fun p => piece p.1 p.2.1.1 p.2.1.2 p.2.2)
    (larger : PTree e' e) (all : Listed e' ι) (hX : PSpace e X) (hK : PSpace e K) (hY : PSpace e Y)
    (hι : Bounded e ι) (short : Bounded e fun a => X a × K a) :
    ∃ (r₀ r t w : α → ℕ) (g : ∀ a, X a → Str (r₀ a) × (ι a → Str (r a)) → ι a → Y a),
      PTime e' r₀ ∧ PTime e' r ∧ UCirc e' (fun a (p : _ × _) => g a p.1 p.2) t ∧ PBound e w ∧
      (∀ a, len (Str (r₀ a) × (ι a → Str (r a))) + t a + len (ι a → Y a) ≤ Fintype.card (ι a) * w a) ∧
      ∀ a x, law (g a x) = (setup a).bind fun k => Law.pi (piece a x k) := by
  obtain ⟨r₀, g₀, hr₀, hg₀, samples₀⟩ := hsetup
  obtain ⟨r, g, hr, hg, samples⟩ := hpiece.common (Z := fun a _ => Y a) (f := fun a p => piece a p.1.1 p.1.2 p.2) (short.prod hι)
  obtain ⟨t₀, ht₀, first⟩ := hg₀.uCirc (f := g₀) (.cube hr₀) hK
  obtain ⟨u, hu, one⟩ := PTime.uCirc (e := ext e ι)
    (f := fun p (v : (X p.1 × K p.1) × Str (r p.1)) => g p.1 (v.1, p.2) v.2) (by ptime) (by ptime) (hY.pull _ ptree_ext)
  obtain ⟨t, ht, le⟩ := hu.exists_forall_le hι
  have each : UCirc (ext e' ι) (fun p (v : (X p.1 × K p.1) × Str (r p.1)) => g p.1 (v.1, p.2) v.2) fun p => t p.1 :=
    (one.mono le).pull (fun p => p) (PTree.node (larger.pull Sigma.fst ptree_ext) PTime.var)
  have wires : UProj (ext e' ι) fun (p : Σ a, ι a) (v : (X p.1 × Str (r₀ p.1) × (ι p.1 → Str (r p.1))) × K p.1) =>
      ((v.1.1, v.2), v.1.2.2 p.2) := by ptime
  have pieces : UCirc e' (fun a (v : (X a × Str (r₀ a) × (ι a → Str (r a))) × K a) i => g a ((v.1.1, v.2), i) (v.1.2.2 i))
      fun a => Fintype.card (ι a) * t a :=
    .pi_const all (each.comp_proj wires)
  refine ⟨r₀, r, fun a => t₀ a + Fintype.card (ι a) * t a, fun a => r₀ a + t₀ a + (r a + t a + len (Y a)),
    fun a x ρ i => g a ((x, g₀ a ρ.1), i) (ρ.2 i), hr₀.pull (fun a => a) larger, hr.pull (fun a => a) larger,
    ((first.pull (fun a => a) larger).comp_proj
      (f := fun a (v : X a × Str (r₀ a) × (ι a → Str (r a))) => v.2.1) UProj.id.snd.fst).share pieces,
    (hr₀.pbound.add ht₀).add ((hr.pbound.add ht).add (PTime.len hY.idx).pbound), fun a => ?_, fun a x => ?_⟩
  · have := Nat.le_mul_of_pos_left (r₀ a + t₀ a) (Fintype.card_pos (α := ι a))
    simp only [len_prod, len_fun, Fintype.card_fin, len_F2, mul_one, mul_add] at this ⊢
    omega
  · rw [law_prod, samples₀, law_bind]
    exact congrArg _ <| funext fun ρ => (law_pi_eq_pi fun i => g a ((x, g₀ a ρ), i)).trans <|
      congrArg Law.pi (funext fun i => (samples a ((x, g₀ a ρ), i)).symm)

end PathHiding.FunctionalEncryption
