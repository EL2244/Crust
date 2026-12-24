import NoisyXor.Circular.Instances
import NoisyXor.Notions

/-! # Generators with a public index

A generator that stretches its seed by one bit stretches it to any length: output the extra bit, and go on with the rest
as the new seed. -/

noncomputable section
namespace NoisyXor.Circular
open Complexity Cryptography

/-- A circuit of size `T` maps a public index of at most `T` bits and a seed in `S → F2` to a pseudorandom string in `I →
F2`. -/
def HasGenerator (G : GateSet) (S I : Type) [Fintype S] [Fintype I] (T s : ℕ) (ε : ℝ) : Prop :=
  ∃ (W : Type) (_ : Bits W) (index : Law W) (f : W × (S → F2) → I → F2),
    len W ≤ T ∧ HasCirc f T ∧ LooksUniformGiven G s ε index fun w => law fun seed => f (w, seed)

variable {G : GateSet} {W S : Type} {T s N : ℕ} {ε : ℝ}

/-- The first `n` extra bits. -/
def stream (f : W × (S → F2) → Option S → F2) : (n : ℕ) → W × (S → F2) → Str n
  | 0, _ => 0
  | n + 1, p => Fin.cons (f p none) (stream f n (p.1, fun j => f p (some j)))

variable [Bits W] [Fintype S] {f : W × (S → F2) → Option S → F2}

/-- What is done with the output of the first call. -/
def carryOn (f : W × (S → F2) → Option S → F2) (n : ℕ) (p : W × (Option S → F2)) : Str (n + 1) :=
  Fin.cons (p.2 none) (stream f n (p.1, fun j => p.2 (some j)))

theorem hasCirc_carryOn {n : ℕ} (h : HasCirc (stream f n) s) : HasCirc (carryOn f n) s :=
  have rest := h.comp_proj (f := fun p : W × (Option S → F2) => (p.1, fun j => p.2 (some j))) (by fun_prop)
  have head : IsProj fun q : (W × (Option S → F2)) × Str n => q.1.2 none := by fun_prop
  (rest.share ((head.cons IsProj.id.snd).hasCirc (s := 0)) :)

theorem hasCirc_stream (hf : HasCirc f T) : ∀ n, HasCirc (stream f n) (n * T)
  | 0 => (IsProj.const 0).hasCirc
  | n + 1 => ((hasCirc_carryOn (hasCirc_stream hf n)).comp ((IsProj.id.fst.hasCirc (s := 0)).prodMk hf)).mono
    (le_of_eq (by ring))

theorem stream_looks_uniform {index : Law W} (hf : HasCirc f T)
    (h : LooksUniformGiven G (s + N * T) ε index fun w => law fun seed => f (w, seed)) :
    ∀ n ≤ N, LooksUniformGiven G s (n * ε) index fun w => law fun seed => stream f n (w, seed)
  | 0, _ => (IndistWith.of_eq (congrArg (joint index) (Subsingleton.elim _ fun _ => unif (Str 0)))).mono le_rfl (by simp)
  | n + 1, hn => by
    have first := IndistWith.map (s' := s) h
      ((IsProj.id.fst.hasCirc (s := 0)).prodMk (hasCirc_carryOn (hasCirc_stream hf n))) (by rw [zero_add]; gcongr; omega)
    have rest := IndistWith.bind (unif F2) fun b => IndistWith.map_proj (stream_looks_uniform hf h n (by omega))
      (f := fun p => (p.1, (Fin.cons b p.2 : Str (n + 1)))) (IsProj.id.fst.prodMk (.cons (.const b) IsProj.id.snd))
    refine (((first.trans (.of_eq ?_)).trans rest).trans (.of_eq ?_)).mono le_rfl (le_of_eq (by push_cast; ring))
    · refine Law.ext' fun F => ?_
      simp only [Law.ex_map, Law.ex_prod, ex_unif_option]
      exact Law.ex_comm ..
    · rw [← law_id (Ω := Str (n + 1)), law_finCons]
      refine Law.ext' fun F => ?_
      simp only [Law.ex_bind, Law.ex_map, Law.ex_prod, ex_law]
      exact Law.ex_comm ..

theorem HasGenerator.stretch (h : HasGenerator G S (Option S) T (s + N * T) ε) (pos : 0 < N) :
    HasGenerator G S (Fin N) (N * T) s (N * ε) :=
  let ⟨W, _, index, f, short, circuit, uniform⟩ := h
  ⟨W, inferInstance, index, stream f N, short.trans (Nat.le_mul_of_pos_left T pos), hasCirc_stream circuit N,
    stream_looks_uniform circuit uniform N le_rfl⟩

theorem HasGenerator.mono {I : Type} [Fintype I] {T' s' : ℕ} (h : HasGenerator G S I T s ε) (hT : T ≤ T') (hs : s' ≤ s) :
    HasGenerator G S I T' s' ε :=
  let ⟨W, _, index, f, short, circuit, uniform⟩ := h
  ⟨W, inferInstance, index, f, short.trans hT, circuit.mono hT, IndistWith.mono uniform hs le_rfl⟩

end NoisyXor.Circular
