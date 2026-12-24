import Shared.Cryptography.Efficient
import Shared.Cryptography.Monotonic

/-! # Composing randomized circuits -/

namespace Cryptography
open Complexity

variable {X Y Z : Type} [Bits X] [Bits Y] [Bits Z] {S T : ℕ} {f : X → Law Y}

theorem HasRandomCirc.pure {g : X → Y} (h : HasCirc g S) : HasRandomCirc (fun x => Law.pure (g x)) S :=
  ⟨0, S.zero_le, fun p => g p.1, h.comp_proj (by fun_prop), fun _ => (law_const _).symm⟩

theorem HasRandomCirc.withInput (h : HasRandomCirc f S) : HasRandomCirc (fun x => (f x).map (x, ·)) S :=
  let ⟨r, le, g, circuit, eq⟩ := h
  ⟨r, le, fun p => (p.1, g p), ((IsProj.hasCirc (s := 0) (by fun_prop)).prodMk circuit).mono (by omega),
    fun x => congrArg (Law.map · (x, ·)) (eq x)⟩

theorem HasRandomCirc.bind {g : Y → Law Z} (hf : HasRandomCirc f S) (hg : HasRandomCirc g T) :
    HasRandomCirc (fun x => (f x).bind g) (S + T) := by
  obtain ⟨r, le, C, circuit, eq⟩ := hf
  obtain ⟨r', le', C', circuit', eq'⟩ := hg
  have first : HasCirc (fun p : X × Str (r + r') => C (p.1, fun i => p.2 (Fin.castAdd r' i))) S :=
    circuit.comp_proj (by fun_prop)
  have rest : IsProj fun (p : X × Str (r + r')) i => p.2 (Fin.natAdd r i) := by fun_prop
  refine ⟨r + r', by omega, _, (circuit'.comp (first.prodMk (rest.hasCirc (s := 0)))).mono (by omega), fun x => ?_⟩
  refine Eq.trans ?_ (law_comp (law_bijective (Fin.appendEquiv r r').symm.bijective) fun p => C' (C (x, p.1), p.2)).symm
  simp only [law_prod, eq, law_bind, eq']

end Cryptography
