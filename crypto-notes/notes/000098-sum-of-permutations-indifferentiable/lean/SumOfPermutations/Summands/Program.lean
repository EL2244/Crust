import SumOfPermutations.Summands.OneMore
import SumOfPermutations.Programming.Programmable

/-! # The lazy sampler is a program, and so is the simulator for one more summand -/

noncomputable section
namespace SumOfPermutations
open Family (G)
variable {ι : Type 1} [Family ι] {A M : ι → Type} [Data A] [Data M]

/-- A sampler is written as two tables and a counter. -/
def Sampler.code (i : ι) (s : Sampler (G i)) : (G i → Option (G i)) × (G i → Option (G i)) × ℕ :=
  (s.known false, s.known true, s.credit)

instance : Data fun i : ι => Sampler (G i) := .via Sampler.code

namespace Elementary
variable {s : ∀ i, A i → Sampler (G i)} {b : ∀ i, A i → Bool}

private theorem knownTable (hs : Elementary s) (hb : Elementary b) : Elementary fun i a => (s i a).known (b i a) :=
  hb.switch (branch := fun c i a => (s i a).known c) (Bool.rec (decode Sampler.code hs).fst (decode Sampler.code hs).snd.fst)

private theorem knownValue {x : ∀ i, A i → G i} (hs : Elementary s) (hb : Elementary b) (hx : Elementary x) :
    Elementary fun i a => (s i a).known (b i a) (x i a) := (hs.knownTable hb).readElement hx

private theorem credit (hs : Elementary s) : Elementary fun i a => (s i a).credit := (decode Sampler.code hs).snd.snd

theorem sampler {k : ∀ i, A i → Known (G i)} {c : ∀ i, A i → ℕ} (inverse : Elementary fun i a => k i a false)
    (forward : Elementary fun i a => k i a true) (hc : Elementary c) : Elementary fun i a => Sampler.mk (k i a) (c i a) :=
  encode Sampler.code (inverse.pair (forward.pair hc))

end Elementary

theorem Sampler.programmable_ask {s : ∀ i, A i → Sampler (G i)} {b : ∀ i, A i → Bool} {x : ∀ i, A i → G i} (hs : Elementary s)
    (hb : Elementary b) (hx : Elementary x) : Programmable fun i a => (s i a).ask (b i a) (x i a) := by
  have withoutMatches : Programmable fun (i : ι) (a : Sampler (G i) × Bool × G i) =>
      if (a.1.known a.2.1 a.2.2).isSome then pure ((a.1.known a.2.1 a.2.2).getD 0, a.1)
      else drawFree (a.1.known (!a.2.1)) (a.1.credit + 2) >>= fun r =>
        pure (r.2.getD 0,
          if r.2.isSome then Sampler.mk (a.1.known.record a.2.1 a.2.2 (r.2.getD 0)) r.1 else ⟨a.1.known, r.1⟩) := by
    unfold drawFree Known.record
    program [Elementary.knownValue, Elementary.knownTable, Elementary.credit]
    all_goals refine Elementary.sampler ?_ ?_ ?_ <;> program [Elementary.knownTable]
  refine (withoutMatches.comp (hs.pair (hb.pair hx))).congr fun i a => ?_
  dsimp only [Sampler.ask]
  cases (s i a).known (b i a) (x i a)
  exacts [bind_congr fun | (_, none) | (_, some _) => rfl, rfl]

theorem Procedure.programmable_oneMore {ℓ : ℕ} (pos : 0 < ℓ)
    {S : ∀ i : ι, Procedure (G i) (G i) (Fin ℓ × Bool × G i) (G i) (M i)}
    (h : Programmable fun (i : ι) (r : M i × Fin ℓ × Bool × G i) => (S i).answer r.1 r.2) (credit : ι → ℕ) :
    Programmable fun (i : ι) (r : (M i × Sampler (G i)) × Fin (ℓ + 1) × Bool × G i) =>
      ((S i).oneMore (credit i)).answer r.1 r.2 := by
  have argument := Elementary.id (A := fun i : ι => (M i × Sampler (G i)) × Fin ℓ.succ × Bool × G i)
  have index := argument.snd.fst
  have own := Sampler.programmable_ask argument.fst.snd argument.snd.snd.fst argument.snd.snd.snd
  have inner := (h.handle (sub := fun i => Sampler.remainder (G := G i))
    (by unfold Sampler.remainder; program [Sampler.programmable_ask])).comp
    ((argument.fst.fst.pair ((index.switch fun j => .const (j.cases ⟨0, pos⟩ id : Fin ℓ)).pair argument.snd.snd)).pair
      argument.fst.snd)
  refine (Programmable.ite (dec := fun _ _ => inferInstance) (index.same (.const 0))
    (own.bind (k := fun _ a r => pure (r.1, a.1.1, r.2)) (by program))
    (inner.bind (k := fun _ _ r => pure (r.1.1, r.1.2, r.2)) (by program))).congr fun i ⟨m, j, a⟩ => ?_
  cases j using Fin.cases <;> rfl

end SumOfPermutations
