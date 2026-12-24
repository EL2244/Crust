import QuantumMerkle.Time.Batches
import QuantumMerkle.Time.Formats

/-!
# Efficient protocols

A protocol is efficient if its three steps are batched procedures and its messages are short. Then `t` copies of it cost
`t` times as much, and there are programs that carry it out.
-/

noncomputable section
namespace QuantumMerkle
open Complexity Complexity.WordRAM Cryptography

theorem Draws.mono {a b r q q' t t' : ℕ} {H : Str a → Str b} {stages : List Machine} {x : List ℕ} {μ : Law (List ℕ)}
    (h : Draws H stages r x μ q t) (hq : q ≤ q') (ht : t ≤ t') : Draws H stages r x μ q' t' :=
  h.imp fun _ h => ⟨h.1, fun coins => (h.2 coins).mono hq ht⟩

theorem Programs.Run.mono {π : Programs} {parameters : List ℕ} {b q q' t t' : ℕ} {L : Lengths} {P : BitProtocol b L}
    (h : π.Run parameters P q t) (hq : q ≤ q') (ht : t ≤ t') : π.Run parameters P q' t' :=
  let ⟨coinsA, coinsB, q₁, q₂, t₁, t₂, queries, time, pos, lengths, steps⟩ := h
  ⟨coinsA, coinsB, q₁, q₂, t₁, t₂, queries.trans hq, time.trans ht, pos, Program.Outputs.mono lengths ht,
    fun H => ⟨(steps H).1, fun first => ((steps H).2.1 first).mono hq ht, (steps H).2.2⟩⟩

namespace Time
variable {X α β γ M₁ Mem M₂ : Size → Type} [∀ p, Probe (X p)] [∀ p, Probe (α p)] [∀ p, Probe (β p)] [∀ p, Probe (γ p)]
  [∀ p, Probe (M₁ p)] [∀ p, Probe (Mem p)] [∀ p, Probe (M₂ p)] {n r w Q T : Size → ℕ}

/-! ## Procedures with coins -/

/-- A batched procedure draws from `μ`, when it is given uniform bits. -/
def Randomized (Q T : Size → ℕ) (μ : ∀ p, (X p → Entry p.ℓ) → α p → Law (β p)) : Prop :=
  ∃ (r : Size → ℕ) (f : ∀ p, (X p → Entry p.ℓ) → α p × Str (r p) → β p),
    Quick r ∧ About r T ∧ Batched Q T f ∧ ∀ p H x, (law fun coins => f p H (x, coins)) = μ p H x

namespace Randomized
variable {μ : ∀ p, (X p → Entry p.ℓ) → α p → Law (β p)}

/-- The coins may be of any type that is written without waste. -/
theorem of_coins [∀ p, Finite (γ p)] [∀ p, Nonempty (γ p)] {f : ∀ p, (X p → Entry p.ℓ) → α p × γ p → β p}
    (h : Batched Q T f) (coins : Writable γ r) (card : ∀ p, Nat.card (γ p) = 2 ^ r p) (about : About r T)
    (eq : ∀ p H x, (law fun c => f p H (x, c)) = μ p H x) : Randomized Q T μ := by
  obtain ⟨hr, F, -, read⟩ := coins
  refine ⟨r, _, hr, about, h.on (fun p (z : α p × Str (r p)) => (z.1, (F p).read z.2))
    ⟨fun hp hz => hz.fst.pair (read.run hp hz.snd)⟩, fun p H x => ?_⟩
  have bijective : Function.Bijective (F p).read :=
    (Nat.bijective_iff_surjective_and_card _).2 ⟨fun c => ⟨_, (F p).read_write c⟩, by simp [card]⟩
  exact (law_comp (law_bijective bijective) fun c => f p H (x, c)).trans (eq p H x)

/-- Independent runs in the `t` copies, whose results are then combined. -/
theorem copies {δ : Size → Type} [∀ p, Probe (δ p)] {combine : ∀ p : Size, (Fin p.t → β p) → δ p} (h : Randomized Q T μ)
    (arg : ∀ p, γ p → Fin p.t → α p) (harg : Local arg)
    (hcombine : Batched (X := fun p => Fin p.t × X p) (fun _ => 0) (fun p => p.t * T p) fun p _ => combine p) :
    Randomized (fun p => p.t * Q p) (fun p => p.t * T p)
      fun p H x => (Law.pi fun j : Fin p.t => μ p (fun q => H (j, q)) (arg p x j)).map (combine p) := by
  obtain ⟨r, f, hr, about, hf, eq⟩ := h
  have runs := (hf.parallel Known.self.t (fun _ z => z) ⟨fun _ hz => hz⟩).on
    (fun p (z : γ p × (Fin p.t → Str (r p))) j => (arg p z.1 j, z.2 j))
    ⟨fun hp hz => .lam hp.t ((harg.run hp hz.fst).entry.pair hz.snd.entry)⟩
  refine of_coins (runs.bind (hcombine.on (fun _ z => z.2) ⟨fun _ hz => hz.snd⟩)) ((Writable.str hr).array Known.self.t)
    (by simp [pow_mul']) (about.mul_left _) fun p H x => ?_
  simp only [← eq, ← law_pi_eq_pi, law_map]

theorem exists_stages {Γ : Type} [Stored Γ] {p : Γ → Size} {x : Γ → List ℕ} {v : ∀ a, α (p a)}
    {name : ∀ p, X p → Str (w p)} {write : ∀ p, β p → Str (n p)} (h : Randomized Q T μ) (I : Input p x) (hv : Accessible v)
    (time : About T Size.total) (hname : Local name) (hw : Few w) (hwrite : Local write)
    (hn : Quick n) (short : About n T) :
    ∃ (stages : List Machine) (r time : Size → ℕ), Quick r ∧ About time Size.total ∧ ∀ a H, Draws H stages (r (p a)) (x a)
      ((μ (p a) (fun q => H (name (p a) q)) (v a)).map fun y => bits (write (p a) y)) (Q (p a)) (time (p a)) := by
  obtain ⟨r, f, hr, about, hf, eq⟩ := h
  have I' := I.append hr (about.trans time)
  obtain ⟨stages, time, about, computes⟩ := (hf.finishes time hname hw hwrite hn (short.trans time)).run I'
    (hv.weaken.pair (.ofArray (quick_comp hr I'.known.quick) quick_var))
  exact ⟨stages, r, time, hr, about, fun a H => ⟨_, by rw [← eq, law_map], fun coins => computes ⟨a, coins⟩ H⟩⟩

end Randomized

/-- The XOR of `t` keys. -/
theorem batched_xor (pos : ∀ p, 0 < T p) :
    Batched (X := X) (fun _ => 0) (fun p => p.t * T p) fun p _ (keys : Fin p.t → Entry p.ℓ) => ∑ j, keys j := by
  refine .compute (fun p (keys : Fin p.t → Entry p.ℓ) => ∑ j, keys j) (fun _ key => key)
    (fun p => Nat.mul_pos p.pos (pos p)) (fun {Γ _ p keys} hp hkeys => hp.entryBits.array ?_)
    (.ofArray Known.self.weaken.entryBits.quick quick_var)
  simp only [Finset.sum_apply]
  exact (Fast.const 2).sumZMod (fast_of_quick hp.weaken.t) (fast_of_quick (hkeys.weaken.entry.app quick_var.weaken).quick)
    fun _ => Nat.le_mul_of_pos_right _ (pos _)

/-! ## Protocols -/

/-- Each party makes at most `Q` queries and takes time about `T`. -/
structure Efficient (P : ∀ p, Protocol (X p) (entryBits p.ℓ) (M₁ p) (Mem p) (M₂ p)) (Q T : Size → ℕ) : Prop where
  pos : ∀ p, 0 < T p
  query : ∃ w, Writable X w ∧ Few w ∧ ∀ p, 0 < w p
  first : ∃ n, Writable M₁ n ∧ About n T
  memory : ∃ n, Writable Mem n ∧ About n T
  second : ∃ n, Writable M₂ n ∧ About n T
  alice : ∃ Q₁ Q₂ : Size → ℕ, (∀ p, Q₁ p + Q₂ p ≤ Q p) ∧ Randomized Q₁ T (fun p H (_ : Fin 1) => (P p H).gen) ∧
    Batched Q₂ T fun p H (z : Mem p × M₂ p) => ((P p H).decaps z.1 z.2).getD 0
  bob : Randomized Q T fun p H => (P p H).encaps
  outputs : ∀ p H memory second, (P p H).decaps memory second = some (((P p H).decaps memory second).getD 0)

namespace Efficient
variable {P : ∀ p, Protocol (X p) (entryBits p.ℓ) (M₁ p) (Mem p) (M₂ p)}

/-- The protocol with `t` copies costs `t` times as much. -/
theorem copies (E : Efficient P Q T) : Efficient (fun p => (P p).copies p.t) (fun p => p.t * Q p) fun p => p.t * T p := by
  have ht := Known.self.t
  have array {α : Size → Type} [∀ p, Probe (α p)] :
      (∃ n, Writable α n ∧ About n T) → ∃ n, Writable (fun p => Fin p.t → α p) n ∧ About n fun p => p.t * T p :=
    fun ⟨_, writable, about⟩ => ⟨_, writable.array ht, about.mul_left _⟩
  have xor := batched_xor (X := fun p => Fin p.t × X p) E.pos
  obtain ⟨w, query, hw, -⟩ := E.query
  obtain ⟨Q₁, Q₂, le, sends, finishes⟩ := E.alice
  have sends' := sends.copies (fun _ (x : Fin 1) _ => x) ⟨fun hp hx => .lam hp.t hx.weaken⟩
    (.pure (fun p (r : Fin p.t → M₁ p × Mem p) => (fun j => (r j).1, fun j => (r j).2))
      ⟨fun hp hr => .pair (.lam hp.t hr.entry.fst) (.lam hp.t hr.entry.snd)⟩)
  have replies' := E.bob.copies (fun _ first => first) ⟨fun _ h => h⟩
    ((Batched.pure (fun p (r : Fin p.t → M₂ p × Entry p.ℓ) j => (r j).1) ⟨fun hp hr => .lam hp.t hr.entry.fst⟩).pair
      (xor.on (fun _ r j => (r j).2) ⟨fun hp hr => .lam hp.t hr.entry.snd⟩))
  have finishes' := ((finishes.parallel ht (fun _ z => z) ⟨fun _ hz => hz⟩).on
    (fun p (z : (Fin p.t → Mem p) × (Fin p.t → M₂ p)) j => (z.1 j, z.2 j))
    ⟨fun hp hz => .lam hp.t (hz.fst.entry.pair hz.snd.entry)⟩).bind (xor.on (fun _ z => z.2) ⟨fun _ hz => hz.snd⟩)
  exact {
    pos := fun p => Nat.mul_pos p.pos (E.pos p)
    query := ⟨_, (Writable.fin ht Size.pos).prod query, ((Few.log2 ht).add (.const 1)).add hw, fun _ => by omega⟩
    first := array E.first
    memory := array E.memory
    second := array E.second
    alice := ⟨fun p => p.t * Q₁ p, fun p => p.t * Q₂ p, fun p => (mul_add ..).ge.trans (Nat.mul_le_mul_left _ (le p)),
      sends', finishes'⟩
    bob := replies'
    outputs := fun _ _ _ _ => rfl }

/-- **An efficient protocol is carried out by programs**, in time `t m polylog (t m)`. -/
theorem exists_programs {Γ : Type} [Stored Γ] {p : Γ → Size} {parameters : Γ → List ℕ} (E : Efficient P Q T)
    (time : About T Size.total) (I : Input p parameters) : ∃ (π : Programs) (C : ℕ), ∀ a,
      π.RunInBits (parameters a) (P (p a)) (Q (p a)) ((p a).total * (p a).total.log2 ^ C) := by
  obtain ⟨w, ⟨-, query, name, -⟩, hw, pos⟩ := E.query
  obtain ⟨n₁, ⟨hn₁, first, write₁, read₁⟩, short₁⟩ := E.first
  obtain ⟨n, ⟨hn, memory, write, read⟩, short⟩ := E.memory
  obtain ⟨n₂, ⟨hn₂, second, write₂, read₂⟩, short₂⟩ := E.second
  obtain ⟨Q₁, Q₂, le, sends, finishes⟩ := E.alice
  have hb := Known.self.entryBits
  -- Alice prints her message and her memory.
  obtain ⟨aliceSends, coinsA, tA, hA, aboutA, sends⟩ := sends.exists_stages I (.scalar (.const 0)) time name hw
    (write₁.append write hn₁ hn) (hn₁.addNat hn) (short₁.add short)
  -- Bob reads her message, and prints his message and his key.
  have IB := I.append hn₁ (short₁.trans time)
  obtain ⟨bobReplies, coinsB, tB, hB, aboutB, replies⟩ := E.bob.exists_stages IB
    (read₁.run IB.known (.ofArray (quick_comp hn₁ IB.known.quick) quick_var)) time name hw
    (write₂.append (g := fun _ key => key) ⟨fun _ h => h⟩ hn₂ hb.quick) (hn₂.addNat hb.quick)
    (short₂.add (.of_few hb E.pos))
  -- Alice reads her memory and his message, and prints her key.
  have IM := I.append hn (short.trans time)
  have IF := IM.append hn₂ (short₂.trans time)
  obtain ⟨aliceFinishes, tF, aboutF, finishes⟩ :=
    (finishes.finishes (write := fun _ key => key) time name hw ⟨fun _ h => h⟩ hb.quick (.of_few hb Size.total_pos)).run IF
      ((read.run IM.known (.ofArray (quick_comp hn IM.known.quick) quick_var)).weaken.pair
        (read₂.run IF.known (.ofArray (quick_comp hn₂ IF.known.quick) quick_var)))
  have list := hb.quick.cons (hw.quick.cons (hn₁.cons (hn.cons (hn₂.cons (hA.cons (hB.cons .nil))))))
  obtain ⟨lengths, tL, aboutL, prints⟩ := I.exists_machine (n := fun _ => 7) (fast_of_quick (quick_comp list I.known.quick))
    (.of_few (.const 7) Size.total_pos) fun _ => le_rfl
  obtain ⟨C, total⟩ := (((aboutA.add aboutF).add aboutB).add aboutL).exists_exponent
  refine ⟨⟨aliceSends, bobReplies, aliceFinishes, lengths⟩, C, fun a => ?_⟩
  obtain ⟨steps, prints, _⟩ := prints a
  have := total (p a)
  refine ⟨⟨w (p a), n₁ (p a), n (p a), n₂ (p a)⟩, query _, first _, memory _, second _, coinsA (p a), coinsB (p a), _, _,
    tA (p a), tF (p a), le _, by omega, pos _, Program.Outputs.mono prints (by omega),
    fun H => ⟨?_, fun m => ?_, fun s m => ?_⟩⟩
  · have := sends a H
    simp only [bits_append] at this
    exact this
  · have := replies ⟨a, m⟩ H
    simp only [bits_append] at this
    exact this.mono le_rfl (by omega)
  · exact ⟨_, E.outputs .., finishes ⟨⟨a, s⟩, m⟩ H⟩

end Efficient
end Time
end QuantumMerkle
