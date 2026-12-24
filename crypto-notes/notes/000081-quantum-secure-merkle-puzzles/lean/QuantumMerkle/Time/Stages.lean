import QuantumMerkle.Definitions.Programs
import QuantumMerkle.Time.Local
import Shared.Complexity.WordRAM.Fast.Machine
import Shared.Complexity.Math.Log2

/-!
# The stages of a party

A stage receives the party's input and all answers so far, as one list. It first rebuilds everything that the earlier stages
had in memory, which it can afford because there is a constant number of stages. Then it prints queries, or the output.
-/

noncomputable section
namespace QuantumMerkle
open Complexity Complexity.WordRAM Cryptography

theorem Computes.mono {a b q q' t t' : ℕ} {H : Str a → Str b} {stages : List Machine} {x y : List ℕ}
    (h : Computes H stages x y q t) (hq : q ≤ q') (ht : t ≤ t') : Computes H stages x y q' t' := by
  cases h with
  | last outputs time => exact .last outputs (time.trans ht)
  | batch queries outputs rest count time => exact .batch queries outputs rest (count.trans hq) (time.trans ht)

namespace Time

theorem length_bits {n : ℕ} (s : Str n) : (bits s).length = n := List.length_ofFn

theorem bits_append {m n : ℕ} (s : Str m) (s' : Str n) : bits (Fin.append s s') = bits s ++ bits s' := by
  simpa only [bits, List.map_append, List.map_ofFn, Function.comp_def] using
    congrArg (List.map ZMod.val) (List.ofFn_fin_append s s')

theorem flatMap_bits {m n : ℕ} (s : Fin m → Str n) :
    (List.ofFn s).flatMap bits = bits fun i : Fin (m * n) => s i.divNat i.modNat := by
  have index (i : Fin m) (j : Fin n) (lt) : (⟨i * n + j, lt⟩ : Fin (m * n)) = Fin.mkDivMod i j :=
    Fin.ext (congrArg (· + j.val) (mul_comm ..))
  simp only [bits, List.ofFn_mul, index, Fin.divNat_mkDivMod, Fin.modNat_mkDivMod, List.flatMap_def, List.map_ofFn,
    Function.comp_def]

/-! ## The input of a stage -/

/-- A list that begins with `x val`. -/
structure Extended {Γ : Type} (x : Γ → List ℕ) where
  val : Γ
  rest : List ℕ

/-- Only the list is in memory, as an array. -/
instance {Γ : Type} (x : Γ → List ℕ) : Stored (Extended x) := .comap fun z (i : ℕ) => (x z.val ++ z.rest)[i]?

theorem Extended.quick {Γ Γ' : Type} [Stored Γ'] {x : Γ → List ℕ} {z : Γ' → Extended x} {i : Γ' → ℕ} (hz : Quick z)
    (hi : Quick i) : Quick fun a => (x (z a).val ++ (z a).rest)[i a]?.getD 0 :=
  (Fast.app (fun a (i : ℕ) => (x (z a).val ++ (z a).rest)[i]?) i hz.same hi).optionGetD (.const 0)

/-- From any list that begins with `x a`, the memory `a` is rebuilt in the time allowed. The list is short enough to be
read, and its scale, which fixes the length of a word, lies between two powers of that time. -/
structure Input {Γ : Type} [Stored Γ] (p : Γ → Size) (x : Γ → List ℕ) : Prop where
  known : Known p
  parse : Fast (fun z : Extended x => (p z.val).total) fun z => (z.val, (x z.val).length)
  length_le : ∃ n, About n Size.total ∧ ∀ a, (x a).length ≤ n (p a)
  le_scale : ∀ a, (p a).total ≤ scale (x a) ^ 2
  scale_le : ∃ n : Size → ℕ, Quick n ∧ ∀ a, scale (x a) ≤ n (p a)

namespace Input
variable {Γ : Type} [Stored Γ] {p : Γ → Size} {x : Γ → List ℕ} {n : Size → ℕ} (I : Input p x)
include I

/-- A message, coins or answers are appended. -/
theorem append (hn : Quick n) (short : About n Size.total) :
    Input (fun z : Σ a, Str (n (p a)) => p z.1) fun z => x z.1 ++ bits z.2 where
  known := I.known.weaken
  parse := by
    let Γ' := Extended fun z : Σ a, Str (n (p a)) => x z.1 ++ bits z.2
    let Parsed := {u : Σ _ : Γ', Γ × ℕ // u.2 = (u.1.val.1, (x u.1.val.1).length)}
    have before : Fast (fun z : Γ' => (p z.val.1).total) fun z => (z.val.1, (x z.val.1).length) :=
      I.parse.comp (φ := fun z : Γ' => ⟨z.val.1, bits z.val.2 ++ z.rest⟩) (Fast.self.same fun z =>
        ⟨congrArg (fun l : List ℕ => Rep fun i : ℕ => l[i]?) (List.append_assoc ..).symm,
          congrArg (fun (l : List ℕ) B => Fits B fun i : ℕ => l[i]?) (List.append_assoc ..).symm⟩) fun _ => le_rfl
    have parsed : Quick fun u : Parsed => (u.1.1.val.1, (x u.1.1.val.1).length) :=
      .known fun z : Γ' => (z.val.1, (x z.val.1).length)
    have hp := I.known.comp parsed.fst
    have length := quick_comp hn hp.quick
    have string : Fast (fun u : Parsed => (p u.1.1.val.1).total) fun u => u.1.1.val.2 :=
      fast_array length (short.within hp) (((Fast.const 2).natCast (Extended.quick Fast.self.sigmaFst.subtypeVal.sigmaFst
        (parsed.snd.weaken.addNat Fast.var.finVal))).congr fun z => by simp [bits, List.getElem?_append])
    have after := ((fast_of_quick parsed.fst).sigmaMk (δ := fun _ a => Str (n (p a))) string).pair
      (fast_of_quick (parsed.snd.addNat length))
    exact before.given (after.congr fun z => by simp [length_bits])
  length_le :=
    let ⟨m, hm, le⟩ := I.length_le
    ⟨_, hm.add short, fun z => by simpa [length_bits] using le z.1⟩
  le_scale z := (I.le_scale z.1).trans <| Nat.pow_le_pow_left (scale_le_iff.2
    ⟨le_trans (by simp) (length_le_scale _), fun _ mem => WordRAM.le_scale (List.mem_append_left _ mem)⟩) 2
  scale_le := by
    obtain ⟨m, hm, le⟩ := I.scale_le
    refine ⟨_, (hm.addNat hn).addNat (.const 1), fun z => ?_⟩
    obtain ⟨length, entries⟩ := scale_le_iff.1 (le z.1)
    refine scale_le_iff.2 ⟨by rw [List.length_append, length_bits]; omega, List.forall_mem_append.2 ⟨fun v mem => ?_, ?_⟩⟩
    · exact (entries v mem).trans (by omega)
    · exact List.forall_mem_ofFn_iff.2 fun i => by have := (z.2 i).val_lt; omega

/-- A value is computed and kept in memory. -/
theorem remember {δ : Γ → Type} [∀ a, Stored (δ a)] {d : ∀ a, δ a} (hd : Fast (fun a => (p a).total) d) :
    Input (fun z : {z : Σ a, δ a // z.2 = d z.1} => p z.1.1) fun z => x z.1.1 where
  known := I.known.comp Fast.self.subtypeVal.sigmaFst
  parse :=
    have before : Fast (fun z : Extended fun z : {z : Σ a, δ a // z.2 = d z.1} => x z.1.1 => (p z.val.1.1).total)
        fun z => (z.val.1.1, (x z.val.1.1).length) :=
      I.parse.comp (φ := fun z : Extended fun z : {z : Σ a, δ a // z.2 = d z.1} => x z.1.1 => ⟨z.val.1.1, z.rest⟩)
        Fast.self.same fun _ => le_rfl
    ((before.fst.pair ((hd.comp before.fst fun _ => le_rfl).congr fun z => z.val.2)).pair before.snd).same
  length_le := I.length_le.imp fun _ h => ⟨h.1, fun _ => h.2 _⟩
  le_scale _ := I.le_scale _
  scale_le := I.scale_le.imp fun _ h => ⟨h.1, fun _ => h.2 _⟩

/-- One stage. -/
theorem exists_machine {y : Γ → List ℕ} (hy : Fast (fun a => n (p a)) y) (short : About n Size.total)
    (le : ∀ a, (y a).length ≤ n (p a)) : ∃ (M : Machine) (time : Size → ℕ), About time Size.total ∧
      ∀ a, ∃ steps, M.Outputs (x a) (y a) steps ∧ (x a).length + steps ≤ time (p a) := by
  obtain ⟨m, hm, length_le⟩ := I.length_le
  obtain ⟨s, hs, scale_le⟩ := I.scale_le
  let T (p : Size) := m p + n p + p.total
  have about : About T Size.total := (hm.add short).add .refl
  have reads (a) : (x a).length ≤ T (p a) := (length_le a).trans (by dsimp only [T]; omega)
  have writes (p) : n p ≤ T p := by dsimp only [T]; omega
  let _ : Stored (ULift.{0} Γ) := .comap fun a => x a.down
  have array : Fast (fun a : ULift.{0} Γ => T (p a.down)) fun a => (⟨a.down, []⟩ : Extended x) :=
    (Fast.index (l := fun a : ULift.{0} Γ => x a.down ++ [])
      ((Fast.self.same (g := fun a : ULift.{0} Γ => x a.down)).congr (by simp)) (by simpa using reads)).snd.same
  obtain ⟨e, poly⟩ := about.exists_exponent
  obtain ⟨M, c, outputs⟩ := Fast.exists_machine (input := fun a : ULift.{0} Γ => x a.down)
    (hy.comp (I.parse.comp array fun _ => Nat.le_add_left ..).fst fun _ => writes _) (fun _ => reads _)
    (fun _ => (le _).trans (writes _)) ⟨2 * (e + 1), fun a => by
      refine (poly _).trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.log2_le_self _) e)).trans ?_)
      rw [← pow_succ', pow_mul]
      exact Nat.pow_le_pow_left ((I.le_scale _).trans (Nat.pow_le_pow_left (Nat.le_add_right ..) 2)) _⟩
  refine ⟨M, _, hm.add ((about.add (.of_le (n := fun _ => 1) Size.total_pos)).mul_few
    (((Few.log2 (hs.addNat (.const 2))).add (.const 1)).pow c)), fun a => ⟨_, outputs ⟨a⟩, ?_⟩⟩
  have log := log2_mono (Nat.add_le_add_right (scale_le a) 2)
  exact Nat.add_le_add (length_le a) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ log) c))

/-- A stage that prints an accessible string. -/
theorem exists_printer {s : ∀ a, Str (n (p a))} (hs : Accessible s) (hn : Quick n) (short : About n Size.total) :
    ∃ (M : Machine) (time : Size → ℕ), About time Size.total ∧
      ∀ a, ∃ steps, M.Outputs (x a) (bits (s a)) steps ∧ (x a).length + steps ≤ time (p a) :=
  I.exists_machine (fast_ofFn (quick_comp hn I.known.quick) hs.entry.quick.zmodVal) short fun _ => (length_bits _).le

end Input

/-! ## The remaining stages -/

variable {α β : Size → Type} [∀ p, Probe (α p)] [∀ p, Probe (β p)] {w n Q Q' : Size → ℕ}

/-- Once `v` is accessible, further stages print `out p H v`, with `Q` more queries and in the time allowed. -/
structure Finishes (Q : Size → ℕ) (out : ∀ p, (Str (w p) → Entry p.ℓ) → α p → List ℕ) : Prop where
  run : ∀ {Γ : Type} [Stored Γ] {p : Γ → Size} {x : Γ → List ℕ} {v : ∀ a, α (p a)}, Input p x → Accessible v →
    ∃ stages time, About time Size.total ∧ ∀ a H, Computes H stages (x a) (out (p a) H (v a)) (Q (p a)) (time (p a))

namespace Finishes

theorem print (hn : Quick n) (short : About n Size.total) :
    Finishes (w := w) (fun _ => 0) fun p _ (s : Str (n p)) => bits s :=
  ⟨fun I hs =>
    let ⟨M, time, about, outputs⟩ := I.exists_printer hs hn short
    ⟨[M], time, about, fun a _ => let ⟨_, outputs, le⟩ := outputs a; .last outputs le⟩⟩

theorem comp {out : ∀ p, (Str (w p) → Entry p.ℓ) → β p → List ℕ} (h : Finishes Q out) (f : ∀ p, α p → β p) (hf : Local f) :
    Finishes Q fun p H v => out p H (f p v) := ⟨fun I hv => h.run I (hf.run I.known hv)⟩

theorem mono {out out' : ∀ p, (Str (w p) → Entry p.ℓ) → α p → List ℕ} (h : Finishes Q out) (le : ∀ p, Q p ≤ Q' p)
    (eq : ∀ p H v, out' p H v = out p H v := by intros; rfl) : Finishes Q' out' :=
  ⟨fun I hv =>
    let ⟨stages, time, about, computes⟩ := h.run I hv
    ⟨stages, time, about, fun a H => eq .. ▸ (computes a H).mono (le _) le_rfl⟩⟩

/-- A stage that asks a batch of `n` queries. -/
theorem ask {out : ∀ p, (Str (w p) → Entry p.ℓ) → α p × (Fin (n p) → Entry p.ℓ) → List ℕ} (h : Finishes Q out)
    (queries : ∀ p, α p → Fin (n p) → Str (w p)) (hq : Local queries) (hw : Few w) (hn : Quick n)
    (short : About n Size.total) : Finishes (fun p => n p + Q p) fun p H v => out p H (v, fun i => H (queries p v i)) := by
  refine ⟨fun {Γ _ p x v} I hv => ?_⟩
  have hb := Known.self.entryBits
  obtain ⟨M, time, about, prints⟩ := I.exists_printer (n := fun p => n p * w p)
    (.flatten (quick_comp hn I.known.quick) (hw.comp I.known.quick).quick (hq.run I.known hv)) (hn.mulNat hw.quick)
    (short.mul_few hw)
  have I' := I.append (hn.mulNat hb.quick) (short.mul_few hb)
  have count := quick_comp hn I'.known.quick
  obtain ⟨stages, time', about', computes⟩ := h.run I'
    (hv.weaken.pair (.rows count I'.known.entryBits.quick (.ofArray (count.mulNat I'.known.entryBits.quick) .var)))
  refine ⟨M :: stages, _, about.add about', fun a H => ?_⟩
  obtain ⟨steps, outputs, le⟩ := prints a
  refine .batch (q' := Q (p a)) (List.ofFn (queries (p a) (v a))) (by rwa [flatMap_bits]) ?_ (by simp)
    (Nat.add_le_add_right le _)
  rw [List.map_ofFn, flatMap_bits]
  simpa using computes ⟨a, fun i => H (queries (p a) (v a) i.divNat) i.modNat⟩ H

/-- A computation without queries, whose result `d` stays in memory and is looked at through `view`. -/
theorem compute {δ : Size → Type} [∀ p, Stored (δ p)] {out : ∀ p, (Str (w p) → Entry p.ℓ) → α p × β p → List ℕ}
    (h : Finishes Q out) (d : ∀ p, α p → δ p) (view : ∀ p, δ p → β p)
    (fast : ∀ {Γ : Type} [Stored Γ] {p : Γ → Size} {v : ∀ a, α (p a)}, Known p → Accessible v →
      Fast (fun a => (p a).total) fun a => d (p a) (v a))
    (hview : Accessible fun z : Σ p, δ p => view z.1 z.2) : Finishes Q fun p H v => out p H (v, view p (d p v)) := by
  refine ⟨fun I hv => ?_⟩
  have I' := I.remember (fast I.known hv)
  obtain ⟨stages, time, about, computes⟩ := h.run I' ((hv.comp Fast.self.subtypeVal.sigmaFst).pair
    (hview.comp (I'.known.quick.sigmaMk (δ := fun _ p => δ p) (g := fun z => z.1.2) (by fast))))
  exact ⟨stages, time, about, fun a => computes ⟨⟨a, _⟩, rfl⟩⟩

end Finishes
end Time
end QuantumMerkle
