import ConstantDepthEncryption.Background.Schemes
import ConstantDepthEncryption.Statements

/-!
# Writing keys and ciphertexts as plain strings

The tree scheme is defined on trees and tables. Theorem 1.1 speaks of plain strings, so that no work can hide in an encoding.
To pass from one to the other, we only have to number the inputs and outputs of the circuits.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Cryptography Filter

/-! ## Renaming the inputs and outputs of a circuit -/

section
variable {ι ι' κ κ' : Type} (C : Circuit ι κ) (input : ι → ι') (output : κ' → Option κ)

private def renameSource {s : ℕ} : Source ι s → Source ι' s
  | .input i => .input (input i)
  | .const b => .const b
  | .gate j => .gate j

/-- The same gates with other names for the inputs and outputs. An output that is sent to `none` is the constant 1. -/
private def rename : Circuit ι' κ' where
  size := C.size
  gate := C.gate
  arg j a := renameSource input (C.arg j a)
  out k := renameSource input ((output k).elim (.const true) C.out)
  acyclic j a i eq := C.acyclic j a i (by cases _ : C.arg j a <;> simp_all [renameSource])

private theorem depth_rename {d : ℕ} : C.DepthAtMost d → (rename C input output).DepthAtMost d :=
  Exists.imp fun _ below j a i (eq : renameSource input (C.arg j a) = .gate i) =>
    below j a i (by revert eq; cases C.arg j a <;> rintro ⟨⟩; rfl)

private theorem eval_rename (x : ι' → Bool) (k : κ') :
    (rename C input output).eval x k = (output k).elim true (C.eval (x ∘ input)) := by
  have read (v : Fin C.size → Bool) (w : Source ι C.size) : (renameSource input w).value x v = w.value (x ∘ input) v := by
    cases w <;> rfl
  have same : (rename C input output).value x = C.value (x ∘ input) :=
    Circuit.value_unique _ x fun j => (C.value_eq _ j).trans (congrArg _ (funext fun a => (read _ _).symm))
  rw [Circuit.eval_eq, Circuit.wire, same]
  refine (read _ _).trans ?_
  cases output k
  exacts [rfl, (C.eval_eq _ _).symm]

end

/-! ## Extending a function to all strings -/

section
variable {X X' Y Y' : Type} [Bits X] [Bits X'] [Bits Y] [Bits Y'] {f : X → Y} {φ : X → X'} {ψ : Y → Y'} {s d : ℕ}

/-- `φ x` has the same bits as `x`, under other names. -/
private def Renames (φ : X → X') : Prop := ∃ e : Idx X ≃ Idx X', ∀ i x, bit (e i) (φ x) = bit i x

/-- The bits of `x`, in some fixed order. -/
private def toStr (x : X) : Str (len X) := fun k => bit ((Finite.equivFin (Idx X)).symm k) x

private theorem Renames.toStr : Renames (toStr : X → _) :=
  ⟨(Finite.equivFin (Idx X)).trans (Equiv.sigmaPUnit _).symm, fun i x => congrArg (bit · x) (Equiv.symm_apply_apply _ i)⟩

private theorem Renames.id : Renames (id : X → X) := ⟨.refl _, fun _ _ => rfl⟩

private theorem Renames.prod : Renames φ → Renames ψ → Renames (Prod.map φ ψ)
  | ⟨e, he⟩, ⟨e', he'⟩ => ⟨e.sumCongr e', Sum.rec (fun i x => he i x.1) fun i x => he' i x.2⟩

private theorem Renames.isProj : Renames φ → IsProj φ
  | ⟨e, he⟩, j => .inl ⟨e.symm j, funext fun x => by rw [← he, e.apply_symm_apply]⟩

/-- A circuit for `f` computes something on every string. -/
private theorem Computes.extend [AllStrings Y'] {C : Circuit (Idx X) (Idx Y)} (h : Computes C f) (hφ : Renames φ)
    (hψ : Renames ψ) : ∃ input output, ∃ f' : X' → Y', Computes (rename C input output) f' ∧ ∀ x, f' (φ x) = ψ (f x) := by
  obtain ⟨e, he⟩ := hφ
  obtain ⟨e', he'⟩ := hψ
  choose f' bits using fun x : X' => AllStrings.exists_bits fun j : Idx Y' => if C.eval (toBits x ∘ e) (e'.symm j) then 1 else 0
  refine ⟨e, fun j => e'.symm j, f', fun x => funext fun j => ?_,
    fun x => Faithful.inj (funext (e'.surjective.forall.2 fun j => ?_))⟩
  · rw [eval_rename, toBits.eq_1 (f' x), bits]
    simp
  · have : toBits (φ x) ∘ e = toBits x := funext fun i => by simp [toBits, he]
    change bit _ _ = bit _ _
    rw [bits, he', this, h, e'.symm_apply_apply]
    simpa [toBits] using (F2.eq_ite _).symm

private theorem InAC0.extend [AllStrings Y'] (h : InAC0 f s d) (hφ : Renames φ) (hψ : Renames ψ) :
    ∃ f' : X' → Y', InAC0 f' s d ∧ ∀ x, f' (φ x) = ψ (f x) :=
  let ⟨C, kinds, size, depth, computes⟩ := h
  let ⟨input, output, f', computes, eq⟩ := computes.extend hφ hψ
  ⟨f', ⟨rename C input output, kinds, size, depth_rename _ _ _ depth, computes⟩, eq⟩

private theorem HasCircuit.extend [AllStrings Y'] {B : GateSet} (h : HasCircuit B f s d) (hφ : Renames φ) (hψ : Renames ψ) :
    ∃ f' : X' → Y', HasCircuit B f' s d ∧ ∀ x, f' (φ x) = ψ (f x) :=
  let ⟨C, kinds, size, depth, computes⟩ := h
  let ⟨input, output, f', computes, eq⟩ := computes.extend hφ hψ
  ⟨f', ⟨rename C input output, kinds, size, depth_rename _ _ _ depth, computes⟩, eq⟩

private theorem RandomInAC0.extend [AllStrings Y'] {f : X → Law Y} (h : RandomInAC0 f s d) (hφ : Renames φ) (hψ : Renames ψ) :
    ∃ f' : X' → Law Y', RandomInAC0 f' s d ∧ ∀ x, f' (φ x) = (f x).map ψ := by
  obtain ⟨r, few, g, circuit, samples⟩ := h
  obtain ⟨g', circuit, eq⟩ := circuit.extend (hφ.prod .id) hψ
  exact ⟨_, ⟨r, few, g', circuit, fun _ => rfl⟩, fun x => samples x ▸ law_congr fun coins => eq (x, coins)⟩

private theorem InAC0.some : InAC0 f s d → InAC0 (fun x => some (f x)) s d
  | ⟨C, kinds, size, depth, computes⟩ => ⟨rename C id Sum.getRight?, kinds, size, depth_rename _ _ _ depth, fun x =>
    funext fun j => (eval_rename ..).trans (by rcases j with _ | j; exacts [rfl, congrFun (computes x) j])⟩

/-- The decrypted bit is one of the two outputs of a circuit for decryption. The other says that it did not reject. -/
theorem InAC0.eq_some_true {f : X → Option Bool} (h : InAC0 f s d) : InAC0 (fun x => decide (f x = Option.some true)) s d := by
  obtain ⟨C, kinds, size, depth, computes⟩ := h
  refine ⟨rename C id fun _ => Option.some (.inr ()), kinds, size, depth_rename _ _ _ depth, fun x => funext fun j => ?_⟩
  rw [eval_rename]
  refine (congrFun (computes x) (.inr ())).trans ?_
  dsimp only
  rcases f x with _ | _ | _ <;> rfl

theorem InAC0.wiring (h : IsProj f := by fun_prop) : InAC0 f s d :=
  (HasCircuit.wiring (B := .fanIn .andOr 0) (s := 0) h).inAC0.mono (by omega) le_rfl

end

/-! ## Schemes on strings -/

variable {PK SK CT PK' SK' CT' : Type} [Bits PK] [Bits SK] [Bits CT] [Bits PK'] [Bits SK'] [Bits CT'] {s d : ℕ}

/-- The scheme `E'` resists the circuits that `E` resists, and falls to those that compute the secret key of `E`. -/
structure SameSecurity (E : Encryption PK SK Bool CT) (E' : Encryption PK' SK' Bool CT') : Prop where
  secure {B : GateSet} {s d : ℕ} {ε : ℝ} : Secure E B s d ε → Secure E' B s d ε
  broken {s d : ℕ} : KeyRecovered E s d → KeyRecovered E' s d

theorem exists_scheme_on_strings {E : Encryption PK SK Bool CT} (h : SchemeInAC0 E s d) (correct : E.Correct 0) :
    ∃ (pk sk ct : ℕ) (E' : Encryption (Str pk) (Str sk) Bool (Str ct)),
      SchemeInAC0 E' s d ∧ E'.Correct 0 ∧ SameSecurity E E' := by
  obtain ⟨gen, genCircuit, gen_eq⟩ := h.gen.extend .id (Renames.prod .toStr .toStr)
  obtain ⟨enc, encCircuit, enc_eq⟩ := h.enc.extend (Renames.prod .toStr .id) .toStr
  obtain ⟨dec, decCircuit, dec_eq⟩ := h.dec.eq_some_true.extend (Renames.prod .toStr .toStr) .id
  simp only [Prod.forall, Prod.map_apply, id, Function.uncurry_apply_pair] at gen_eq enc_eq dec_eq
  refine ⟨_, _, _, ⟨gen (), fun pk b => enc (pk, b), fun sk c => some (dec (sk, c))⟩,
    ⟨genCircuit, encCircuit, decCircuit.some, by simpa using h.short⟩, ?_, fun secure => ?_, fun attack => ?_⟩
  · refine correct_zero_iff.2 fun b _ memKeys _ memCipher => ?_
    obtain ⟨keys, generated, rfl⟩ := Law.mem_support_map.1 (gen_eq () ▸ memKeys)
    simp only [Prod.map_fst, enc_eq] at memCipher
    obtain ⟨c, encrypted, rfl⟩ := Law.mem_support_map.1 memCipher
    simp [dec_eq, correct_zero_iff.1 correct b keys generated c encrypted]
  · have := secure.map_wiring _ (Renames.prod .toStr .toStr).isProj
    simpa [Secure, Encryption.view, gen_eq, enc_eq] using this
  · obtain ⟨eve, ⟨C, kinds, size, depth, computes⟩, eq⟩ := (keyRecovered_iff.1 attack).extend (φ := fun keys => toStr keys.pk)
      ((Renames.toStr (X := PK)).imp fun _ h i keys => h i keys.pk) .toStr
    refine ⟨C, kinds, size, depth, fun _ memKeys => (computes _).trans (congrArg toBits ?_)⟩
    obtain ⟨keys, generated, rfl⟩ := Law.mem_support_map.1 (gen_eq () ▸ memKeys)
    exact eq ⟨keys.1, keys.2, generated⟩

/-- If every string is a secret key, then a circuit that recovers the key computes a function on all public keys. -/
theorem KeyRecovered.exists_function [AllStrings SK] {E : Encryption PK SK Bool CT} (h : KeyRecovered E s d) :
    ∃ eve : PK → SK, HasCircuit .andOr eve s d ∧ ∀ keys ∈ E.gen.support, eve keys.1 = keys.2 :=
  let ⟨eve, circuit, eq⟩ := (keyRecovered_iff.1 h).extend (φ := KeyPair.pk) ⟨.refl _, fun _ _ => rfl⟩ .id
  ⟨eve, circuit, fun keys generated => eq ⟨keys.1, keys.2, generated⟩⟩

/-- The scheme that sends the bit in the clear. -/
def inTheClear : Encryption Unit Unit Bool Bool := ⟨.pure ((), ()), fun _ b => .pure b, fun _ c => some c⟩

theorem inTheClear_correct : inTheClear.Correct 0 := correct_zero_iff.2 (by simp [inTheClear])

theorem inTheClear_inAC0 : SchemeInAC0 inTheClear (s + 1) d where
  gen := ⟨0, by omega, fun _ => ((), ()), .wiring, fun _ => (law_const _).symm⟩
  enc := ⟨0, by omega, fun z => z.1.2, .wiring, fun _ => (law_const _).symm⟩
  dec := InAC0.some (f := Prod.snd) .wiring
  short := by simp

/-- A family that works for all large `n` can be written on strings, and completed for small `n` by sending the bit in the
clear. -/
theorem exists_family {PK SK CT : ℕ → Type} [∀ n, Bits (PK n)] [∀ n, Bits (SK n)] [∀ n, Bits (CT n)]
    (E : ∀ n, Encryption (PK n) (SK n) Bool (CT n)) (works : ∀ᶠ n in atTop, SchemeInAC0 (E n) (n + 1) d ∧ (E n).Correct 0) :
    ∃ (pk sk ct : ℕ → ℕ) (E' : Family pk sk ct), (∀ n, SchemeInAC0 (E' n) (n + 1) d) ∧ (∀ n, (E' n).Correct 0) ∧
      ∀ᶠ n in atTop, SameSecurity (E n) (E' n) := by
  obtain ⟨n₀, works⟩ := eventually_atTop.1 works
  have each n : ∃ (pk sk ct : ℕ) (E' : Encryption (Str pk) (Str sk) Bool (Str ct)),
      SchemeInAC0 E' (n + 1) d ∧ E'.Correct 0 ∧ (n₀ ≤ n → SameSecurity (E n) E') := by
    by_cases large : n₀ ≤ n
    · simpa only [large, forall_const] using exists_scheme_on_strings (works n large).1 (works n large).2
    · obtain ⟨_, _, _, E', circuits, correct, -⟩ :=
        exists_scheme_on_strings (inTheClear_inAC0 (s := n) (d := d)) inTheClear_correct
      exact ⟨_, _, _, E', circuits, correct, (absurd · large)⟩
  choose pk sk ct E' circuits correct same using each
  exact ⟨pk, sk, ct, E', circuits, correct, eventually_atTop.2 ⟨n₀, same⟩⟩

end ConstantDepthEncryption
