import ParityInterpolation.Definitions
import Shared.Complexity.Machines.Time
import Shared.Complexity.PolyTime.Binary.Int

/-!
# Machines with oracles, and the bound `quasipoly`

The main fact is that an oracle that can be computed in polynomial time can be built into the machine.
-/

noncomputable section

namespace ParityInterpolation

open Complexity

variable {α : Type} {e : α → Tree}

/-! ## The bound -/

theorem quasipoly_eq (c S ℓ : ℕ) : quasipoly c S ℓ = (2 ^ S.log2 ^ 8 * (ℓ + 2)) ^ c := by
  rw [quasipoly, mul_pow, pow_mul']

theorem pow_le_quasipoly (c S ℓ : ℕ) : (ℓ + 2 ^ S.log2 ^ 8 + 1) ^ c ≤ quasipoly c S ℓ := by
  rw [quasipoly_eq]
  have := Nat.two_pow_pos (S.log2 ^ 8)
  generalize 2 ^ S.log2 ^ 8 = T at this ⊢
  exact Nat.pow_le_pow_left (by nlinarith) c

/-- A polynomial in `S`, `ℓ` and `2 ^ log⁸ S` is at most `quasipoly c S ℓ`. -/
theorem exists_quasipoly {S ℓ t : α → ℕ} (h : PBound (fun a => enc (S a, ℓ a, 2 ^ (S a).log2 ^ 8)) t) :
    ∃ c, ∀ a, t a ≤ quasipoly c (S a) (ℓ a) := by
  let B (a : α) := 2 ^ (S a).log2 ^ 8 * (ℓ a + 2)
  have self : PBound (fun a => enc (B a)) B := PTime.pbound PTree.self
  have twice (a) : 2 ^ (S a).log2 ^ 8 * 2 ≤ B a := Nat.mul_le_mul_left _ (Nat.le_add_left ..)
  have length (a) : ℓ a + 2 ≤ B a := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have size (a) : S a ≤ B a := (Nat.lt_log2_self.le.trans
    (Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right two_pos (Nat.le_self_pow (by decide) _)))).trans (twice a)
  simp only [quasipoly_eq]
  exact PBound.exists_le_pow (n := B) (h.pull_of_size id ((self.of_le size).size_enc_nat.pair
    ((self.of_le fun a => Nat.le_of_add_right_le (length a)).size_enc_nat.pair
      (self.of_le fun a => (Nat.le_mul_of_pos_right _ two_pos).trans (twice a)).size_enc_nat))) fun a =>
        Nat.le_of_add_left_le (length a)

/-! ## Oracles -/

variable {X Y Q A : Type} [Coded X] [Coded Y] [Coded Q] [Coded A] {M : TuringMachine}

section

variable {O : Q → Option A} {x : X} {y y' : Y} {known : List (Q × A)} {t t' : ℕ}

theorem OutputsWith.mono (h : OutputsWith M O x y known t) (le : t ≤ t') : OutputsWith M O x y known t' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' le
  cases h with
  | stop out => exact .stop (out.mono le)
  | ask out answer rest => exact add_assoc k _ _ ▸ .ask (out.mono (Nat.le_add_left _ k)) answer rest

/-- The machine and the oracle determine the output. -/
theorem OutputsWith.unique (h : OutputsWith M O x y known t) (h' : OutputsWith M O x y' known t') : y = y' := by
  induction h generalizing t' with
  | stop out => cases h' with
    | stop out' => exact Sum.inr.inj (encode_injective (out.unique out'))
    | ask out' => exact nomatch encode_injective (out.unique out')
  | ask out answer _ ih => cases h' with
    | stop out' => exact nomatch encode_injective (out.unique out')
    | ask out' answer' rest =>
      obtain rfl := Sum.inl.inj (encode_injective (out.unique out'))
      obtain rfl := Option.some.inj (answer.symm.trans answer')
      exact ih rest

/-- The runs of the machine, one after the other. Once it has its output, nothing changes. -/
theorem OutputsWith.exists_runs {answer : Q → A} (agrees : ∀ q a, O q = some a → answer q = a)
    (h : OutputsWith M O x y known t) :
    ∃ (state : ℕ → List (Q × A)) (reply : ℕ → Q ⊕ Y), state 0 = known ∧ ∀ i,
      M.Outputs (encode (x, state i)) (encode (reply i)) t ∧ (t ≤ i → reply i = .inr y) ∧
      state (i + 1) = state i ++ (reply i).elim (fun q => [(q, answer q)]) fun _ => [] := by
  induction h with
  | @stop known _ out => exact ⟨fun _ => known, fun _ => .inr y, rfl, fun _ => ⟨out, fun _ => rfl, by simp⟩⟩
  | @ask known q a t t' out answered _ ih =>
    obtain ⟨state, reply, start, runs⟩ := ih
    have pos : 0 < t := (codeLength_pos _).trans_le out.length_le
    refine ⟨fun | 0 => known | i + 1 => state i, fun | 0 => .inl q | i + 1 => reply i, rfl, ?_⟩
    rintro (_ | i)
    · exact ⟨out.mono (Nat.le_add_right ..), by omega, by simp [start, agrees q a answered]⟩
    · exact ⟨(runs i).1.mono (Nat.le_add_left ..), fun le => (runs i).2.1 (by omega), (runs i).2.2⟩

end

/-- **An oracle can be replaced by an algorithm.** Polynomial time with an oracle that is computed in polynomial time is
polynomial time. -/
theorem ptime_of_outputsWith {O : α → Q → Option A} {answer : α → Q → A} {x : α → X} {y : α → Y} {t : α → ℕ}
    (h : ∀ a, OutputsWith M (O a) (x a) (y a) [] (t a)) (agrees : ∀ a q r, O a q = some r → answer a q = r)
    (hanswer : PTime (ext e fun _ => Q) fun p => answer p.1 p.2) (hx : PTime e x) (ht : PBound e t) : PTime e y := by
  obtain ⟨T, hT, le⟩ := ht.exists_ptime
  choose state reply start runs using fun a => ((h a).mono (le a)).exists_runs (agrees a)
  obtain ⟨b, hb, short⟩ := PBound.uniform (m := fun a q => (enc (q, answer a q)).size) (PTime.var.pair hanswer).size hT.pbound
  have grows (a : α) (i : ℕ) : (enc (state a i)).size ≤ i * (b a + 1) + 1 := by
    induction i with
    | zero => rw [start]; exact Nat.le_add_left 1 _
    | succ i ih =>
      obtain ⟨out, -, next⟩ := runs a i
      rw [next, Nat.succ_mul]
      generalize reply a i = r at out
      obtain q | _ := r
      · have asked : 1 + (enc q).size + 1 ≤ T a := (codeLength_eq (.inl q : Q ⊕ Y)).ge.trans out.length_le
        have := short a q (by omega)
        have := size_enc_append (state a i) [(q, answer a q)]
        have : (enc [(q, answer a q)]).size = (enc (q, answer a q)).size + 2 := rfl
        rw [Sum.elim_inl]
        omega
      · rw [Sum.elim_inr, List.append_nil]
        omega
  have last : PTime e fun a => state a (T a) := by
    refine .trajectory (σ := state) hT (PTime.nil.congr start) ((hT.pbound.mul (hb.add (.const 1))).add (.const 1))
      (fun a i hi => (grows a i).trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ hi))) ?_
    let code (p : Σ a, Fin (T a)) : Tree := .node (ext e (fun a => Fin (T a)) p) (enc (state p.1 p.2))
    have parameters : PTree code fun p => e p.1 := PTree.self.fst.fst
    have known : PTime code fun p => state p.1 p.2 := PTree.self.snd
    have run : PTime code fun p => reply p.1 p.2 := .of_encode <| TuringMachine.ptime_of_outputs
      ((hx.pull Sigma.fst parameters).pair known).encode (hT.pbound.pull Sigma.fst parameters) fun p => (runs p.1 p.2).1
    exact (known.append (run.sumElim (f := fun p q => [(q, answer p.1 q)]) (g := fun _ _ => [])
      ((PTime.var.pair (hanswer.pull _ (parameters.ext_map fun _ => Q))).cons .nil) .nil)).congr fun p => (runs p.1 p.2).2.2
  have output : PTime e fun a => (.inr (y a) : Q ⊕ Y) := .of_encode <|
    TuringMachine.ptime_of_outputs (hx.pair last).encode hT.pbound
    fun a => (runs a (T a)).2.1 le_rfl ▸ (runs a (T a)).1
  exact PTree.snd output

end ParityInterpolation
