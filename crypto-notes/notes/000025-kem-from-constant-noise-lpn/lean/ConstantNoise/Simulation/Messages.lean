import ConstantNoise.Simulation.Inputs
import Shared.Complexity.Bits.Basic
import Shared.Probability.Part

/-! # A message input determines its message, and uniform bytes give uniform messages and inner codes -/

noncomputable section
namespace ConstantNoise
open Parameters

/-! ## The Reed–Solomon code -/

theorem points_injective {m : ℕ} (le : m ≤ 2 ^ 10) : Function.Injective fun g : Fin m => element (bin 10 g) :=
  element.injective.comp ((Complexity.binEquiv 10).injective.comp (Fin.castLE_injective le))

/-- A word of the code begins with the three given values. -/
theorem reedSolomon_first (values : Fin 3 → Str 10) (i : Fin 3) : reedSolomon values (i.castAdd 3) = values i := by
  rw [reedSolomon, Equiv.symm_apply_eq]
  exact Lagrange.eval_interpolate_at_node _ (points_injective (by norm_num)).injOn (Finset.mem_univ i)

/-! ## Reading a message input -/

theorem reread_prod {α β γ : Type} [Format α] [LawfulFormat α] [Format β] [Format γ] (a : α) (b : β) :
    (reread (a, b) : α × γ) = (a, reread b) := by
  rw [reread, ofBits_prod, reread]
  congr 1
  · exact (ofBits_eq_iff _ _).2 fun i hi => by rw [tape_prod, ite_eq_left hi]
  · exact congrArg _ (funext fun i => by simp [tape_prod])

/-- A message input gives back its h, its salt and its message. -/
theorem messageParts_messageInput (h : Str 256) (salt : Salt) (m : Message) :
    messageParts (messageInput h salt m) = (h, salt, m) := by
  have entry (v : Fin 6 → Str 32) (g : Fin 5) : (reread v : MessageBytes) g = reread (v g.castSucc) := by
    rw [reread, ofBits_array]
    exact ofBits_congr fun i hi => tape_array v g.castSucc (j := i) hi
  have parts (t : Str 20) (y : Str 10) :
      (reread (reread (reread (t, y) : Symbol) : Str 32) : Str 20 × Str 10 × Str 2) = (t, reread y) := by
    rw [reread, tape_reread (by simp), tape_reread (by simp)]
    exact reread_prod t y
  have first (y : Str 10) : (reread y : Str 10 × Str 2).1 = y := reread_self y
  have whole : (reread (messageInput h salt m) : Str 256 × Salt × MessageBytes) =
      (h, salt, reread fun g => (reread (symbols m g) : Str 32)) := by
    rw [messageInput, reread, tape_reread (by simp), ← reread, reread_prod, reread_prod]
  simp only [messageParts, whole, messageOf, entry, symbols, parts, first, Fin.snoc_castSucc]
  exact congrArg (fun upper => (h, salt, m.1, upper)) (funext (reedSolomon_first m.2))

theorem messageInput_inj {h h' : Str 256} {salt salt' : Salt} {m m' : Message} :
    messageInput h salt m = messageInput h' salt' m' ↔ h = h' ∧ salt = salt' ∧ m = m' := by
  refine ⟨fun e => ?_, fun ⟨a, b, c⟩ => by rw [a, b, c]⟩
  simpa only [messageParts_messageInput, Prod.mk.injEq] using congrArg messageParts e

/-! ## Uniform values -/

theorem card_strings (l : ℕ) [inst : Fintype (Str l)] : Fintype.card (Str l) = 2 ^ l := by
  rw [Subsingleton.elim inst Pi.instFintype, Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem card_messages : Fintype.card Message = 2 ^ 130 := by
  rw [Fintype.card_prod, Fintype.card_fun, card_strings, Fintype.card_fun, card_strings]
  norm_num

theorem pr_string_eq {l : ℕ} (x : Str l) : (unif (Str l)).pr (· = x) = 1 / 2 ^ l := by
  rw [pr_unif_eq, card_strings]
  norm_num

/-- Encaps draws a uniform message. -/
theorem law_messageOf : law messageOf = unif Message :=
  law_of_surjective (.mk' messageOf fun _ _ => rfl) fun m =>
    ⟨fun g => (m.1 g, Fin.append m.2 (0 : Fin 2 → Str 10) g, 0), Prod.ext rfl (funext (Fin.append_left m.2 (0 : Fin 2 → Str 10)))⟩

/-- A map that keeps the uniform law also keeps it when it is applied to each entry of an array. -/
theorem law_entries {α β : Type} (I : Type) [Finite I] [Finite α] [Nonempty α] [Finite β] [Nonempty β] {f : α → β}
    (h : law f = unif β) : (law fun (x : I → α) i => f (x i)) = unif (I → β) := by
  rw [law_pi_eq_pi fun _ : I => f, h, unif_fun]

theorem codePlace_injective : Function.Injective fun p : Fin L × Fin 64 => codePlace p.1 p.2 := by
  rintro ⟨j, r⟩ ⟨j', r'⟩ e
  have block : j.divNat = j'.divNat := congrArg (·.1.1) e
  have high := congrArg (·.1.2.val) e
  have low : (64 * j.modNat.val + r.val) % 42 = (64 * j'.modNat.val + r'.val) % 42 := congrArg (·.2.val) e
  simp only [codePlace_block] at high
  have place : j.modNat = j'.modNat := by omega
  exact Prod.ext (finProdFinEquiv.symm.injective (Prod.ext block place)) (show r = r' by omega)

/-- Uniform hash blocks give a uniform inner code, because each of its vectors is read from a place of its own. -/
theorem law_innerCodeOf : law innerCodeOf = unif InnerCode := by
  rw [← law_entries (Fin L) (law_entries (Fin 64) (law_reread (α := Str 32) (β := Symbol) (by simp))),
    ← law_equiv (Equiv.curry _ _ _), ← law_equiv (Equiv.curry (Fin L) (Fin 64) (Str 32)),
    ← law_comp (law_restrict (Ω := Str 32) codePlace_injective)]
  rfl

end ConstantNoise
