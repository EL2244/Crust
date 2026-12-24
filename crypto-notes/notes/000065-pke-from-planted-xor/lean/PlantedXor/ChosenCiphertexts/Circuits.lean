import PlantedXor.ChosenCiphertexts.Simulation
import Shared.Complexity.PolyTime.Tactic
import Shared.Cryptography.Efficient
import Shared.Cryptography.Pseudorandom.OracleCircuits
import Shared.Cryptography.Spaces

/-! # The two tests are small circuits when the attacker is one -/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter Shared

section
variable {X Y Q R : Type} [Bits X] [Bits Y] [Bits Q] [Bits R] [Faithful Q] {s : ℕ}

/-- The questions of a circuit are on its wires, at most one for each gate. -/
theorem questions_on_wires {W : Set ((Q → R) → X → F2)} (h : OracleWires s W) :
    ∃ asked : List ((Q → R) → X → Q), asked.length ≤ s ∧ (∀ c ∈ asked, ∀ i, (fun O x => bit i (c O x)) ∈ W) ∧
      ∀ O O' x, (∀ c ∈ asked, O' (c O x) = O (c O x)) → ∀ w ∈ W, w O' x = w O x := by
  induction h with
  | start => exact ⟨[], le_rfl, by simp, by rintro O O' x - _ ⟨w, -, rfl⟩; rfl⟩
  | gate op _ left right ih =>
    obtain ⟨asked, few, wires, same⟩ := ih
    refine ⟨asked, few.trans (Nat.le_succ _), fun c mem i => Or.inr (wires c mem i), ?_⟩
    rintro O O' x agree w (rfl | mem)
    exacts [congrArg₂ op (same O O' x agree _ left) (same O O' x agree _ right), same O O' x agree w mem]
  | query c j _ read ih =>
    obtain ⟨asked, few, wires, same⟩ := ih
    refine ⟨c :: asked, Nat.succ_le_succ few,
      List.forall_mem_cons.2 ⟨fun i => Or.inr (read i), fun c mem i => Or.inr (wires c mem i)⟩, fun O O' x agree => ?_⟩
    obtain ⟨last, earlier⟩ := List.forall_mem_cons.1 agree
    rintro w (rfl | mem)
    · have question : c O' x = c O x := Faithful.inj (funext fun i => same O O' x earlier _ (read i))
      simp only [question, last]
    · exact same O O' x earlier w mem

/-- So a slightly larger circuit lists them. -/
theorem exists_questions [Nonempty Q] [Faithful Y] {A : (Q → R) → X → Y} (h : HasOracleCirc A s) :
    ∃ asked : (Q → R) → X → Fin s → Q, HasOracleCirc asked (s * s) ∧ Asks A fun O x => List.ofFn (asked O x) := by
  obtain ⟨blank⟩ := ‹Nonempty Q›
  obtain ⟨s', le, W, circuit, output⟩ := h
  obtain ⟨asked, few, wires, same⟩ := questions_on_wires circuit
  refine ⟨fun O x i => asked.getD i (fun _ _ => blank) O x, (HasOracleCirc.pi (S := s) fun i => ?_).mono (by simp),
    fun O O' x agree => Faithful.inj (funext fun j => same O O' x (fun c mem => agree _ ?_) _ (output j))⟩
  · obtain lt | ge := lt_or_ge i.val asked.length
    · rw [List.getD_eq_getElem _ _ lt]
      exact ⟨s', le, W, circuit, wires _ (List.getElem_mem lt)⟩
    · rw [List.getD_eq_default _ _ ge]
      exact (IsProj.const blank).hasCirc.hasOracleCirc
  · obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem mem
    exact List.mem_ofFn.2 ⟨⟨i, by omega⟩, by simp [lt]⟩

end

variable {V : ℕ → Type} [∀ n, Coded (V n)] {p c : ℕ → ℕ}

/-- The player runs in polynomial time. -/
structure Player.IsEfficient (S : ∀ n, Player (V n) (Str (p n)) (Str n) (Str (c n))) : Prop where
  keyLength : PTime enc p
  length : PTime enc c
  publicKey : PTime (ext enc V) fun x => (S x.1).publicKey x.2
  decrypt : PTime (ext enc fun n => V n × Str (c n)) fun x => (S x.1).decrypt x.2.1 x.2.2
  challenge : PTime (ext enc fun n => V n × Str n) fun x => (S x.1).challenge x.2.1 x.2.2
  authentic : PTime (ext enc fun n => V n × Str (c n)) fun x => (S x.1).authentic x.2.1 x.2.2

variable [∀ n, Bits (V n)] [∀ n, Coded (Idx (V n))] {SK : ℕ → Type} {S : ∀ n, Player (V n) (Str (p n)) (Str n) (Str (c n))}
  {E : ∀ n, Encryption (Str (p n)) (SK n) (Str n) (Str (c n))} {real ideal : ∀ n, Law (V n)}

/-- A circuit whose oracle is answered by the player is an ordinary circuit on the view. -/
theorem Player.IsEfficient.polySize_call (hS : Player.IsEfficient S) (hV : PSpace enc V) {X Y : ℕ → Type} [∀ n, Bits (X n)]
    [∀ n, Bits (Y n)] {A : ∀ n, (Str (c n) → Option (Str n)) → X n → Y n} {s : ℕ → ℕ} (hA : ∀ n, HasOracleCirc (A n) (s n))
    (hs : PolyBounded s) {x : ∀ n, V n → X n} (hx : PolySize x) : PolySize fun n v => A n ((S n).decrypt v) (x n v) := by
  have length := hS.length
  obtain ⟨d, hd, decrypt⟩ :=
    (efficient_iff (f := fun n (x : V n × Str (c n)) => (S n).decrypt x.1 x.2) |>.2 hS.decrypt).polySize
  exact PolySize.comp (g := fun n (y : V n × X n) => A n ((S n).decrypt y.1) y.2) (f := fun n v => (v, x n v))
    ⟨_, hs.mul (hd.add (.const 1)), fun n => (hA n).hasCirc (decrypt n)⟩ (.prodMk (.of_isProj fun _ => .id) hx)

/-- **Security against circuits.** -/
theorem cca_of_simulates (h : ∀ n, (S n).Simulates (E n) (real n) (ideal n) (1 / 2 ^ n)) (hS : Player.IsEfficient S)
    (hV : PSpace enc V) (alike : Indistinguishable real ideal) : Polynomially fun n => (E n).CCA := by
  intro d
  -- At each length take an attacker that succeeds, if there is one.
  have worst (n : ℕ) : ∃ (σ : ℕ) (choose : _ → Str (p n) → _ × Str σ) (guess : _),
      HasOracleCirc choose (n ^ d) ∧ HasOracleCirc guess (n ^ d) ∧
      (|((E n).ccaGame choose guess 0).pr (· = 1) - ((E n).ccaGame choose guess 1).pr (· = 1)| ≤ 1 / (n ^ d : ℕ) →
        (E n).CCA (n ^ d) (1 / (n ^ d : ℕ))) := by
    by_contra none
    refine none ⟨0, fun _ _ => 0, fun _ _ => 0, (IsProj.const _).hasCirc.hasOracleCirc,
      (IsProj.const _).hasCirc.hasOracleCirc, fun _ σ choose guess first second => ?_⟩
    exact not_not.1 fun wins => none ⟨σ, choose, guess, first, second, fun le => absurd le wins⟩
  choose σ first second hfirst hsecond worst using worst
  choose early hearly asks_early using fun n => exists_questions (hfirst n)
  choose late hlate asks_late using fun n => exists_questions (hsecond n)
  obtain ⟨keyLength, length, hkey, -, hchallenge, hauthentic⟩ := id hS
  have size := PolyBounded.id.pow d
  have view : PolySize fun n (v : V n) => v := .of_isProj fun _ => .id
  have key : PolySize fun n => (S n).publicKey := (efficient_iff.2 hkey).polySize
  have chosen := hS.polySize_call hV hfirst size key
  have challenge (b : F2) :=
    (efficient_iff (f := fun n (x : V n × Str n) => (S n).challenge x.1 x.2) |>.2 hchallenge).polySize.comp
      (view.prodMk (.comp (.of_isProj (f := fun n (x : (F2 → Str n) × Str (σ n)) => x.1 b) fun _ =>
        (IsProj.apply b).comp IsProj.id.fst) chosen))
  have input (b : F2) := (PolySize.comp (.of_isProj fun _ => IsProj.id.snd) chosen).prodMk (challenge b)
  have forgery : PolySize fun n (x : (V n × Str (c n)) × (Fin (n ^ d) → Str (c n)) × (Fin (n ^ d) → Str (c n))) =>
      (S n).forgery x.1.1 x.1.2 (List.ofFn x.2.1) (List.ofFn x.2.2) := Efficient.polySize (efficient_iff.2 (by polytime))
  have fooled {test : ∀ n, V n → F2} (small : PolySize test) :
      Negligible fun n => advantage (fun v => (Law.pure ()).map fun _ => test n v) (real n) (ideal n) :=
    (indistinguishable_iff_negligible.1 alike test small).trans_abs_le fun _ => (abs_abs _).le
  have secure := negligible_of_simulates h (fun _ => .pure ()) (fun n _ => ⟨_, _, _, _, asks_early n, asks_late n⟩) size
    (fun _ _ _ _ => ⟨List.length_ofFn.le, List.length_ofFn.le⟩)
    (fun b => fooled (hS.polySize_call hV hsecond size (input b)))
    (fun b => fooled (forgery.comp ((view.prodMk (challenge b)).prodMk
      ((hS.polySize_call hV hearly (size.mul size) key).prodMk (hS.polySize_call hV hlate (size.mul size) (input b))))))
  exact (secure.abs_le_inv_pow d).mono fun n le => worst n (by rw [Nat.cast_pow]; exact le)

end PlantedXor
