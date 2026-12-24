import Hiding.Proofs.HopInterface
import Hiding.Code.HidingLoadTest
import Validator.ValidatorProofs.Bits
/-! The load test gives Blind. -/
open Finset
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace ByteValidator
variable {R : Type} [CommRing R] {u v : ℕ → R} {m : ℕ} (h : ∀ n, n < 1600 ∨ m ≤ n → u n = v n)
include h
theorem src_off {l : List Piece} (o : offH m l = true) (k : ∀ p ∈ l, p.s + p.n ≤ 1664 ∧ 0 < p.n) (b) : (srcs l b).map u = (srcs l b).map v :=
  List.map_congr_left fun n e => by
    obtain ⟨p, a, e⟩ := List.mem_flatMap.1 e
    have := k p a
    have := List.all_eq_true.1 o p a
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    unfold Piece.src at e
    refine h n ?_
    split_ifs at e <;> simp only [List.mem_singleton, List.mem_map, List.mem_range, List.not_mem_nil] at e <;> omega
theorem sym_off (hm : m ≤ 1662) (kp) (ze c : ℕ → R) {y w} (hy : y < 28) (hw : w < 4) : Sym kp ze u c y w = Sym kp ze v c y w := by
  have e : (fun n => u (ixN n)) = fun n => v (ixN n) := funext fun n => h _ (.inl (ixN_lt n))
  have k : ∀ l z, l ≤ 8 → z < 64 → pk ze u l z = pk ze v l z := fun l z a b => sum_congr rfl fun i m => by have := mem_range.1 m; rw [h _ (by omega)]
  refine sum_congr rfl fun j m => congrArg _ ?_
  have := mem_range.1 m
  unfold symz; split
  · refine sum_congr rfl fun i m => congrArg _ ?_
    have := (by decide +kernel : ∀ y < 26, ∀ i < 8, ∀ p ∈ plane y i, p.1 < 9 ∧ p.2 < 25 ∧ (p.1 = 8 → p.2 < 8)) y ‹_› i (mem_range.1 m)
    unfold pl
    cases q : plane y i with
    | none => rfl
    | some p =>
      obtain ⟨p, l⟩ := p
      obtain ⟨a, b, d⟩ := this _ q
      simp only [Option.elim] at a b d ⊢
      interval_cases p <;> simp (disch := omega) only [view, fwd, bwd, e, h]
  · rw [k _ _ (by omega) (by omega), k _ _ (by omega) (by omega), sum_congr rfl fun t m => by have := mem_range.1 m; rw [h _ (by omega)]]
omit h
theorem Tables.blind_ok {T : Tables} (k : T.Ok) (b : T.blind = true) : Mk.Blind (T := T) := by
  simp only [blind, Bool.and_eq_true, decide_eq_true_eq, nat_all] at b
  obtain ⟨⟨⟨s, n⟩, l⟩, e⟩ := b
  have L : ∀ x h a t p (w : Fin 4), ∀ z ∈ T.tmL x h a t p w, ∀ u v c, (∀ n, n < 1600 ∨ 1621 ≤ n → u n = v n) → z.2 u c = z.2 v c := fun x h a t p w => by
    simp only [tmL, List.forall_mem_append, List.forall_mem_map]
    exact ⟨fun z m u v c q => congrArg _ (sym_off q (by omega) _ _ _ (k.tt _ _ _ z m).2.2.1 w.2), fun z m u v _ q => by
      simp only [patL, src_off q (List.all_eq_true.1 (all_get l rfl _) z m) (k.lp _)], fun z _ u v _ q => sum_congr rfl fun i m => by
      have := mem_range.1 m; rw [q _ (by omega)]⟩
  have X := fun i z m => Bool.and_eq_true_iff.1 (List.all_eq_true.1 (all_get e rfl i) z m)
  refine ⟨fun a p b q r => by rw [← s a p, r, s b q], ?_, ?_⟩ <;> rintro x (⟨h, a, t, p, w⟩ | i) z m
  · exact fun u v c q => L _ _ _ _ _ _ z m u v c fun n l => q n (by omega)
  · obtain ⟨y, m', rfl⟩ := List.mem_map.1 m
    exact fun u v _ q => by simp only [patX, src_off q (X _ y (List.mem_filter.1 m').1).1 (k.xp _)]
  · exact .inr fun u v c q => L _ _ _ _ _ _ z m u v c fun n l => q n (by omega)
  · obtain ⟨y, m', rfl⟩ := List.mem_map.1 m
    have := (X _ y (List.mem_filter.1 m').1).2
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.symm.imp (fun q => ⟨q.1.1, _, q.1.2, q.2⟩) fun o u v _ q => by simp only [patX, src_off (fun n l => q n (by omega)) o (k.xp _)]
end ByteValidator
#print axioms ByteValidator.Tables.blind_ok
