import Proof.SymbolTwinSound
import Proof.SymbolText.Parts
import Proof.SymbolText.One384
import Proof.SymbolText.One521
import Proof.SymbolText.Two384
import Proof.SymbolText.Two521
import Proof.SymbolText.Inverse384
import Proof.SymbolText.Inverse521

/-! # The text of code/c/symbol.c computes the model -/
namespace Symbol.Twin
open NistP.Edge NistP.Edge.Sym Isa.Sym

variable {P : Program} {X : Outside}

theorem holds {sums u twin} (hs : ∀ v ∈ sums, Sum.Holds P X M v) (e : agree P sums u twin = true)
    (ht : ∀ σ x, Good M σ (twin x) fun y => y.map (den σ) = meaning u.id (x.map (den σ))) : u.Holds P X M :=
  fun _ _ _ ld I pw _ => agree_sound hs (.of e) ht ld I pw

theorem updateAll_good (c : Bool) (k : Nat) (hk : 4 ≤ k) (σ) (x : List SV) : Good M σ (updateAll c k x) fun y =>
    y.map (den σ) = updated c (((x.map (den σ)).length - k) / 2) (x.map (den σ)) :=
  .check' fun l => (update_good c _ x).mono fun _ h => by
    have := Nat.le_of_ble_eq_true l
    rw [List.length_map]; exact h (by omega)

theorem step_holds : once.Holds text X M :=
  holds (sums := []) (fun _ h => nomatch h) agree_step fun _ _ => (block_good _ _).mono fun _ h => h.trans (stepE_eval _)

theorem returns_step (w : Regs) : Returns once w.words (step w).words :=
  fun _ _ _ ld I pw => step_holds _ _ w.words ld I pw fun _ h => nomatch h

theorem holds_of_gives (h : ∀ w : Regs, Gives P X once w.words (step w).words) : once.Holds P X M := by
  intro m args x ld I pw _
  have l : x.length = 5 := by
    match args, I with
    | [_], ⟨_, _, _, _, e, _, _, _, _, l, _, x, r⟩ => cases e; cases r; rw [x, List.append_nil]; exact l
  match x, l with
  | [a, g, c, s, t], _ => exact h ⟨a, g, c, s, t⟩ m args ld I pw

theorem parts_hold (h : small P = true ∧ exact P = true ∧ modulo P = true) (step : once.Holds P X M) :
    ∀ v ∈ parts, Sum.Holds P X M v := by
  simp only [small, exact, modulo, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨s, e, m⟩ := h
  have none : ∀ v ∈ [], Sum.Holds P X M v := fun _ h => nomatch h
  have fold : uFold.Holds P X M := holds none s.1.1 fun _ _ => block_good _ _
  have f : ∀ v ∈ [uFold], Sum.Holds P X M v := by simpa using fold
  have m' : ∀ n ∈ [7, 9], (uModulo n).Holds P X M := fun n h => holds f (m n h) (updateAll_good true 18 (by decide))
  simp only [parts, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map]
  exact ⟨⟨step, fold, holds none s.1.2 fun _ _ => block_good _ _, holds none s.2 fun _ _ => block_good _ _,
    m' 7 (by decide), m' 9 (by decide), none⟩, fun n h => holds f (e n h) (updateAll_good false 4 (by decide))⟩

theorem text_parts : ∀ v ∈ parts, Sum.Holds text X M v := parts_hold agree_text step_holds
theorem frame_parts (h : ∀ w : Regs, Gives frame X once w.words (step w).words) : ∀ v ∈ parts, Sum.Holds frame X M v :=
  parts_hold agree_frame (holds_of_gives h)

variable (hs : ∀ v ∈ parts, Sum.Holds P X M v) {F : Field} (hF : F = P384 ∨ F = P521) {f : String} {n : Nat}
include hs hF

theorem gives_one (e : Agrees P parts (one f n) fun x => do pure [← isSquare F x]) (x) :
    Gives P X (one f n) x [Symbol.isSquare x F] := fun _ _ =>
  agree_sound (r := fun x => [Symbol.isSquare x F]) hs e
    fun _ x => (isSquare_good hF x).bind' fun _ => .pure' fun h => by rw [← h]; rfl

theorem gives_two (e : Agrees P parts (two f n) fun x => do pure [← isSquare F (x.take n), ← isSquare F (x.drop n)])
    {x : List Word} (hx : x.length = n) (y) : Gives P X (two f n) (x ++ y) [(isSquare2 x y F).1, (isSquare2 x y F).2] := by
  have : Gives P X (two f n) (x ++ y) _ := fun _ _ =>
    agree_sound (r := fun x => [Symbol.isSquare (x.take n) F, Symbol.isSquare (x.drop n) F]) hs e
      fun _ x => (isSquare_good hF _).bind' fun _ => (isSquare_good hF _).bind' fun _ => .pure' fun h2 h1 => by
        rw [← List.map_take, ← List.map_drop, ← h1, ← h2]; rfl
  rwa [List.take_left' hx, List.drop_left' hx] at this

theorem gives_inverse (e : Agrees P parts (inverse f n) (invertIsSquare F)) (x) :
    Gives P X (inverse f n) x ((Symbol.invertIsSquare x F).2 ++ [(Symbol.invertIsSquare x F).1]) := fun _ _ =>
  agree_sound (r := fun x => (Symbol.invertIsSquare x F).2 ++ [(Symbol.invertIsSquare x F).1]) hs e fun _ => invert_good hF

omit hs
theorem returns_one (e : Agrees text parts (one f n) fun x => do pure [← isSquare F x]) (x) :
    Returns (one f n) x [Symbol.isSquare x F] := fun _ => gives_one text_parts hF e x
theorem returns_two (e : Agrees text parts (two f n) fun x => do pure [← isSquare F (x.take n), ← isSquare F (x.drop n)])
    {x : List Word} (hx : x.length = n) (y) : Returns (two f n) (x ++ y) [(isSquare2 x y F).1, (isSquare2 x y F).2] :=
  fun _ => gives_two text_parts hF e hx y
theorem returns_inverse (e : Agrees text parts (inverse f n) (invertIsSquare F)) (x) :
    Returns (inverse f n) x ((Symbol.invertIsSquare x F).2 ++ [(Symbol.invertIsSquare x F).1]) :=
  fun _ => gives_inverse text_parts hF e x

end Symbol.Twin
