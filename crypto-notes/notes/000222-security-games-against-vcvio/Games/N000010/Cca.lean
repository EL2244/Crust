import Frm.GameSecEx
import Games.Layer.Cca
import Games.Layer.Coins
import Games.Rational.Problems
/-! The game `Frm.Sec.cca` of note 000010 versus the standard IND-CCA game. -/
open Sylvanite Classical Games.Rational
open Frm hiding run
namespace Games.N000010
variable {K Pb C M HX HY : Type}

/-- Programs with dice that ask the hash function and for decryptions. -/
abbrev Opens (HX HY C M : Type) := Dice (HX ⊕ C) (SumR (fun _ => HY) fun _ => Option M)
abbrev Guesser (HX HY C M : Type) := Prog (HX ⊕ C ⊕ M × M) (HY ⊕ Option M ⊕ C) Bool

/-- After the challenge `c`: the answer is false once `c` is to be decrypted. -/
noncomputable def second (c : C) : Guesser HX HY C M → Opens HX HY C M Bool
  | .ret g => .pure g
  | .ask (.inl x) k => .query (.inl x) fun y => second c (k (.inl y))
  | .ask (.inr (.inl d)) k => if d = c then .pure false else .query (.inr d) fun m => second c (k (.inr (.inl m)))
  | .ask (.inr (.inr _)) k => second c (k (.inr (.inr c)))
  | .coin d k => roll (fun b => second c (k b)) (.pure false) d.atoms 1
/-- Up to the challenge: the messages and the rest of the run. `l` lists the ciphertexts that were decrypted. -/
noncomputable def first (m₀ : M) : Guesser HX HY C M → List C → Opens HX HY C M (M × M × (C → Opens HX HY C M Bool))
  | .ret g, _ => .pure (m₀, m₀, fun _ => .pure g)
  | .ask (.inl x) k, l => .query (.inl x) fun y => first m₀ (k (.inl y)) l
  | .ask (.inr (.inl d)) k, l => .query (.inr d) fun m => first m₀ (k (.inr (.inl m))) (d :: l)
  | .ask (.inr (.inr q)) k, l => .pure (q.2, q.1, fun c => if c ∈ l then .pure false else second c (k (.inr (.inr c))))
  | .coin d k, l => roll (fun b => first m₀ (k b) l) (.pure (m₀, m₀, fun _ => .pure false)) d.atoms 1

variable (F : Alg K Pb C (Option M) HX HY) (enc : Pb → M → Prog HX HY C) (k₀ : Pb × K) (c₀ : C)

/-- The scheme with dice. -/
noncomputable def cipher : Cipher HX (fun _ => HY) M Pb K C where
  keygen := dice (toDice (fun _ => id) k₀ (.coin F.gen fun k => .ret (F.pub k, k)))
  encrypt p m := dice (toDice (fun _ => id) c₀ (enc p m))
  decrypt k c := dice (toDice (fun _ => id) none (F.eval k c))

variable (u : List HY) (hu : u ≠ []) (he : ∀ p m, Total (enc p m)) (hd : ∀ k c, Total (F.eval k c)) (k : K) (b : Bool)

set_option quotPrecheck false
local notation "φ" => List.map fun e : HX × HY => (Sigma.mk e.1 e.2 : Σ _ : HX, HY)
local notation "O" => ro fun _ : HX => entry u hu
local notation "G" => Sec.cca F.pub enc
local notation "won" => fun r : (Bool × List C × Option ((M × M) × C)) × Table HX HY => ENNReal.ofReal (ind (r.1.1 && !decide (Sec.Void G r.1.2.2 (· ∈ r.1.2.1))) : ℚ)
local notation "bit" => fun r : Bool × Log HX fun _ => HY => ENNReal.ofReal (ind r.1 : ℚ)

theorem mean_zero {α : Type} (d : Skel.Dist α) : mean d (fun _ => 0) = 0 := by simp [mean]
theorem Ex_const {α : Type} (p : PMF α) (a) : Ex p (fun _ => a) = a := by simp [Ex, ENNReal.tsum_mul_right]

theorem void_some (q c) (l : List C) : Sec.Void G (some (q, c)) (· ∈ l) ↔ c ∈ l :=
  ⟨fun ⟨_, _, _, e, x, m⟩ => by cases e; exact x ▸ m, fun h => ⟨q, c, c, rfl, rfl, h⟩⟩
theorem void_none (l : List C) : ¬ Sec.Void G none (· ∈ l) := nofun
theorem Ex_false {Q τ : Type} {R : Q → Type} (h : ∀ q : Q, τ → PMF (R q × τ)) (t) :
    Ex ((dice (.pure false : Dice Q R Bool)).run h t) (fun r => ENNReal.ofReal (ind r.1 : ℚ)) = 0 := by
  simp [dice, Comp.run, Rational.Ex_pure, ind]

include hd in
theorem second_eq (q c) (B : Guesser HX HY C M) (l τ) :
    mean ((B.via (Sec.oracles G F k b) (l, some (q, c))).run (lazy u) τ) won =
      if c ∈ l then 0 else Ex ((dice (second c B)).run (fun x => ((cipher F enc k₀ c₀).opener k (some c) x).run O) (φ τ)) bit := by
  have L := lazy_answers (x := True) (Q := HX) u hu
  induction B generalizing l τ with
  | ret g => by_cases h : c ∈ l <;> simp [via, run, mean_pure, second, dice, Comp.run, Rational.Ex_pure, void_some, h, ind]
  | ask x n ih =>
    rcases x with x | d | q' <;>
      simp only [via, Sec.oracles, Sec.once, Comp.call, Skel.Prog.map, Skel.Prog.bind, mean_run_bind, run, mean_bind, mean_pure, ih, second]
    · split
      · exact mean_zero _
      · simp only [dice, Comp.run, Cipher.opener, Comp.ask, Rational.Ex_bind, Rational.Ex_pure]
        exact (L τ x fun r => Ex ((dice (second c (n (.inl r.1)))).run _ r.2) bit).eq trivial
    · by_cases h : c ∈ l
      · simp [h, mean_zero]
      by_cases e : d = c
      · simp [e, h, mean_zero, dice, Comp.run, Rational.Ex_pure, ind]
      simp only [List.mem_cons, Ne.symm e, h, or_self, if_false, e, dice, Comp.run, Cipher.opener, Option.some.injEq, Rational.Ex_bind]
      exact (toDice_plays _ none _ (fun _ => hd k d) _ _ _ _ _ L τ fun r => Ex ((dice (second c (n (.inr (.inl r.1))))).run _ r.2) bit).eq trivial
  | coin d n ih =>
    simp only [via, run, mean_bind, ih, second]
    split
    · exact mean_zero _
    · exact (roll_le (S := ⟨HX ⊕ C, _⟩) _ _ _ (fun b => second c (n b)) _ d).eq (.inr (Ex_false ..))

include hd he in
theorem first_eq (m₀) (B : Guesser HX HY C M) (l τ) : let X := cipher F enc k₀ c₀
    mean ((B.via (Sec.oracles G F k b) (l, none)).run (lazy u) τ) won =
      Ex ((dice (first m₀ B l)).run (fun x => (X.opener k none x).run O) (φ τ)) fun o =>
        Ex ((X.encrypt (F.pub k) (if b then o.1.1 else o.1.2.1)).run O o.2) fun c =>
          Ex ((dice (o.1.2.2 c.1)).run (fun x => (X.opener k (some c.1) x).run O) c.2) bit := by
  have L := lazy_answers (x := True) (Q := HX) u hu
  intro X
  induction B generalizing l τ with
  | ret g => simp [via, run, mean_pure, first, dice, Comp.run, Rational.Ex_pure, void_none, Ex_const]
  | ask x n ih =>
    rcases x with x | d | q <;>
      simp only [via, Sec.oracles, Sec.once, Comp.call, Skel.Prog.map, Skel.Prog.bind, mean_run_bind, run, mean_bind, mean_pure, ih, first,
        dice, Comp.run, Cipher.opener, Comp.ask, Rational.Ex_bind, Rational.Ex_pure, second_eq F enc k₀ c₀ u hu hd]
    · exact (L τ x fun r => Ex ((dice (first m₀ (n (.inl r.1)) l)).run _ r.2) _).eq trivial
    · exact (toDice_plays _ none _ (fun _ => hd k d) _ _ _ _ _ L τ fun r => Ex ((dice (first m₀ (n (.inr (.inl r.1))) (d :: l))).run _ r.2) _).eq trivial
    · refine Eq.trans (congrArg _ (funext fun r => ?_)) ((toDice_plays _ c₀ _ (fun _ => he _ _) _ _ _ _ _ L τ _).eq trivial)
      split <;> simp [*, X, Comp.run, dice, Rational.Ex_pure, ind]
  | coin d n ih =>
    simp only [via, run, mean_bind, ih, first]
    refine (roll_le (S := ⟨HX ⊕ C, _⟩) _ _ _ (fun b => first m₀ (n b) l) _ d).eq (.inr ?_)
    simp [dice, Comp.run, Rational.Ex_pure, ind, Ex_const]

include hd he in
/-- Every adversary of the note is an adversary with dice in the standard game that answers true equally often, for either bit. -/
theorem cca_eq (hg : F.gen.mass = 1) (m₀) (B : Pb → Guesser HX HY C M) :
    ENNReal.ofReal ((Sec.cca F.pub enc).single F u B b : ℚ) = rom (fun _ => entry u hu)
      ((cipher F enc k₀ c₀).cca (fun p => dice (first m₀ (B p) [])) (fun t c => dice (t c)) b) true := by
  have L := lazy_answers (x := True) (Q := HX) u hu
  simp only [apply_true, rom, Cipher.cca, Rational.Ex_map, run_bind, Rational.Ex_bind, run_subst]
  refine Eq.trans ?_ ((toDice_plays _ k₀ (.coin F.gen fun k => .ret (F.pub k, k)) (fun _ => And.intro hg fun _ _ => trivial) _ _ _ _ _ L [] _).eq trivial)
  simp only [run, mean_bind, mean_pure, ← first_eq F enc k₀ c₀ u hu he hd, Sec.single]
  refine (mean_eq _ _ fun _ => E_nonneg _ fun _ => ind_nonneg _).symm.trans ?_
  refine congrArg _ (funext fun k => ?_)
  rw [mean_eq _ _ fun _ => ind_nonneg _]
  simp only [Skel.Prog.out, E_map, E_bind, E_pure, E_run_map, id]

/-- After the challenge, hash queries and decryptions keep their budgets. -/
theorem second_cost (w : HX ⊕ C → ℕ) (c : C) (B : Guesser HX HY C M) (n)
    (h : B.Budget (Sum.elim (fun x => w (.inl x)) (Sum.elim (fun d => w (.inr d)) fun _ => 0)) n) : (dice (second c B)).Cost w n := by
  induction B generalizing n with
  | ret g => exact .pure _ _
  | ask x k ih =>
    rcases x with x | d | q
    · exact cost_query.2 ⟨h.1, fun y => ih _ _ (h.2 _)⟩
    · simp only [second]; split
      exacts [.pure _ _, cost_query.2 ⟨h.1, fun y => ih _ _ (h.2 _)⟩]
    · exact ih _ _ (h.2 _)
  | coin d k ih => exact roll_cost (S := ⟨HX ⊕ C, _⟩) (fun b => second c (k b)) _ _ d.nn (fun p hp h0 => ih _ _ (h _ ⟨_, hp, h0⟩)) _

/-- So they do before it. -/
theorem first_cost (w : HX ⊕ C → ℕ) (m₀ : M) (B : Guesser HX HY C M) (l n)
    (h : B.Budget (Sum.elim (fun x => w (.inl x)) (Sum.elim (fun d => w (.inr d)) fun _ => 0)) n) : (dice (first m₀ B l)).Cost w n := by
  induction B generalizing l n with
  | ret g => exact .pure _ _
  | ask x k ih =>
    rcases x with x | d | q
    · exact cost_query.2 ⟨h.1, fun y => ih _ _ _ (h.2 _)⟩
    · exact cost_query.2 ⟨h.1, fun y => ih _ _ _ (h.2 _)⟩
    · exact .pure _ _
  | coin d k ih => exact roll_cost (S := ⟨HX ⊕ C, _⟩) (fun b => first m₀ (k b) l) _ _ d.nn (fun p hp h0 => ih _ _ _ (h _ ⟨_, hp, h0⟩)) _

end Games.N000010
