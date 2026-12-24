import Vrf.Symmetric.Proof.Three
import Vrf.Symmetric.Statement.Secrecy
/-! # The three games of the outer hash, one call at a time -/
noncomputable section
namespace Vrf.Symmetric.Frame
open Classical Vrf.Core Function Vrf.Math
open Common hiding right
open Nizk (World own)
open scoped ENNReal
variable {G Z W P K Y α : Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) {rel : F.St → W → Prop}
  (Γ : Nizk.System rel V P K) (g : (c : G ⊕ Z) → Two RG V c) (μ : PMF Y) (pk : F.PK) (k : F.Key)

/-- The value at x, and the law of the proof. -/
def v (x : F.In) : F.Val := Hop.eval g (F.keyed.value pk k x)
def proofs (x : F.In) : PMF (Option P) := fixed g do
  let s ← F.stmt pk x (F.v g pk k x); own (Γ.prove s (← left (F.witness s k)))
theorem plain_value (x) : NoDraw (F.keyed.value pk k x) :=
  Hop.noDraw_via (Hop.noDraw_map _ (F.plain.2.1 pk x)) fun _ => Hop.noDraw_call _
theorem fixed_value (x) : fixed g (left (F.fn k <$> F.point pk x)) = .pure (F.v g pk k x) := Hop.fixed_eval g (F.plain_value pk k x)
theorem fixed_act (x) : fixed g ((F.proving Γ).act pk x k) = (F.proofs Γ g pk k x).map fun π => ((F.v g pk k x, π), k) := by
  simp only [proofs, fixed_seq, fixed_value, PMF.pure_bind, PMF.map_bind, fixed_pure]; rfl
theorem fixed_prove (x) : fixed g ((F.core Γ).prove pk k x ()) =
    (F.proofs Γ g pk k x).map fun π => ((π.map (F.v g pk k x, ·), ()), k) := by
  simp only [proofs, fixed_seq, fixed_value, PMF.pure_bind, PMF.map_bind, fixed_pure]; rfl
/-- The values at the named inputs. -/
theorem fixed_shown (w : List F.In) (l) : fixed g (F.shown Γ w (pk, k, l)) = .pure (F.Early Γ (w.map fun x => (x, F.v g pk k x)) l) := by
  rw [shown, fixed_map, fixed_mapM g _ (fun x => (x, F.v g pk k x)) w fun x _ => by rw [fixed_map, fixed_value, PMF.pure_map], PMF.pure_map]
abbrev Tab (Y : Type) := (F.PK × F.In) × F.Val → Option Y
/-- The point of H′ that gives the output at x. -/
def pt (x : F.In) : (F.PK × F.In) × F.Val := ((pk, x), F.v g pk k x)
abbrev look (T : F.Tab Y) (z) (f : Y → F.Tab Y → ℝ≥0∞) := mean ((T z).elim μ .pure) fun y => f y (update T z (some y))

/-! ## The tester's games -/
abbrev Test := ((F.user Γ Y).State × (F.user Γ Y).Drawn) × F.Tab Y
def test (b : Bool) : (c : _) → F.Test Γ (Y := Y) → PMF ((F.user Γ Y).Tests c × F.Test Γ (Y := Y)) := under (lazily g μ) ((F.user Γ Y).tested (fun _ => μ) b)
/-- The state with the log l, the challenged entries C and the draws D. -/
abbrev at' (l : (F.user Γ Y).Log) (C : Set (Fin 1 × F.In)) (D : Fin 1 × F.In → Option Y) (T : F.Tab Y) : F.Test Γ (Y := Y) :=
  (((fun _ => pk, fun _ => (k, k), l), C, D), T)
section
variable (b : Bool) (l C D) (T : F.Tab Y)
theorem test_oracle (c φ) : mean (F.test Γ g μ b (.inl (.inl c)) (F.at' Γ pk k l C D T)) φ = φ (g c, F.at' Γ pk k l C D T) := by
  simp only [test, under, mean_map, System.tested, mean_lawWith_map]
  rw [show (call (Sum.inl c) : Prog _ (Two (Two RG V) fun _ : (F.PK × F.In) × F.Val => Y) _) = left (call c) from (via_call ..).symm, lazily_left]
  simp only [fixed_call, mean_pure]
theorem test_hash (z φ) : mean (F.test Γ g μ b (.inl (.inr z)) (F.at' Γ pk k l C D T)) φ =
    F.look μ T z fun y T => φ (y, F.at' Γ pk k l C D T) := by
  simp only [test, under, mean_map, System.tested, mean_lawWith_map]
  rw [show (call (Sum.inr z) : Prog _ (Two (Two RG V) fun _ : (F.PK × F.In) × F.Val => Y) _) = right (call z) from (via_call ..).symm, lazily_call]
theorem mean_output (x φ) : mean (lawWith (lazily g μ) ((F.user Γ Y).output (fun _ => pk) (0, x) fun _ => (k, k)) T) φ =
    F.look μ T (F.pt g pk k x) fun y T => φ (some y, T) := by
  simp only [outer, mean_lawWith_seq, lazily_left, fixed_map, fixed_value, PMF.pure_map, mean_pure, Option.elim_some, fixed_pure,
    mean_lawWith_map, lazily_call]; rfl
theorem test_output (x φ) : mean (F.test Γ g μ b (.inr (.inl (.output (0, x)))) (F.at' Γ pk k l C D T)) φ =
    F.look μ T (F.pt g pk k x) fun y T => φ (some y, F.at' Γ pk k (⟨.output (0, x), some y⟩ :: l) C D T) := by
  simp only [test, under, mean_map, System.tested, System.host, mean_lawWith_map]; exact F.mean_output Γ g μ pk k T x _
theorem test_prove (x φ) : mean (F.test Γ g μ b (.inr (.inl (.act (.prove 0 x ())))) (F.at' Γ pk k l C D T)) φ =
    mean (F.proofs Γ g pk k x) fun π => let r := (π.map (F.v g pk k x, ·), ())
      φ (r, F.at' Γ pk k (⟨.act (.prove 0 x ()), r⟩ :: l) C D T) := by
  simp only [test, under, mean_map, System.tested, System.host, mean_lawWith_map, lazily_left]
  refine (congrArg (mean · _) (F.fixed_prove Γ g pk k x)).trans ((mean_map ..).trans (congrArg _ (funext fun π => ?_)))
  dsimp only
  rw [show update (fun _ : Fin 1 => (k, k)) 0 (k, k) = fun _ => (k, k) from update_eq_self 0 _]
theorem test_corrupt (φ) : mean (F.test Γ g μ b (.inr (.inl (.act (.corrupt 0)))) (F.at' Γ pk k l C D T)) φ =
    φ (none, F.at' Γ pk k (⟨.act (.corrupt 0), none⟩ :: l) C D T) := by
  simp only [test, under, mean_map, System.tested, System.host, mean_lawWith_map, mean_lawWith_pure]; rfl
theorem test_true (x φ) : mean (F.test Γ g μ true (.inr (.inr (0, x))) (F.at' Γ pk k l C D T)) φ =
    F.look μ T (F.pt g pk k x) fun y T => φ (some y, F.at' Γ pk k l (insert (0, x) C) D T) := by
  simp only [test, under, mean_map, System.tested, mean_lawWith_seq]
  refine (F.mean_output Γ g μ pk k T x _).trans ?_
  simp only [true_or, if_true, mean_lawWith_pure]
theorem test_false (x φ) : mean (F.test Γ g μ false (.inr (.inr (0, x))) (F.at' Γ pk k l C D T)) φ =
    F.look μ T (F.pt g pk k x) fun _ T => mean ((D (0, x)).elim μ .pure) fun y =>
      φ (some y, F.at' Γ pk k l (insert (0, x) C) (update D (0, x) (some y)) T) := by
  simp only [test, under, mean_map, System.tested, mean_lawWith_seq]
  refine (F.mean_output Γ g μ pk k T x _).trans ?_
  simp only [Bool.false_eq_true, false_or, reduceCtorEq, if_false, mean_lawWith_map, lazily_kept]
  congr!
end

/-! ## The spy's game -/
abbrev Spy := ((F.PK × List F.In × (F.In → Option Y)) × (F.proving Γ).guessing.State) × F.Tab Y
def spied : (c : _) → F.Spy Γ (Y := Y) → PMF ((F.user Γ Y).Tests c × F.Spy Γ (Y := Y)) := under (lazily g μ) (Law.nest (F.spy Γ μ).host (Quantum.Borrow.past (F.proving Γ).guessing.host))
abbrev by' (c : List F.In) (m : F.In → Option Y) (l : (F.proving Γ).guessing.Log) (T : F.Tab Y) : F.Spy Γ (Y := Y) :=
  (((pk, c, m), pk, k, l), T)
section
variable (c m l) (T : F.Tab Y)
macro "spying" : tactic => `(tactic| simp only [spied, under, mean_map, Law.nest, spy, mean_lawWith_map, left, right, via_call, serve_map,
  serve_seq, serve_call, Quantum.Borrow.past, System.host, mean_lawWith_seq, serve_pure, mean_lawWith_pure, via_pure, map_pure])
theorem lazily_act {β : Type} (x) (f : _ → β) (φ) : mean (lawWith (lazily g μ) (left (f <$> (F.proving Γ).act pk x k)) T) φ =
    mean (F.proofs Γ g pk k x) fun π => φ (f ((F.v g pk k x, π), k), T) := by
  rw [lazily_left, fixed_map, fixed_act, mean_map, mean_map]
theorem spied_oracle (z φ) : mean (F.spied Γ g μ (.inl (.inl z)) (F.by' Γ pk k c m l T)) φ = φ (g z, F.by' Γ pk k c m l T) := by
  spying; simp only [via_map, via_call]
  exact (mean_map ..).trans (mean_pure ..)
theorem spied_hash (z φ) : mean (F.spied Γ g μ (.inl (.inr z)) (F.by' Γ pk k c m l T)) φ = F.look μ T z fun y T =>
    φ (y, F.by' Γ pk k c m (if z.1.1 = pk then ⟨.act (.inr (z.1.2, z.2)), ()⟩ :: l else l) T) := by
  spying
  split_ifs
  all_goals simp only [serve_seq, serve_call, serve_map, Quantum.Borrow.past, System.host, via_map, via_pure, map_pure, pure_bind]; exact (mean_lawWith_map ..).trans ((mean_lawWith_map ..).trans (lazily_call ..))
theorem spied_output (x φ) : mean (F.spied Γ g μ (.inr (.inl (.output (0, x)))) (F.by' Γ pk k c m l T)) φ =
    mean (F.proofs Γ g pk k x) fun π => F.look μ T (F.pt g pk k x) fun y T =>
      φ (some y, F.by' Γ pk k c m (⟨.act (.inl x), (F.v g pk k x, π)⟩ :: l) T) := by
  spying
  exact (F.lazily_act Γ g μ pk k T x _ _).trans (congrArg _ (funext fun π => lazily_call ..))
theorem spied_prove (x φ) : mean (F.spied Γ g μ (.inr (.inl (.act (.prove 0 x ())))) (F.by' Γ pk k c m l T)) φ =
    mean (F.proofs Γ g pk k x) fun π =>
      φ ((π.map (F.v g pk k x, ·), ()), F.by' Γ pk k c m (⟨.act (.inl x), (F.v g pk k x, π)⟩ :: l) T) := by
  spying
  exact F.lazily_act Γ g μ pk k T x _ _
theorem spied_corrupt (φ) : mean (F.spied Γ g μ (.inr (.inl (.act (.corrupt 0)))) (F.by' Γ pk k c m l T)) φ =
    φ (none, F.by' Γ pk k c m l T) := by
  exact (mean_map ..).trans (mean_pure ..)
theorem spied_challenge (x φ) : mean (F.spied Γ g μ (.inr (.inr (0, x))) (F.by' Γ pk k c m l T)) φ =
    mean ((m x).elim μ .pure) fun y => φ (some y, F.by' Γ pk k (x :: c) (update m x (some y)) l T) := by
  spying
  cases m x
  exacts [(mean_lawWith_map _ _ (·, pk, k, l) (sample μ) T).trans (mean_lawWith_sample ..), (mean_pure ..).trans (by rw [Option.elim_some, mean_pure])]
end
end Vrf.Symmetric.Frame
