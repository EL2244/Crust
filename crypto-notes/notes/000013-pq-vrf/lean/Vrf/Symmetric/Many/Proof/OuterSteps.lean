import Vrf.Symmetric.Proof.OuterStep
import Vrf.Symmetric.Many.Statement.Secrecy
/-! # The three games of the outer hash for many owners, one call at a time -/
noncomputable section
namespace Vrf.Symmetric.Many
open Classical Vrf.Core Function Vrf.Math
open Common hiding right
open Nizk (World own Asker Ask)
open scoped ENNReal
variable {G Z W P K Y α : Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) {m : ℕ} {rel : F.St → W → Prop}
  (Γ : Nizk.System rel V P K) (g : (c : G ⊕ Z) → Two RG V c) (μ : PMF Y) (pk : Fin m → F.PK) (k : Fin m → F.Key)

theorem holder_some {PK : Type} {pk : Fin m → PK} {p i} (h : holder pk p = some i) : pk i = p := by
  unfold holder at h; split_ifs at h with e; cases h; exact e.choose_spec
theorem holder_ex {PK : Type} (pk : Fin m → PK) (i) : ∃ j, holder pk (pk i) = some j := ⟨_, dif_pos ⟨i, rfl⟩⟩
theorem holder_self {PK : Type} {pk : Fin m → PK} (h : Injective pk) (i) : holder pk (pk i) = some i := by
  obtain ⟨j, e⟩ := holder_ex pk i; rw [e, h (holder_some e)]
abbrev v (e : Seat F m) : F.Val := F.v g (pk e.1) (k e.1) e.2
abbrev proofs (e : Seat F m) : PMF (Option P) := F.proofs Γ g (pk e.1) (k e.1) e.2
abbrev pt (e : Seat F m) := F.pt g (pk e.1) (k e.1) e.2
theorem fixed_act (e) : fixed g ((proving F m Γ).act pk e k) = (proofs F Γ g pk k e).map fun π => ((v F g pk k e, π), k) :=
  (fixed_map ..).trans ((congrArg _ (F.fixed_act Γ g ..)).trans (PMF.map_comp ..))
theorem fixed_shown (w : List (Seat F m)) (l) : fixed g (shown F m Γ w (pk, k, l)) =
    .pure (Early F m Γ (w.map fun e => (e, v F g pk k e)) l ∨ ¬ Injective pk) := by
  rw [shown, fixed_map, fixed_mapM g _ (fun e => (e, v F g pk k e)) w fun x _ => by
    rw [fixed_map]; exact (congrArg _ (F.fixed_value g ..)).trans (PMF.pure_map ..), PMF.pure_map]
/-- The log after a tip, where f writes the entry. -/
def tips {PK In Val L : Type} (pk : Fin m → PK) (f : (Fin m × In) × Val → L) (p : PK) (x : In) (y : Val) (l : List L) : List L :=
  (holder pk p).elim l fun i => f ((i, x), y) :: l
theorem tips_suffix {PK In Val L : Type} (pk : Fin m → PK) (f : (Fin m × In) × Val → L) (p x y l) : l <:+ tips pk f p x y l := by
  unfold tips; cases holder pk p; exacts [List.suffix_rfl, List.suffix_cons ..]
theorem mem_tips {PK In Val L : Type} {pk : Fin m → PK} {f : (Fin m × In) × Val → L} {p x y l a} (h : a ∈ tips pk f p x y l)
    (n : ∀ u, a ≠ f u) : a ∈ l := by
  unfold tips at h; cases e : holder pk p <;> rw [e] at h; exacts [h, (List.mem_cons.1 h).resolve_left (n _)]

/-! ## The tester's games -/
abbrev Test (m : ℕ) := ((users F m Γ Y).State × (users F m Γ Y).Drawn) × F.Tab Y
def test (b : Bool) : (c : _) → Test F Γ m (Y := Y) → PMF ((users F m Γ Y).Tests c × Test F Γ m (Y := Y)) :=
  under (lazily g μ) ((users F m Γ Y).tested (fun _ => μ) b)
abbrev at' (l : (users F m Γ Y).Log) (C : Set (Seat F m)) (D : Seat F m → Option Y) (T : F.Tab Y) : Test F Γ m (Y := Y) :=
  (((pk, fun i => (k i, k i), l), C, D), T)
section
variable (b : Bool) (l C D) (T : F.Tab Y)
theorem test_oracle (c φ) : mean (test F Γ g μ b (.inl (.inl c)) (at' F Γ pk k l C D T)) φ = φ (g c, at' F Γ pk k l C D T) := by
  simp only [test, under, mean_map, System.tested, mean_lawWith_map]
  rw [show (call (Sum.inl c) : Prog _ (Two (Two RG V) fun _ : (F.PK × F.In) × F.Val => Y) _) = left (call c) from (via_call ..).symm, lazily_left]
  simp only [fixed_call, mean_pure]
theorem test_hash (z φ) : mean (test F Γ g μ b (.inl (.inr z)) (at' F Γ pk k l C D T)) φ =
    F.look μ T z fun y T => φ (y, at' F Γ pk k l C D T) := by
  simp only [test, under, mean_map, System.tested, mean_lawWith_map]
  rw [show (call (Sum.inr z) : Prog _ (Two (Two RG V) fun _ : (F.PK × F.In) × F.Val => Y) _) = right (call z) from (via_call ..).symm, lazily_call]
theorem mean_output (e φ) : mean (lawWith (lazily g μ) ((users F m Γ Y).output pk e fun i => (k i, k i)) T) φ =
    F.look μ T (pt F g pk k e) fun y T => φ (some y, T) := F.mean_output Γ g μ (pk e.1) (k e.1) T e.2 φ
theorem test_output (e φ) : mean (test F Γ g μ b (.inr (.inl (.output e))) (at' F Γ pk k l C D T)) φ =
    F.look μ T (pt F g pk k e) fun y T => φ (some y, at' F Γ pk k (⟨.output e, some y⟩ :: l) C D T) := by
  simp only [test, under, mean_map, System.tested, System.host, mean_lawWith_map]; exact mean_output F Γ g μ pk k T e _
theorem test_prove (e : Seat F m) (φ) : mean (test F Γ g μ b (.inr (.inl (.act (.prove e.1 e.2 ())))) (at' F Γ pk k l C D T)) φ =
    mean (proofs F Γ g pk k e) fun π => let r := (π.map (v F g pk k e, ·), ())
      φ (r, at' F Γ pk k (⟨.act (.prove e.1 e.2 ()), r⟩ :: l) C D T) := by
  simp only [test, under, mean_map, System.tested, System.host, mean_lawWith_map, lazily_left]
  refine (congrArg (mean · _) (F.fixed_prove Γ g _ _ e.2)).trans ((mean_map ..).trans (congrArg _ (funext fun π => ?_)))
  dsimp only
  rw [show update (fun i => (k i, k i)) e.1 (k e.1, k e.1) = fun i => (k i, k i) from update_eq_self e.1 _]
theorem test_corrupt (i φ) : mean (test F Γ g μ b (.inr (.inl (.act (.corrupt i)))) (at' F Γ pk k l C D T)) φ =
    φ (none, at' F Γ pk k (⟨.act (.corrupt i), none⟩ :: l) C D T) := by
  simp only [test, under, mean_map, System.tested, System.host, mean_lawWith_map, mean_lawWith_pure]; rfl
theorem test_true (e φ) : mean (test F Γ g μ true (.inr (.inr e)) (at' F Γ pk k l C D T)) φ =
    F.look μ T (pt F g pk k e) fun y T => φ (some y, at' F Γ pk k l (insert e C) D T) := by
  simp only [test, under, mean_map, System.tested, mean_lawWith_seq]
  refine (mean_output F Γ g μ pk k T e _).trans ?_
  simp only [true_or, if_true, mean_lawWith_pure]
theorem test_false (e φ) : mean (test F Γ g μ false (.inr (.inr e)) (at' F Γ pk k l C D T)) φ =
    F.look μ T (pt F g pk k e) fun _ T => mean ((D e).elim μ .pure) fun y =>
      φ (some y, at' F Γ pk k l (insert e C) (update D e (some y)) T) := by
  simp only [test, under, mean_map, System.tested, mean_lawWith_seq]
  refine (mean_output F Γ g μ pk k T e _).trans ?_
  simp only [Bool.false_eq_true, false_or, reduceCtorEq, if_false, mean_lawWith_map, lazily_kept]
  congr!
end

/-! ## The spy's game -/
abbrev Spy (m : ℕ) := (((Fin m → F.PK) × List (Seat F m) × (Seat F m → Option Y)) × (proving F m Γ).guessing.State) × F.Tab Y
def spied : (c : _) → Spy F Γ m (Y := Y) → PMF ((users F m Γ Y).Tests c × Spy F Γ m (Y := Y)) :=
  under (lazily g μ) (Law.nest (spy F m Γ μ).host (Quantum.Borrow.past (proving F m Γ).guessing.host))
abbrev by' (c : List (Seat F m)) (d : Seat F m → Option Y) (l : (proving F m Γ).guessing.Log) (T : F.Tab Y) : Spy F Γ m (Y := Y) :=
  (((pk, c, d), pk, k, l), T)
abbrev tipped (z : (F.PK × F.In) × F.Val) (l : (proving F m Γ).guessing.Log) : (proving F m Γ).guessing.Log :=
  tips pk (fun u => ⟨.act (.inr u), ()⟩) z.1.1 z.1.2 z.2 l
section
variable (c d l) (T : F.Tab Y)
set_option linter.unusedSimpArgs false
theorem lazily_act {β : Type} (e) (f : _ → β) (φ) : mean (lawWith (lazily g μ) (left (f <$> (proving F m Γ).act pk e k)) T) φ =
    mean (proofs F Γ g pk k e) fun π => φ (f ((v F g pk k e, π), k), T) := by
  rw [lazily_left, fixed_map, fixed_act, mean_map, mean_map]
theorem spied_oracle (z φ) : mean (spied F Γ g μ (.inl (.inl z)) (by' F Γ pk k c d l T)) φ = φ (g z, by' F Γ pk k c d l T) := by
  simp only [spied, under, mean_map, Law.nest, spy, mean_lawWith_map, left, right, via_call, serve_map,
    serve_seq, serve_call, Quantum.Borrow.past, System.host, mean_lawWith_seq, serve_pure, mean_lawWith_pure, via_pure, map_pure]; simp only [via_map, via_call]
  exact (mean_map ..).trans (mean_pure ..)
theorem spied_hash (z φ) : mean (spied F Γ g μ (.inl (.inr z)) (by' F Γ pk k c d l T)) φ = F.look μ T z fun y T =>
    φ (y, by' F Γ pk k c d (tipped F Γ pk z l) T) := by
  simp only [spied, under, mean_map, Law.nest, spy, mean_lawWith_map, left, right, via_call, serve_map,
    serve_seq, serve_call, Quantum.Borrow.past, System.host, mean_lawWith_seq, serve_pure, mean_lawWith_pure, via_pure, map_pure]
  simp only [tip, tipped, tips]
  cases holder pk z.1.1
  all_goals simp only [Option.elim, serve_pure, mean_lawWith_pure, serve_call, Quantum.Borrow.past, System.host, via_pure, map_pure]; exact lazily_call ..
theorem spied_output (e φ) : mean (spied F Γ g μ (.inr (.inl (.output e))) (by' F Γ pk k c d l T)) φ =
    mean (proofs F Γ g pk k e) fun π => F.look μ T (pt F g pk k e) fun y T =>
      φ (some y, by' F Γ pk k c d (⟨.act (.inl e), (v F g pk k e, π)⟩ :: l) T) := by
  simp only [spied, under, mean_map, Law.nest, spy, mean_lawWith_map, left, right, via_call, serve_map,
    serve_seq, serve_call, Quantum.Borrow.past, System.host, mean_lawWith_seq, serve_pure, mean_lawWith_pure, via_pure, map_pure]
  exact (lazily_act F Γ g μ pk k T e _ _).trans (congrArg _ (funext fun π => lazily_call ..))
theorem spied_prove (e : Seat F m) (φ) : mean (spied F Γ g μ (.inr (.inl (.act (.prove e.1 e.2 ())))) (by' F Γ pk k c d l T)) φ =
    mean (proofs F Γ g pk k e) fun π =>
      φ ((π.map (v F g pk k e, ·), ()), by' F Γ pk k c d (⟨.act (.inl e), (v F g pk k e, π)⟩ :: l) T) := by
  simp only [spied, under, mean_map, Law.nest, spy, mean_lawWith_map, left, right, via_call, serve_map,
    serve_seq, serve_call, Quantum.Borrow.past, System.host, mean_lawWith_seq, serve_pure, mean_lawWith_pure, via_pure, map_pure]
  exact lazily_act F Γ g μ pk k T e _ _
theorem spied_corrupt (i φ) : mean (spied F Γ g μ (.inr (.inl (.act (.corrupt i)))) (by' F Γ pk k c d l T)) φ =
    φ (none, by' F Γ pk k c d l T) := by
  exact (mean_map ..).trans (mean_pure ..)
theorem spied_challenge (e φ) : mean (spied F Γ g μ (.inr (.inr e)) (by' F Γ pk k c d l T)) φ =
    mean ((d e).elim μ .pure) fun y => φ (some y, by' F Γ pk k (e :: c) (update d e (some y)) l T) := by
  simp only [spied, under, mean_map, Law.nest, spy, mean_lawWith_map, left, right, via_call, serve_map,
    serve_seq, serve_call, Quantum.Borrow.past, System.host, mean_lawWith_seq, serve_pure, mean_lawWith_pure, via_pure, map_pure]
  cases d e
  exacts [(mean_lawWith_map _ _ (·, pk, k, l) (sample μ) T).trans (mean_lawWith_sample ..), (mean_pure ..).trans (by rw [Option.elim_some, mean_pure])]
end
end Vrf.Symmetric.Many
