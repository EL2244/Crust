import Vrf.Symmetric.Secret.Witness.Games
/-! # The error of hiding is needed -/
noncomputable section
namespace Vrf.Symmetric
open Classical Vrf.Core Function Fintype
open Common hiding right
open scoped ENNReal
namespace Shown
variable (T : Type) [Fintype T] [Nonempty T]

/-- The key is a pair of uniform values, one for each of two inputs. -/
@[reducible] def pair : Frame (fun _ : Empty => Unit) (fun _ : Empty => Unit) (T × T) (T × T) :=
  { PK := Unit, Key := T × T, In := Bool, Val := T, D := Unit, H := Bool, X := Unit, offset := id
    keygen := do let a ← sample (unif T); let b ← sample (unif T); pure ((), a, b)
    read _ := pure (), point _ x := pure x, extra _ _ _ := pure (), opens _ _ _ := True, fn k x := bif x then k.1 else k.2
    witness _ k := pure k, plain := ⟨fun _ => trivial, fun _ _ => trivial, fun _ _ _ => trivial, fun _ _ => trivial⟩ }
/-- The proof is the key. The simulator sends a key that gives the value at both inputs, which the verifier accepts. -/
def showing : Nizk.System (fun (s : (pair T).St) k => s.y = (pair T).fn k s.h) (fun _ : Empty => Unit) (T × T) (T × T) :=
  { prove _ k := pure (some k), verify s k := pure (s.y = (pair T).fn k s.h), once := False, σ := Unit, start := (), set _ _ := none
    simulate s u := pure (some (s.y, s.y), u), secret := id, guess _ _ := [], extract _ _ k := some k }
/-- No point holds a statement. -/
def nowhere : Subjects (fun _ : Empty => Unit) (pair T).St := ⟨nofun, nofun, nofun, nofun, nofun⟩
variable {T} {Y : Type}
/-- Asks for the proof at one input and for a challenge at the other, whose value it reads off the proof and hashes. -/
def reader : ((pair T).user (showing T) Y).Tester := fun pk =>
  .ask (.inr (.inl (.act (.prove 0 true ())))) fun r => .ask (.inr (.inr (0, false))) fun a =>
    r.1.elim (.ret False) fun π => .ask (.inl (.inr ((pk 0, false), π.2.2))) fun b : Y => .ret (a = some b)
end Shown
open Shown in
/-- If the proof shows the key, a tester with one request wins at another input, which stays fresh. The reduction lists with
chance 1/|T| at most, and no key is bad. So each bound ε on hiding is near 1, by Hidden, all of whose other premises hold. -/
def ShownKey : Prop := ∀ (T Y : Type) [Fintype T] [Nonempty T] (μ : PMF Y) (δ : ℝ≥0∞) (y₀ : T) E, (∀ b, μ b ≤ δ) → δ ≠ ⊤ → Math.Steady E →
  let F := pair T; let Γ := showing T
  1 - δ.toReal ≤ (F.user Γ Y).pseudorandom (beside E (.random fun _ => μ)) (fun _ => μ) reader ∧
  F.keyed.listing E (F.reduction Γ Γ (nowhere T) id .none False y₀ μ reader) ≤ 1 / card T ∧
  ∀ ε : ℕ → ℕ → ℝ, (∀ B q n, Nizk.Asker.Fits B q n → Γ.slack E (Watch.none.run B) ≤ ε q n) → 1 - δ.toReal - 1 / card T ≤ ε 0 1

namespace Shown
variable {T Y : Type} [Fintype T] [Nonempty T] {μ : PMF Y} {E : Env (Empty ⊕ Empty) (Two (fun _ => Unit) fun _ => Unit)} (hE : Math.Steady E)
include hE
theorem wins {δ : ℝ≥0∞} (hμ : ∀ b, μ b ≤ δ) (hδ : δ ≠ ⊤) :
    1 - δ.toReal ≤ ((pair T).user (showing T) Y).pseudorandom (beside E (.random fun _ => μ)) (fun _ => μ) reader := by
  have pt (g pk k) : (pair T).pt g pk k false = ((pk, false), k.2) := rfl
  have pr (g pk k) : (pair T).proofs (showing T) g pk k true = .pure (some k) := rfl
  rw [System.pseudorandom, Qrom.Normal.beside_pr, Qrom.Normal.beside_pr]
  refine sub_le_sub (hE.pr_le (p := pure True) (fun g => ?_) |>.trans' (by rw [Math.pr_pure, if_pos trivial])) (hE.one fun g => ?_)
  · rw [Frame.test_eq]
    refine le_trans (by simp) (one_le_mean fun k _ => ?_)
    simp only [reader, lawWith, mean_bind]
    erw [Frame.test_prove, pr, mean_pure]
    simp only [lawWith, mean_bind, Option.map_some, Option.elim_some, mean_pure]
    erw [Frame.test_true]
    refine one_le_mean fun b _ => ?_
    dsimp only
    erw [Frame.test_hash]
    simp only [pt, Frame.look, update_self, Option.elim_some, mean_pure]
    exact (ind_pos ⟨trivial, by
      rintro e (rfl | ⟨⟨⟩⟩)
      refine ⟨fun ⟨l, a, o⟩ => ?_, by simp⟩
      rcases o with ⟨l', o, -⟩ | ⟨x, _, m, o⟩
      · simpa [System.acts] using (o.trans a).subset List.mem_cons_self
      · have := a.subset m
        simp [System.acts] at this
        simp [this] at o⟩).ge
  · rw [Math.fixed_pr, Frame.test_eq]
    refine ENNReal.toReal_mono hδ (mean_le _ fun k _ => ?_)
    simp only [reader, lawWith, mean_bind]
    erw [Frame.test_prove, pr, mean_pure]
    simp only [lawWith, mean_bind, Option.map_some, Option.elim_some, mean_pure]
    erw [Frame.test_false]
    refine mean_le _ fun b _ => (mean_mono _ fun a _ => ?_).trans ((mean_ind_eq μ b).trans_le (hμ b))
    dsimp only
    erw [Frame.test_hash]
    simp only [pt, Frame.look, update_self, Option.elim_some, mean_pure]
    exact ind_mono fun h => Option.some.inj h.1
omit hE in
theorem spied (pk) : (((pair T).spy (showing T) μ).run reader) pk = .ask (.inr (.act (.inl true))) fun r => .draw μ fun _ =>
    r.2.elim (.ret [false]) fun π => .ask (.inr (.act (.inr (false, π.2)))) fun _ => .draw μ fun _ => .ret [false] := by
  refine congrArg (Prog.ask _) (funext fun ⟨y, π⟩ => congrArg (Prog.draw _) (funext fun u => ?_))
  cases π with
  | none => rfl
  | some π =>
    show Prog.bind (Prog.serve _ (Prog.bind (Prog.bind (((pair T).spy (showing T) μ).host (.inl (.inr (_, _))) (pk, _, _)) _) _) _) _ = _
    simp only [Frame.spy, if_true]
    rfl
theorem lists (y₀ : T) : (pair T).keyed.listing E ((pair T).reduction (showing T) (showing T) (nowhere T) id .none False y₀ μ reader) ≤ 1 / card T := by
  have e : ((pair T).keyed.values.guessing.game (pair T).keyed.lists).run
      ((pair T).reduction (showing T) (showing T) (nowhere T) id .none False y₀ μ reader) () =
      sample (unif T) >>= fun a => sample (unif T) >>= fun b => sample μ >>= fun _ => sample μ >>= fun _ => pure ((a, b) ∈ ([] : List (T × T)) ∨
        (pair T).keyed.Early [⟨.output false, some b⟩, ⟨.act (.inr (false, a)), ()⟩, ⟨.output true, some a⟩]) := by
    rw [Frame.reduction, funext spied]; rfl
  refine hE.one fun g => ?_
  rw [e, Math.fixed_pr, ← mean_ind_true]
  simp only [Math.fixed_seq, Math.fixed_sample, Math.fixed_pure, mean_bind, mean_pure, mean_const]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (mean_le _ fun a _ => (mean_mono _ fun b _ => ind_mono ?_).trans
    ((mean_ind_eq _ a).trans_le (by
      rw [one_div, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 card_pos), ENNReal.ofReal_natCast]; simp [unif])))
  rintro (h | ⟨x, y, l, s, -, m⟩)
  · cases h
  have := s.subset List.mem_cons_self
  simp at this m
  rcases m with m | m
  exacts [m.2.symm.trans this.2, absurd (m.1.symm.trans this.1) nofun]
end Shown
open Shown in
theorem shownKey : ShownKey := fun T Y _ _ μ δ y₀ E hμ hδ hE => by
  refine ⟨wins hE hμ hδ, lists hE y₀, fun ε hε => ?_⟩
  have := hidden _ _ _ _ _ _ _ _ (pair T) _ _ (showing T) (showing T) (nowhere T) id E (fun _ => false) .none (fun _ => True) False y₀ ε hE
    ⟨by rintro (c | c) <;> exact c.elim, fun _ _ p σ k _ _ _ => congrArg (fun f => E.law (p >>= f)) (funext fun a =>
      (via_self _).symm.trans (congrArg (Prog.via · _) (funext (by rintro (c | c) <;> exact c.elim))))⟩
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => trivial) (fun _ => trivial) (fun _ => ⟨fun _ _ => trivial, fun _ _ _ _ h _ => ⟨h, rfl⟩⟩)
    ⟨nofun, nofun, fun _ _ _ _ => trivial, fun _ => trivial⟩ nofun (fun _ _ e => e ▸ rfl) nofun (fun _ => nofun) hε Y μ reader 0 1 0 0
    (fun _ _ _ _ => trivial) (fun _ => trivial)
    (fun _ => ⟨le_rfl, fun r => ⟨le_rfl, fun _ => by rcases r with ⟨_ | _, _⟩; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]⟩⟩)
    fun _ => ⟨le_rfl, fun r => ⟨le_rfl, fun _ => by rcases r with ⟨_ | _, _⟩; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]⟩⟩
  rw [Nizk.pr_zero _ (p := _ <$> _) (Hop.leaves_map _ fun _ : Unit × T × T => not_not.2 trivial)] at this
  linarith [wins (T := T) hE hμ hδ, lists (μ := μ) hE y₀]
end Vrf.Symmetric
