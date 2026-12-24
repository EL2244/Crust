import Vrf.Hash.Clock.Witness.Stated
/-! # Pins: the figures of Theorem 7 with 13 chains of 1,024 values, and the signed lottery of 467 B -/
noncomputable section
namespace Vrf.Hash.Clock.Long
open Classical Common Quantum Quantum.Textbook Vrf.Core
/-- Both figures for one owner, with the root in the key and under a tree. Owners that break a rule miss them. -/
def Alone : Prop := ∀ (X Msg Pk Aux : Type) [Finite Msg] [Finite Pk],
  (∀ (e : Point (longs 13) (Pk × Msg) ↪ X) (other : Calls X Aux) pk, Off e other →
    let P := (clocked (oracle e) (.listed other pk)).forges (rom X); Four Sum.isLeft P 7688 ∧ TwentyFour Sum.isLeft P 7688) ∧
  (∀ g (e : Point (longs g) (Pk × Msg) ↪ X) (t : Top ↪ X) other pk, Disjoint (Set.range e) (Set.range t) → Off e other → Off t other →
    let P := (clocked (oracle e) (.hung (Aux := Aux) t other pk)).forges (rom X)
    Four Sum.isLeft P 7688 ∧ TwentyFour Sum.isLeft P 7688) ∧
  ∀ e : Point (longs 13) (Unit × Bool) ↪ X, let T : Mount _ X Bool _ := .listed (pure ()) fun _ => ()
    ∀ S ∈ [late (oracle e) T, rolled (oracle e) T, shared (oracle e) T],
      ¬ Four Sum.isLeft (S.forges (rom X)) 7688 ∧ ¬ TwentyFour Sum.isLeft (S.forges (rom X)) 7688
/-- **The signed lottery** with these keys, at the inputs of the Rust crate and of ref.py. Ticket and signature take 467 bytes. -/
def Signed : Prop := let T := Lottery.oneBeacon; let s := longs 13
  (∀ (n L : ℕ) (ρ : Fin n → Half), 0 < n → n ≤ 2 ^ 36 → Function.Injective ρ → L + 4 < 2 ^ 64 →
    ∃ (e : Fin n → Point s ((Str 32 × Str 16) × Short L) ↪ Bytes) (f : Hash.Point Node Node Lottery.Draw ↪ Bytes),
      (∀ u p, e u p = (p.keyed (ρ u)).bytes (ρ u)) ∧ ⇑f = Lottery.bytes ∧
      let P := Crowd.forges (fun u => clocked (oracle (e u))
        (.listed (ChainTree.scheme f T.shape).keygen fun k => (k.1.1, k.2 ⟨0, by decide⟩))) (rom Bytes)
      Four Sum.isLeft P 7688 ∧ TwentyFour Sum.isLeft P 7688) ∧
  ∀ (π : ChainTree.Proof) (σ : Sig s), π.2.length = T.h → σ.path.length = 13 →
    (List.ofFn π.1 ++ (π.2.map List.ofFn).flatten ++ σ.bytes).length = 467
/-- No counter fits with chance below 2^-1100 at the page's shapes, and above 2^-4.4 if the counter shares two bytes. -/
def Counters : Prop := ∀ (g : Fin 14) (X Msg : Type),
  (∀ (e : Point (longs g) Msg ↪ X) k r t m, (rom X).Pr ((· = none) <$> least (oracle e) k r t m) < 2 ^ (-1100 : ℝ)) ∧
  let s : Shape := ⟨⟨13, 10, 2, by decide, by decide⟩, 1024, 3, g, 13, by decide, ⟨by decide, by decide⟩, by omega, by decide⟩
  ∀ (e : Point s Msg ↪ X) k r t m, 2 ^ (-4.4 : ℝ) < (rom X).Pr ((· = none) <$> least (oracle e) k r t m)
theorem counters : Counters := fun _ X Msg =>
  ⟨fun e k r t m => (long_figures.2.2.2 _ X Msg e k r t m rfl rfl).2.1 rfl,
    fun e k r t m => (long_figures.2.2.2 _ X Msg e k r t m rfl rfl).2.2 rfl⟩
theorem misses_of {X Msg : Type} {S : Evolving X (fun _ => Node) Msg} (h : Loses (2 ^ 22) S) :
    ¬ Four Sum.isLeft (S.forges (rom X)) 7688 ∧ ¬ TwentyFour Sum.isLeft (S.forges (rom X)) 7688 := by
  obtain ⟨A, c, a⟩ := h
  have u : (2 : ℝ) ^ (-1099 : ℝ) ≤ 2 ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  rw [Real.rpow_neg_one] at u
  have a : (1 / 2 : ℝ) ≤ S.forges (rom X) A := by linarith
  refine ⟨fun k => absurd (a.trans (k A _ c)) (by norm_num), fun k => ?_⟩
  obtain ⟨B, b, m⟩ := (Delay.playsAll _ _ _ _ _).1 A _ c
  have : S.forges (rom X) A = S.forges (rom X) B.shadow :=
    (Prog.Same.right _ fun z => Prog.Same.left (Prog.Same.serve (m _) _ _) _).pr _
  exact absurd ((a.trans_eq this).trans (k B 0 0 _ b le_rfl)) (by norm_num)
theorem alone : Alone := fun X Msg Pk Aux _ _ => by
  refine ⟨fun e other pk h => ⟨fun A q c => ((long.1 X Msg Pk Aux e other pk h).1 A q c).trans ?_,
    fun A q d c k l => ((long.1 X Msg Pk Aux e other pk h).2 A q d c k l).trans ?_⟩,
    fun g e t other pk a b c => by exact_mod_cast long.2.2 g X Msg Pk Aux e t other pk a b c, fun e => ?_⟩
  · have : (0 : ℝ) ≤ q := q.cast_nonneg
    push_cast; linarith
  · have : (0 : ℝ) ≤ q + c := by positivity
    have : (1 : ℝ) ≤ (q + c + 7688) ^ 2 := by nlinarith
    push_cast; linarith
  obtain ⟨a, b, c, -⟩ := long_witnesses.2.2.2 X e
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨misses_of a, misses_of b, misses_of c⟩
theorem signed : Signed := by
  refine ⟨fun n L ρ n0 hn i l => ?_, fun π σ a b => ?_⟩
  · obtain ⟨e, h, k, -⟩ := many_witnesses.2.1 (longs 13) n 32 16 L ρ l
    let f : Hash.Point Node Node Lottery.Draw ↪ Bytes := ⟨_, Lottery.encoded⟩
    have : Finite (Short L) := (List.finite_length_le _ L).to_subtype
    have o : ∀ u p, f p ∉ Set.range (e u) := by
      rintro u p ⟨x, c⟩
      have z : (f p).head? = some 0 := by cases p <;> rfl
      rw [← c, h] at z
      rcases x with _|_|_|_|_|_|_|_|_ <;> cases z
    have off : ∀ u, Off (e u) (ChainTree.scheme f Lottery.oneBeacon.shape).keygen := fun u =>
      .sample_bind fun x => (Sim.off (e u)).bind (ChainTree.sim_key (Sim.off (e u)) (H := oracle f) (H' := oracle f)
        (fun p => off_call (o u p)) Lottery.oneBeacon.shape x) fun k => (Sim.off (e u)).pure (k, x)
    have m := long.2.1 n _ _ _ _ e _ (fun k => (k.1.1, k.2 ⟨0, by decide⟩)) n0 hn (k.2 i) off
    exact ⟨e, f, h, rfl, fun A q c => by exact_mod_cast m.1 A q c, fun A q d c b l => by exact_mod_cast m.2 A q d c b l⟩
  · rw [List.eq_nil_of_length_eq_zero a, List.length_append, long_figures.2.1.1 σ b]; simp
theorem stated : Alone ∧ Signed ∧ Counters := ⟨alone, signed, counters⟩
end Vrf.Hash.Clock.Long
