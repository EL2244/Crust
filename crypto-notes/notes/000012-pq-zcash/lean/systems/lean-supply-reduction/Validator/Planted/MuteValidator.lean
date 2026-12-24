import Validator.Planted.Facts
/-! Any number of calls: a V that reports nothing gets only public pairs; and Backed bites. -/
open Classical
namespace ByteValidator.PlantedCases
theorem eps {T : ℕ} (t : T ≤ 2 ^ 100) : ¬ (1 : ℝ) ≤ T / 2 ^ 130 + 32 * (T + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 120 + T / (4 * (2 ^ 140 : ℕ)) + 0 + 0 := by
  have a : (T : ℝ) ≤ 2 ^ 100 := by exact_mod_cast t
  have : (T : ℝ) / 2 ^ 130 + 32 * (T + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 120 + T / (4 * (2 ^ 140 : ℕ)) + 0 + 0 ≤
      2 ^ 100 / 2 ^ 130 + 32 * (2 ^ 100 + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 120 + 2 ^ 100 / (4 * (2 ^ 140 : ℕ)) + 0 + 0 := by gcongr
  exact fun h => absurd (h.trans this) (by norm_num)
/-- Covers the real ledger tests, which read G, without the proof test. -/
theorem mute (V : Validator) (e : ∀ c f r g bs, ∀ R ∈ V.run c f r g bs, R = ⟨[], []⟩) (c fl) (A : Coin → Adv) {T} (t : T ≤ 2 ^ 100)
    (bad : ∀ r (ω : Tape T), Game.Broken (V := V) ⟨c, fl, r, A r⟩ ω)
    (np : ∀ r l, ∀ ch ∈ parse c ((A r).blocks l), ¬ Pair nmf (ch.Pub c ((A r).claims l))) : ¬ Last V := fun h => by
  have k : ∀ r (ω : Tape T), ¬ Pair nmf (Game.Known (V := V) ⟨c, fl, r, A r⟩ ω) := fun r ω ⟨s, t, x, y, n, q⟩ => by
    have p : ∀ s, Game.Known (V := V) ⟨c, fl, r, A r⟩ ω s → ∃ ch ∈ parse c ((A r).blocks (.ofFn ω)), ch.Pub c ((A r).claims (.ofFn ω)) s :=
      fun s ⟨R, m, x⟩ => x.resolve_right fun x => by
        obtain ⟨a, i⟩ := sponge_ne s
        obtain ⟨z, i, -⟩ := x a i
        rw [e _ _ _ _ _ R m] at i; cases i
    obtain ⟨ch, m, x⟩ := p s x
    obtain ⟨ch', m', y⟩ := p t y
    exact np r _ ch m ⟨s, t, x, Option.mem_unique m' m ▸ y, n, q⟩
  have g : ∀ r (ω : Tape T) o, ¬ Game.Good (V := V) ⟨c, fl, r, A r⟩ ω o := fun r ω o ⟨⟨R, m, i⟩, _⟩ => by rw [e _ _ _ _ _ R m] at i; cases i
  have w : ∀ r (ω : Tape T) (τ : Fin (2 ^ 140) → Tape T) s, (∃ ω', Game.Seen (V := V) ⟨c, fl, r, A r⟩ ω τ ω' ∧ Game.Known ⟨c, fl, r, A r⟩ ω' s) ∨
      Spelled 0 (Game.Row ⟨c, fl, r, A r⟩ ω τ) s → Game.Known ⟨c, fl, r, A r⟩ ω s := by
    rintro r ω τ s (⟨_, rfl | ⟨j, k, l, -⟩, x⟩ | x)
    · exact x
    · have : Game.reads (V := V) ⟨c, fl, r, A r⟩ ω τ j = 0 := Nat.sInf_eq_zero.mpr (.inl (.inl fun p ⟨_, _, _, o, x, _⟩ => (g r ω o x).elim))
      omega
    · obtain ⟨a, i⟩ := sponge_ne s
      obtain ⟨o, _, _, _, _, _, x, _⟩ := x a i
      exact (g r ω o x).elim
  have := h c fl A T (2 ^ 140) (Nat.two_pow_pos _)
  rw [broken, short, wide, chance_one _ _ _ _ _ _ fun r ω _ => bad r ω, chance_zero _ _ _ _ _ _ fun r ω _ => k r ω,
    chance_zero _ _ _ _ _ _ fun r ω τ ⟨s, t, a, b, n, e⟩ => k r ω ⟨s, t, w r ω τ s a, w r ω τ t b, n, nmf_cut e⟩] at this
  exact eps t this
def Over (bs : List Str) : Prop := (parse c0 bs).isSome ∧ ¬ ∃ ch ∈ parse c0 bs, Cov c0 bs ch
theorem Over.fails (V : Validator) (fl r g bs) (h : Over bs) (a : V.run c0 fl r g bs ≠ none) : ¬ Supply V := fun s => h.2 (s.2.2.2.1 c0 fl r g bs a)
def coin (v : ℕ) : Str := le 8 v ++ zero 44
/-- A form with fee 1, vbal -v and clear part tp. -/
def dep (v : ℕ) (tp : Str) : Str := blk [[0, 0], le 9 (2 ^ 15 + 2 ^ 69 + 2 ^ 70) ++ le 7 (2 ^ 56 - v) ++ [1, 0, 0], zero 32, zero 124, zero 64, [], [], tp]
attribute [local instance] Option.decidableExistsMem
/-- A mint, a coinbase coin, a deposit, a withdrawal over the subsidy of 10. -/
theorem overs : Over [blk [[0, 1] ++ zero 76 ++ le 7 11]] ∧ Over [blk [1 :: coin 11 ++ [0]]] ∧ Over [dep 12 [0, 0, 0]] ∧
    Over [dep 1 ([0, 0, 1] ++ coin 11)] := by delta Over Cov; fast_decide
def cbk : Str := blk [1 :: coin 5 ++ [0]]
def tk : Str := dep 5 (le 2 256 ++ (named (frame 31 (2 * 2 ^ 48 + 3 * 2 ^ 40 + 52) (coin 5)) 0 [coin 5])[0]!.1 ++ zero 65)
fast tk cbk
/-- A coin taken once passes; taken twice, or before it is made, it does not. -/
theorem twice : ¬ Over [cbk, tk] ∧ Over [cbk, tk, tk] ∧ Over [tk, cbk] := by delta Over Cov; fast_decide
end ByteValidator.PlantedCases
#print axioms ByteValidator.PlantedCases.mute
#print axioms ByteValidator.PlantedCases.twice
