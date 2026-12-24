import Validator.Planted.PublicStrings
import Validator.ValidatorProofs.FormlessBlocks
import Validator.ValidatorProofs.LedgerAccepts
import Validator.ValidatorParts.Validator
/-! The two hypotheses of Level can hold while V accepts: on blocks without forms the finder sees the public strings only. -/
open Classical
namespace ByteValidator.PlantedCases
open Formless
/-- Every report on bs is empty. -/
def Bare (V : Validator) (c : Cfg) (fl : V.Files) (bs : List Str) : Prop := ∀ r g, ∀ R ∈ V.run c fl r g bs, R = ⟨[], []⟩
/-- The program asks what it likes, and ends in the blocks bs and the notes cl. -/
def Fixed (A : Coin → Adv) (bs : List Str) (cl : List Note) : Prop := ∀ r l, (A r).blocks l = bs ∧ (A r).claims l = cl
section
variable {V : Validator} {c fl A bs cl} (a : Fixed A bs cl) (e : Bare V c fl bs) (np : ∀ ch ∈ parse c bs, ¬ Pair nmf (ch.Pub c cl)) (T N : ℕ)
include a e np
theorem bare_zero : short V c fl A T N = 0 ∧ wide V c fl A T N = 0 := by
  have e : ∀ r (ω : Tape T), ∀ R ∈ Game.report (V := V) ⟨c, fl, r, A r⟩ ω, R = ⟨[], []⟩ := fun r ω R m => e r _ R (by rw [← (a r (.ofFn ω)).1]; exact m)
  have k : ∀ r (ω : Tape T), ¬ Pair nmf (Game.Known (V := V) ⟨c, fl, r, A r⟩ ω) := fun r ω ⟨s, t, x, y, n, q⟩ => by
    have p : ∀ s, Game.Known (V := V) ⟨c, fl, r, A r⟩ ω s → ∃ ch ∈ parse c bs, ch.Pub c cl s := fun s ⟨R, m, x⟩ => by
      rw [← (a r (.ofFn ω)).1, ← (a r (.ofFn ω)).2]
      refine x.resolve_right fun x => ?_
      obtain ⟨a, i⟩ := sponge_ne s
      obtain ⟨z, i, -⟩ := x a i
      rw [e _ _ R m] at i; cases i
    obtain ⟨ch, m, x⟩ := p s x
    obtain ⟨ch', m', y⟩ := p t y
    exact np ch m ⟨s, t, x, Option.mem_unique m' m ▸ y, n, q⟩
  have g : ∀ r (ω : Tape T) o, ¬ Game.Good (V := V) ⟨c, fl, r, A r⟩ ω o := fun r ω o ⟨⟨R, m, i⟩, _⟩ => by rw [e _ _ R m] at i; cases i
  have w : ∀ r (ω : Tape T) (τ : Fin N → Tape T) s, (∃ ω', Game.Seen (V := V) ⟨c, fl, r, A r⟩ ω τ ω' ∧ Game.Known ⟨c, fl, r, A r⟩ ω' s) ∨
      Spelled 0 (Game.Row ⟨c, fl, r, A r⟩ ω τ) s → Game.Known ⟨c, fl, r, A r⟩ ω s := by
    rintro r ω τ s (⟨_, rfl | ⟨j, k, l, -⟩, x⟩ | x)
    · exact x
    · have : Game.reads (V := V) ⟨c, fl, r, A r⟩ ω τ j = 0 := Nat.sInf_eq_zero.mpr (.inl (.inl fun p ⟨_, _, _, o, x, _⟩ => (g r ω o x).elim))
      omega
    · obtain ⟨a, i⟩ := sponge_ne s
      obtain ⟨o, _, _, _, _, _, x, _⟩ := x a i
      exact (g r ω o x).elim
  exact ⟨chance_zero _ _ _ _ _ _ fun r ω _ => k r ω,
    chance_zero _ _ _ _ _ _ fun r ω τ ⟨s, t, a, b, n, e⟩ => k r ω ⟨s, t, w r ω τ s a, w r ω τ t b, n, nmf_cut e⟩⟩
/-- Both hypotheses of Level on pairs hold, for every T and N. -/
theorem bare_priced : short V c fl A T N ≤ T / 2 ^ 127 ∧ wide V c fl A T N ≤ T * (1 + reruns V c fl A T N) / (0.7071 * 2 ^ 240) := by
  have : 0 ≤ reruns V c fl A T N := by unfold reruns mean; positivity
  rw [(bare_zero a e np T N).1, (bare_zero a e np T N).2]
  exact ⟨div_nonneg (Nat.cast_nonneg _) (by norm_num), div_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg zero_le_one this)) (by norm_num)⟩
end
theorem step_log {c net g s b s' k} (h : LS.step c net g s b = some (s', k)) (e : k.ys = []) : rlog k.cols = none := by
  have B := @Option.bind_eq_some_iff
  obtain ⟨cs, -, h⟩ := B.1 h; obtain ⟨⟨⟨ms, fs⟩, r0⟩, hu, h⟩ := B.1 h; obtain ⟨v, hv, h⟩ := B.1 h; obtain ⟨_, -, h⟩ := B.1 h
  obtain ⟨_, -, h⟩ := B.1 h; obtain ⟨zs, hz, h⟩ := B.1 h
  iterate 4 obtain ⟨_, -, h⟩ := B.1 h
  obtain ⟨w, hw, h⟩ := B.1 h; obtain ⟨_, ht, h⟩ := B.1 h
  iterate 2 obtain ⟨_, -, h⟩ := B.1 h
  obtain ⟨_, -, ⟨⟩⟩ := B.1 h
  cases e; cases mines_nil hz; cases hv; cases hw
  exact no_log hu (test_ok.1 ht)
theorem run_bare {X : Type} {M : Mods X} {c fl g} : ∀ {bs : List Str} {v v' : VS}, bs.foldlM (VS.step M c fl g) v = .ok v' →
    ∃ ks, LS.run c fl.net g v.s bs = some (v'.s, ks) ∧ (ks.flatMap (·.ys) = [] → v'.R = v.R)
  | [], _, _, h => pure_ok.1 h ▸ ⟨_, rfl, fun _ => rfl⟩
  | b :: bs, v, _, h => by
    simp only [List.foldlM_cons, VS.step, bind_ok, orE_ok, pure_ok, test_ok] at h
    obtain ⟨_, ⟨q, e, m, -, r, p, -, -, rfl⟩, t⟩ := h
    obtain ⟨ks, t, k⟩ := run_bare t
    refine ⟨q.2 :: ks, by rw [LS.run, e]; exact congrArg (Option.map _) t, fun x => ?_⟩
    obtain ⟨x, y⟩ := List.append_eq_nil_iff.1 (List.flatMap_cons ▸ x)
    simp only [proofs, bind_ok, orE_ok, pure_ok, x, step_log e x] at p
    obtain ⟨_, ⟨⟩, _, ⟨⟩, -, -, _, ⟨⟩, rfl⟩ := p
    exact k y
/-- On a chain without forms the validator reports no seal and no octet. -/
theorem mkV_bare {X : Type} (M : Mods X) {c fl bs} (h : ∀ ch ∈ parse c bs, ch.forms = []) : Bare (mkV M) c fl bs := fun r g R e => by
  obtain ⟨v', e0, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨v, e1, e2⟩ := Option.bind_eq_some_iff.1 e0
  unfold VS.init at e1
  split at e1 <;> [skip; cases e1]
  obtain ⟨s0, e3, rfl⟩ := Option.map_eq_some_iff.1 e1
  obtain ⟨ks, t, k⟩ := run_bare (M := M) (c := c) (fl := fl) (g := g) (bs := bs) (v := ⟨s0, .init, ⟨[], []⟩, []⟩) (v' := v') (by
    revert e2; cases bs.foldlM (VS.step M c fl g) _ <;> rintro ⟨⟩; rfl)
  obtain ⟨p, -, u⟩ := (ledgerV_ok c fl.net g bs _ ks (by rw [ledgerV, e3]; exact t)).1
  exact k (List.map_eq_nil_iff.1 (u.forms.symm.trans (h _ p)))
theorem theV_bare {c fl bs} (h : ∀ ch ∈ parse c bs, ch.forms = []) : Bare theV c fl bs := mkV_bare theM h
theorem theV_empty (c fl) : Bare theV c fl [] := theV_bare fun _ h => by cases h; rfl
/-- For theV on a small chain without forms, whose listed strings have different digests. -/
theorem theV_priced {c fl A bs cl ch} (a : Fixed A bs cl) (p : parse c bs = some ch) (f : ch.forms = []) (s : Small c ch) (n : Clean (pubs c ch cl)) (T N : ℕ) :
    short theV c fl A T N ≤ T / 2 ^ 127 ∧ wide theV c fl A T N ≤ T * (1 + reruns theV c fl A T N) / (0.7071 * 2 ^ 240) :=
  bare_priced a (theV_bare fun _ h => Option.mem_unique h p ▸ f) (fun _ h => Option.mem_unique h p ▸ no_pair s n) T N
/-- On the empty chain the list does not depend on the net. -/
theorem empty_priced (n : Clean (pubs c0 ⟨0, [], []⟩ [])) (c fl) {A} (a : Fixed A [] []) (T N : ℕ) :
    short theV c fl A T N ≤ T / 2 ^ 127 ∧ wide theV c fl A T N ≤ T * (1 + reruns theV c fl A T N) / (0.7071 * 2 ^ 240) :=
  theV_priced a rfl rfl ⟨nofun, Nat.zero_le _, Nat.zero_le _⟩ (by simpa only [pubs, Chain.flc, Chain.key, Chain.file, List.filter_nil, List.flatMap_nil] using n) T N
end ByteValidator.PlantedCases
#print axioms ByteValidator.PlantedCases.theV_priced
#print axioms ByteValidator.PlantedCases.empty_priced
