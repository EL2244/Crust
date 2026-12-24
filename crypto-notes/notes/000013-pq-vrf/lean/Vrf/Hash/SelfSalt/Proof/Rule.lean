import Vrf.Hash.SelfSalt.Proof.Bridge
import Vrf.Hash.SelfSalt.Proof.Loads
import Vrf.Math.Database.Main
import Common.Hops.Proof.Table
import Quantum.Main
/-! No pair is both forked and confirmed, and no 32 values share an answer. -/
noncomputable section
namespace Vrf.Hash.SelfSalt
open Classical Common Vrf.Database Vrf.Hash.Bias Common.Hop.Rule
open Quantum.Textbook (Calls Queries Alg random pr)
open scoped ENNReal
variable {X Msg I α β : Type} {w : ℕ} [hw : Fact (w ≤ 32)]

def Rule (w : ℕ) (A : I → Code X α) (n : ℕ) (a b : ℝ) : Prop := ∃ N,
  Resists (Frame.mark fun _ => true) (framed A) n 0 N (loads w) 32 (31 / 256 ^ w) (1 / 256 ^ w) 0 a b
omit hw in
theorem rule_counted {A : I → Code X α} {q} (h : ∀ i, Calls (A i) q) (n) :
    Rule w A n ((q + n : ℕ) * (31 / 256 ^ w) + heavy w (q + n)) (heavy w (q + n)) := ⟨q + n, by
  simpa [heavy] using Database.claim.1 _ _ _ _ _ q n 0 (loads w) 32 (31 / 256 ^ w) (1 / 256 ^ w) 0 (relayed.2 _ _ _ _ A _ q h)
    (by positivity) (by positivity) le_rfl (by decide)⟩
omit hw in
theorem rule_quantum {A : Alg I X Node α} {q d h} (c : Queries A q d h) (n) : Rule w A.shadow n
    (((q + h + n : ℕ) * (√(10 * (31 / 256 ^ w)) + heavyQ w (q + h + n))) ^ 2) (heavyQ w (q + h + n) ^ 2) := ⟨q + h + n, by
  obtain ⟨⟨-, -, -, -, fr, -⟩, -⟩ := Quantum.allClaims
  obtain ⟨e, caps⟩ := fr _ _ _ _ A (fun _ => true) 1 q d h
  rw [← e]
  simpa [heavyQ] using Database.claim.2 _ _ _ A.framed _ q d h n 0 (loads w) 32 (31 / 256 ^ w) (1 / 256 ^ w) 0 (caps c)
    (by positivity) (by positivity) le_rfl (by decide)⟩
omit hw in
theorem rom_pr (p : Code X Prop) : (rom X).Pr p = (mean (random p) ind).toReal := by
  rw [mean_ind_true, Env.Pr, rom, Env.law_random]; rfl

variable (e : Point w Msg ↪ X)
/-- The step under the fixed oracle g. -/
abbrev at_ (g : X → Node) (ρ : Half) : ℕ → Str w → Str w → Str w := step (M := Id) (fun p => g (e p)) ρ
theorem at_eq (g ρ j a b) : at_ e g ρ j a b = cw (g (e (.link ρ (ix j) a b))) := rfl
theorem fixed_step (g ρ j a b) : fixed g (step (oracle e) ρ j a b) = .pure (at_ e g ρ j a b) := rfl
theorem ix_succ (j : ℕ) : ix (j + 1) = ix j + 1 := Fin.ext (by simp [Fin.val_add])
theorem ix_parity (j : ℕ) : (ix j : ℕ) % 2 = j % 2 := by simp only [Fin.val_ofNat]; omega
variable {A : I → Code X α} {n₁ n₂ : ℕ} {a b : ℝ} {pre : Code X I}

theorem use_rule {σ : Type} (start : PMF σ) (fix : σ → Fix X) {post : I → α → Code X β} (pts : σ → β → List X) {n₃}
    (r : Rule w A (n₁ + n₂ + n₃) a b) (h₁ : Calls pre n₁) (h₂ : ∀ i a, Calls (post i a) n₂) (h₃ : ∀ s c, (pts s c).length ≤ n₃) :
    let P s := (fun _ => ()) <$> (relayOf (layer (fix s).2 pre post (pts s)) none).run (framed A)
    chance (game e start fix) P (game e start fix).wins ≤ a ∧ chance (game e start fix) P (game e start fix).Heavy ≤ b :=
  let ⟨N, r⟩ := r
  r _ _ _ _ _ _ (game e start fix) _ (game_ok e start fix N) card_load rfl fun s =>
    ⟨layer_fits _ _ _ _ A h₁ h₂ (h₃ s) fun _ => rfl, steps_none (fun _ => rfl) fun _ => rfl⟩

/-! ## The pair -/
abbrev Guess (w : ℕ) := Fin 2 × (Str w → Bool)
abbrev Cls (c : Guess w) := {l : Half × Ix × Str w × Str w // (l.2.1 : ℕ) % 2 = c.1 ∧ c.2 l.2.2.2}
def spot (c : Guess w) (l : Cls c) : X := e (.link l.1.1 l.1.2.1 l.1.2.2.1 l.1.2.2.2)
def tab (c : Guess w) (g : Cls c → Node) (z : X) : Option Node :=
  @dite _ (∃ f, spot e c f = z) (propDecidable _) (fun h => some (g h.choose)) fun _ => none
omit hw in
theorem spot_inj (c : Guess w) : Function.Injective (spot e c) := fun ⟨⟨_, _, _, _⟩, _⟩ ⟨⟨_, _, _, _⟩, _⟩ h => by
  cases e.injective h; rfl
omit hw in
theorem tab_off {c : Guess w} {g ρ} {j : Ix} {a b} (h : ¬ ((j : ℕ) % 2 = c.1 ∧ c.2 b)) : tab e c g (e (.link ρ j a b)) = none :=
  dif_neg fun ⟨⟨⟨_, _, _, _⟩, k⟩, h'⟩ => by cases e.injective h'; exact h k
omit hw in
theorem tab_on {c : Guess w} {g ρ} {j : Ix} {a b} (h : (j : ℕ) % 2 = c.1 ∧ c.2 b) : ∃ t, tab e c g (e (.link ρ j a b)) = some t :=
  ⟨_, dif_pos ⟨⟨(ρ, j, a, b), h⟩, rfl⟩⟩
def Lucky (c : Guess w) (p : Pair w) : Prop := p.j % 2 = c.1 ∧ c.2 p.b ∧ ¬ c.2 p.b'
omit hw in
theorem lucky {p : Pair w} (h : p.b ≠ p.b') : 8⁻¹ ≤ mean (unif (Guess w)) fun c => ind (Lucky c p) := by
  have i : Function.Injective ![p.b, p.b'] := by
    intro x y; fin_cases x <;> fin_cases y <;> simp [h, h.symm]
  have s : mean (unif (Str w → Bool)) (fun S => ind (S ∘ ![p.b, p.b'] = ![true, false])) = 4⁻¹ := by
    have := mean_comp i fun f => ind (f = ![true, false])
    rw [mean_ind_eq, PMF.uniformOfFintype_apply] at this
    convert this using 2
    simp only [← Nat.card_eq_fintype_card, Nat.card_fun]; simp
  have t : mean (unif (Fin 2)) (fun k => ind (k = Fin.ofNat 2 p.j)) = 2⁻¹ := by rw [mean_ind_eq, unif_apply]; simp
  rw [mean_unif_prod, show (8⁻¹ : ℝ≥0∞) = 2⁻¹ * 4⁻¹ by rw [← ENNReal.mul_inv (by simp) (by simp)]; norm_num, ← t,
    ← mean_mul_const]
  refine mean_mono _ fun k _ => ?_
  rw [← s, ← mean_mul]
  refine mean_mono _ fun S _ => ?_
  rw [← ind_and]
  exact ind_mono fun ⟨u, v⟩ => ⟨by simp [u], congrFun v 0, by simpa using congrFun v 1⟩
/-- The checks on a pair. -/
def Both (g : X → Node) (p : Pair w) : Prop :=
  p.b ≠ p.b' ∧ at_ e g p.ρ p.j p.a p.b = at_ e g p.ρ p.j p.a p.b' ∧ at_ e g p.ρ (p.j + 1) p.b p.c = p.a
def checks (p : Pair w) : Code X Prop := do
  let F := step (oracle e) p.ρ
  let u ← F p.j p.a p.b; let u' ← F p.j p.a p.b'; let a ← F (p.j + 1) p.b p.c
  pure (p.b ≠ p.b' ∧ u = u' ∧ a = p.a)
theorem fixed_checks (g p) : fixed g (checks e p) = .pure (Both e g p) := rfl
theorem both_eq (G : Code X (Pair w)) : both e G = (mean (random (G >>= checks e)) ind).toReal := rom_pr _
theorem both_le {post : I → α → Code X (Pair w)} (r : Rule w A (n₁ + n₂ + 2) a b) (h₁ : Calls pre n₁)
    (h₂ : ∀ i a, Calls (post i a) n₂) : both e (pre >>= fun i => A i >>= post i) ≤ 8 * a := by
  let start : PMF (Guess w × (X → Option Node)) := (unif _).bind fun c => (unif (Cls c → Node)).map fun g => (c, tab e c g)
  have k := (bridge pre post (game e start fun s => (s.1.1, s.2)) (·.2)
    (fun _ p => [e (.link p.ρ (ix (p.j + 1)) p.b p.c), e (.link p.ρ (ix p.j) p.a p.b')]) A
    (fun s p => (· ∧ Lucky s.1 p) <$> checks e p) (fun s p g => Both e g p ∧ Lucky s.1 p) (fun _ _ _ => rfl) _ ?_).trans
    (use_rule e start (fun s => (s.1.1, s.2)) _ r h₁ h₂ fun _ _ => le_rfl).1
  swap
  · intro s hs p g ⟨⟨_, u, v⟩, l⟩
    obtain ⟨c, -, hs⟩ := (PMF.mem_support_bind_iff ..).1 hs
    obtain ⟨T, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hs
    have j := (ix_parity p.j).trans l.1
    obtain ⟨t, ht⟩ := tab_on e (g := T) (ρ := p.ρ) (a := p.a) ⟨j, l.2.1⟩
    simp only [at_eq] at u v
    rw [ht, tab_off e fun h => l.2.2 h.2] at u
    rw [ix_succ, tab_off e (j := ix p.j + 1) fun h => parity (ix p.j) (h.1.trans j.symm)] at v
    exact ⟨p.ρ, ix p.j, p.a, p.b, p.b', p.c, _, _, t, j, ht, mem_record (by rw [ix_succ]; exact .head _), v,
      mem_record (.tail _ (.head _)), u.symm⟩
  generalize (pre >>= fun i => A i >>= post i) = G at k ⊢
  let G' : Code X (Pair w × Prop) := G >>= fun p => (fun v => (p, v)) <$> checks e p
  have m (E : Pair w → Prop) : mean (random (G >>= fun p => (· ∧ E p) <$> checks e p)) ind =
      mean (random G') fun r => ind ((r.1.b ≠ r.1.b' ∧ r.2) ∧ E r.1) :=
    le_antisymm (random_le fun g => by simp [G', fixed_seq, Bias.fixed_map, fixed_checks, Both])
      (random_le fun g => by simp [G', fixed_seq, Bias.fixed_map, fixed_checks, Both])
  have l : 8⁻¹ * mean (random (G >>= checks e)) ind ≤ mean start fun s =>
      mean (lazy (fun _ => unif Node) (G >>= fun p => (· ∧ Lucky s.1 p) <$> checks e p) s.2) ind := by
    have z (c : Guess w) (p : Code X Prop) : ((unif (Cls c → Node)).bind fun g => lazy (fun _ => unif Node) p (tab e c g)) =
        random p := Hop.Moment.fill_all (V := fun _ => Node) (spot_inj e c) (fun _ => rfl) (fun _ => rfl) _
      (fun g f => by have h : ∃ f', spot e c f' = spot e c f := ⟨f, rfl⟩; rw [tab, dif_pos h, spot_inj e c h.choose_spec])
      (fun _ _ k => dif_neg (not_exists.2 k)) p
    have y := m fun _ => True
    simp only [and_true] at y
    replace y : mean (random (G >>= checks e)) ind = _ := Eq.trans (by simp only [id_map']) y
    simp only [start, mean_bind, mean_map]
    have x (c : Guess w) : (mean (unif (Cls c → Node)) fun g => mean (lazy (fun _ => unif Node)
        (G >>= fun p => (· ∧ Lucky c p) <$> checks e p) (tab e c g)) ind) =
        mean (random G') fun r => ind ((r.1.b ≠ r.1.b' ∧ r.2) ∧ Lucky c r.1) := by
      rw [← m, ← mean_bind, z c]
    simp only [x]
    rw [mean_comm, y, ← mean_mul]
    refine mean_mono _ fun r _ => ?_
    by_cases h : r.1.b ≠ r.1.b' ∧ r.2
    · simpa only [h, ne_eq, not_false_eq_true, true_and, ind_true, mul_one] using lucky h.1
    · simp only [h, ind_false, mul_zero, zero_le]
  rw [both_eq]
  have := (ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ ind_le_one) l).trans k
  rw [ENNReal.toReal_mul] at this
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat] at this
  linarith

/-! ## The crowd -/
abbrev Many (w : ℕ) := Half × ℕ × Str w × Str w × Finset (Str w)
def Full (g : X → Node) (c : Many w) : Prop := c.2.2.2.2.card = 32 ∧ ∀ b ∈ c.2.2.2.2, at_ e g c.1 c.2.1 c.2.2.2.1 b = c.2.2.1
theorem crowd_le {post : I → α → Code X (Many w)} (r : Rule w A (n₁ + n₂ + 32) a b) (h₁ : Calls pre n₁)
    (h₂ : ∀ i a, Calls (post i a) n₂) (test : Many w → Code X Prop) (ht : ∀ c g, fixed g (test c) = .pure (Full e g c)) :
    (mean (random ((pre >>= fun i => A i >>= post i) >>= test)) ind).toReal ≤ b := by
  let pts (c : Many w) := (c.2.2.2.2.toList.take 32).map fun b => e (.link c.1 (ix c.2.1) c.2.2.2.1 b)
  have k := (bridge pre post (game e (.pure ()) fun _ => (0, fun _ => none)) (fun _ _ => none) (fun _ => pts) A
    (fun _ => test) (fun _ c g => Full e g c) (fun _ => ht) _ ?_).trans
    (use_rule e (.pure ()) (fun _ => (0, fun _ => none)) (fun _ => pts) r h₁ h₂ fun _ _ => by simp [pts]).2
  · exact (congrArg ENNReal.toReal (mean_pure () _)).symm.trans_le k
  rintro - - ⟨ρ, j, u, a, S⟩ g ⟨c, h⟩
  refine ⟨(false, ρ, ix j, u), ?_⟩
  simp only [game]
  refine c.symm.trans_le (Finset.card_le_card_of_injOn (s := S)
    (fun b => (e (.link ρ (ix j) a b), g (e (.link ρ (ix j) a b)))) (fun b hb => ?_) fun b _ b' _ k => ?_)
  · simp only [Finset.coe_filter, Set.mem_setOf_eq]
    refine ⟨?_, ⟨_, _, rfl⟩, h b hb⟩
    simp only [record, pts, List.take_of_length_le (l := S.toList) (by simpa using c.le), List.mem_toFinset, List.mem_map]
    exact ⟨_, ⟨b, by simpa using hb, rfl⟩, rfl⟩
  · exact (Point.link.inj (e.injective (Prod.mk.inj k).1)).2.2.2
end Vrf.Hash.SelfSalt
