import Unforgeability
open Finset SiblingCounting
set_option linter.unusedSectionVars false
namespace Walk

/-! Every check of the verifier is needed. -/
section
variable {α X Lab : Type} {N : ℕ} (H : Addr α N → X → (α → Lab) → Lab) (x : Addr α N → X) (z : α → Lab) (h w : ℕ)

/-- the verifier without the check of row j -/
def AcceptBut (j : ℕ) (root : Lab) (D : Fin N → α) (sx : ℕ → X) (sB : ℕ → α → Lab) : Prop :=
  (j ≠ 0 → H (addr h w 0 D) (sx 0) (sB 0) = root) ∧
  ∀ t : Fin N, j ≠ t + 1 → H (addr h w (t + 1) D) (sx (t + 1)) (sB (t + 1)) = sB t (D t)

/-- For every hash, that verifier takes a value s for the secret of row j that does not fit the label of the node.
No row is a second preimage, and row j is not the honest input, so the path lemma fails for it. -/
theorem check_needed (j : ℕ) (D : Fin N → α) (s : X)
    (hs : H (addr h w j D) s (hblk H x z h w (addr h w j D)) ≠ lab H x z h w (addr h w j D)) :
    ∃ sx sB, sx j = s ∧ sx j ≠ x (addr h w j D) ∧ AcceptBut H h w j (root H x z h w) D sx sB ∧
      ∀ t, ¬ TColl H x z h w D sx sB t := by
  have c := correctness H x z h w D
  refine ⟨Function.update (fun t => x (addr h w t D)) j s, fun t => hblk H x z h w (addr h w t D),
    Function.update_self .., ?_, ⟨fun n => ?_, fun t n => ?_⟩, fun t ⟨a, b⟩ => ?_⟩
  · rw [Function.update_self]; rintro rfl; exact hs rfl
  · rw [Function.update_of_ne n.symm]; exact c.1
  · rw [Function.update_of_ne n.symm]; exact c.2 t
  · by_cases e : t = j
    · subst e; rw [Function.update_self] at a; exact hs a
    · exact b (by rw [Function.update_of_ne e])
end

namespace Scheme
variable {α X X' Lab Pid Rnd Msg : Type} {N C U : ℕ} (S : Scheme α X X' Lab Pid Rnd Msg N C)
  (pid : Fin U → Pid) (coin : Fin U × Msg → Rnd) (ω : Fin U × Node α N → X)

/-- For every hash: if the public keys are distinct and the rows of the forger's output are the honest inputs,
the second-preimage reduction loses. -/
theorem not_found (A D₀) (inj : Function.Injective (S.ak pid ω))
    (hon : let o := (S.play pid coin ω A).2
      ∀ D, S.G o.2.R o.2.c (S.ak pid ω o.1.1) o.1.2 = some D → ∀ t ≤ N,
        o.2.sx t = S.sec ω o.1.1 (addr S.h S.w t D) ∧ o.2.sB t = S.block pid ω o.1.1 (addr S.h S.w t D)) :
    ¬ S.Found pid coin ω (S.toFinder A D₀) := by
  rw [S.found_rows pid coin ω A D₀ inj]
  rintro ⟨D, g, t, ht, c⟩
  exact c.2 (Prod.ext (hon D g t ht).1 (hon D g t ht).2)

/-! The forgery game is lost once a digest is covered. -/

/-- sign m₁ and m₂, and take row t from the first signature if J t holds and from the second otherwise -/
def splice (u : Fin U) (m₁ m₂ m : Msg) (J : ℕ → Bool) (σ₀ : Sig α X' Lab Rnd C) : Forger α X' Lab Pid Rnd Msg N C U :=
  fun _ _ => .ask (u, m₁) fun a => .ask (u, m₂) fun b => .done ((u, m),
    let σ₁ := a.getD σ₀; let σ₂ := b.getD σ₀
    ⟨σ₁.R, σ₁.c, fun t => if J t then σ₁.sx t else σ₂.sx t, fun t => if J t then σ₁.sB t else σ₂.sB t⟩)

/-- A digest without a randomizer, D m. If the paths of m₁ and m₂ cover that of m, two signatures give a forgery,
for every hash F and all secrets; with a budget of one message the same run does not count. The forgery holds no
second preimage. -/
theorem splice_forges [NeZero C] (D : Msg → Fin N → α) (hG : ∀ R c k m, S.G R c k m = some (D m)) (u m₁ m₂ m) (J : ℕ → Bool) (σ₀)
    (n₁ : m ≠ m₁) (n₂ : m ≠ m₂) (n : m₁ ≠ m₂)
    (hc : ∀ t ≤ N, addr S.h S.w t (D (if J t then m₁ else m₂)) = addr S.h S.w t (D m)) :
    S.Forge pid coin ω 2 (splice u m₁ m₂ m J σ₀) ∧ ¬ S.Forge pid coin ω 1 (splice u m₁ m₂ m J σ₀) ∧
      ∀ D₀, Function.Injective (S.ak pid ω) → ¬ S.Found pid coin ω (S.toFinder (splice u m₁ m₂ m J σ₀) D₀) := by
  classical
  have dg : ∀ R k m, S.digest R k m = some (0, D m) := fun R k m => by
    obtain ⟨C, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne C)
    simp [digest, hG, List.finRange_succ]
  have e : ∀ t ≤ N, (S.play pid coin ω (splice u m₁ m₂ m J σ₀)).2.2.sx t = S.sec ω u (addr S.h S.w t (D m)) ∧
      (S.play pid coin ω (splice u m₁ m₂ m J σ₀)).2.2.sB t = S.block pid ω u (addr S.h S.w t (D m)) := by
    intro t ht
    rw [← hc t ht]
    simp only [play, splice, Strat.run, sign, dg, Option.map_some, Option.getD_some]
    split_ifs <;> exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_, fun D₀ inj => S.not_found pid coin ω _ D₀ inj fun D' g => ?_⟩
  · refine ⟨fun u' T hT => ?_, by simp [play, splice, Strat.run, n₁, n₂], D m, hG .., ?_⟩
    · refine (card_le_card (t := {m₁, m₂}) fun a ha => ?_).trans card_le_two
      have := hT a ha
      simp only [play, splice, Strat.run, List.mem_cons, Prod.mk.injEq, List.not_mem_nil] at this
      simp; tauto
    · have c := correctness (S.F (pid u)) (S.sec ω u) S.z S.h S.w (D m)
      refine ⟨?_, fun t => ?_⟩
      · rw [(e 0 (by omega)).1, (e 0 (by omega)).2]; exact c.1
      · rw [(e (t + 1) t.2).1, (e (t + 1) t.2).2, (e t t.2.le).2]; exact c.2 t
  · intro f
    have := f.1 u {m₁, m₂} (by simp [play, splice, Strat.run])
    rw [card_pair n] at this; omega
  · obtain rfl : D m = D' := Option.some.inj ((hG ..).symm.trans g)
    exact e

/-- three such paths at the main parameters (h, w, L) = (4, 4, 96), no two of them equal -/
def paths (m : Fin 3) (p : Fin 95) : Fin 4 :=
  if m = 1 ∧ 60 ≤ p.val then 1 else if m = 2 ∧ 4 ≤ p.val ∧ p.val < 50 then 2 else 0
theorem paths_cover : Function.Injective paths ∧
    ∀ t ≤ 95, addr 4 4 t (paths (if t ≤ 57 then 1 else 2)) = addr 4 4 t (paths 0) := by decide +kernel

theorem main_splice [NeZero C] (S : Scheme (Fin 4) X X' Lab Pid Rnd (Fin 3) 95 C) (hh : S.h = 4) (hw : S.w = 4)
    (hG : ∀ R c k m, S.G R c k m = some (paths m)) (pid : Fin U → Pid) (coin ω u σ₀) :
    S.Forge pid coin ω 2 (splice u 1 2 0 (· ≤ 57) σ₀) ∧ ∀ D₀, Function.Injective (S.ak pid ω) →
      ¬ S.Found pid coin ω (S.toFinder (splice u 1 2 0 (· ≤ 57) σ₀) D₀) :=
  (S.splice_forges pid coin ω paths hG u 1 2 0 _ σ₀ (by decide) (by decide) (by decide)
    (by rw [hh, hw]; simpa using paths_cover.2)).imp_right And.right

/-- Proposition 9(1): if every row is a selector node, the labels alone give a forgery -/
theorem selectors_forge (hh : N < S.h) (u m R c D) (hG : S.G R c (S.ak pid ω u) m = some D) :
    S.Forge pid coin ω 0 fun _ Y => .done ((u, m), ⟨R, c, fun _ => S.zero,
      fun t => if t < N then fun d => Y u (child S.h S.w (addr S.h S.w t D) d) else S.z⟩) := by
  refine ⟨fun _ T hT => by simpa [play, Strat.run, eq_empty_iff_forall_notMem] using hT, by simp [play, Strat.run],
    D, hG, ?_⟩
  have c := correctness (S.F (pid u)) (S.sec ω u) S.z S.h S.w D
  have e : ∀ a, S.sec ω u a = S.zero := fun a => dif_neg (by omega)
  simp only [hblk_eq, e] at c
  exact c

/-- The factor 2 is needed for toCover and toFinder. With one node, two secrets and one label, the forger that guesses always wins,
never wins the cover game, and has a second preimage for half of the secrets. The set of identifiers is arbitrary, so the last term of the
bound is as small as one likes. -/
theorem factor_two (pid : Fin 1 → Pid) (ω : Fin 1 × Node Unit 0 → Bool) :
    let S : Scheme Unit Bool Bool Unit Pid Unit Unit 0 1 := ⟨0, 1, fun _ _ _ _ => (), fun _ _ _ _ => some Fin.elim0,
      .refl _, false, fun _ => ()⟩
    let A : Forger Unit Bool Unit Pid Unit Unit 0 1 1 := fun _ _ => .done ((0, ()), ⟨(), 0, fun _ => false, fun _ _ => ()⟩)
    S.Forge pid default ω 0 A ∧ ¬ S.Cover pid default ω 0 (S.toCover A) ∧
      (S.Found pid default ω (S.toFinder A Fin.elim0) ↔ ω (0, 0, Fin.elim0) = true) := by
  intro S A
  have s : ∀ u D, S.sec ω u (addr 0 1 0 D) = ω (0, 0, Fin.elim0) := fun u D =>
    (S.sec_at ω u D le_rfl Nat.one_pos).trans (congrArg ω (Prod.ext (Subsingleton.elim _ _) (Prod.ext rfl (funext fun p => p.elim0))))
  refine ⟨⟨fun _ T hT => by simpa [A, play, Strat.run, eq_empty_iff_forall_notMem] using hT,
    by simp [A, play, Strat.run], _, rfl, rfl, fun t => t.elim0⟩, ?_, ?_, fun h => ?_⟩
  · rintro ⟨_, _, _, D, _, c⟩
    rcases c 0 le_rfl with (c | ⟨_, _, _, c, _⟩) | c
    · exact Nat.lt_irrefl _ c
    · cases c
    · cases c.unique (y₁ := true) (y₂ := false) rfl rfl
  · rw [S.found_rows _ _ _ _ _ (Function.injective_of_subsingleton _)]
    rintro ⟨D, _, t, ht, c⟩
    obtain rfl := Nat.le_zero.1 ht
    rw [← s 0 D, ← Bool.not_eq_false]
    exact fun e => c.2 (Prod.ext e.symm rfl)
  · exact (S.found_rows _ _ _ _ _ (Function.injective_of_subsingleton _)).2 ⟨_, rfl, 0, le_rfl, rfl, fun e => by
      have := (Prod.mk.inj e).1.trans ((s _ _).trans h); cases this⟩

/-! What the games on the right ask for. -/

/-- a win in the cover game, if no node on a path below the selector layers is lonely, is a path covered by at most q signed paths -/
theorem cover_spec (hh : S.h ≤ N) (q B) (hc : S.Cover pid coin ω q B)
    (nl : ∀ u D, ∀ t ≤ N, S.h ≤ t → ¬ S.Lonely pid ω u (addr S.h S.w t D)) :
    ∃ u R c m D, ∃ T : Finset Msg, T.Nonempty ∧ T.card ≤ q ∧ m ∉ T ∧ S.G R c (S.ak pid ω u) m = some D ∧
      ∀ t ≤ N, S.h ≤ t → ∃ m' ∈ T, ∃ d, S.digest (coin (u, m')) (S.ak pid ω u) m' = some d ∧
        addr S.h S.w t d.2 = addr S.h S.w t D := by
  classical
  obtain ⟨c1, c2, _, D, c3, c4⟩ := hc
  set r := (B pid ω).run coin
  let T := ((r.1.filter fun p => p.1 = r.2.1.1).map Prod.snd).toFinset
  have mem : ∀ m, m ∈ T ↔ (r.2.1.1, m) ∈ r.1 := fun m => by
    simp only [T, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨p, ⟨a, b⟩, c⟩ => by rwa [← b, ← c], fun a => ⟨_, ⟨a, rfl⟩, rfl⟩⟩
  have all : ∀ t ≤ N, S.h ≤ t → ∃ m' ∈ T, ∃ d, S.digest (coin (r.2.1.1, m')) (S.ak pid ω r.2.1.1) m' = some d ∧
      addr S.h S.w t d.2 = addr S.h S.w t D := fun t ht l => by
    obtain ⟨m', d, t', a, b, c⟩ := ((c4 t ht).resolve_right (nl _ _ t ht l)).resolve_left (not_lt.2 l)
    obtain rfl : t' = t := congrArg Prod.fst c
    exact ⟨m', (mem _).2 a, d, b, c⟩
  obtain ⟨m', hm, _⟩ := all N le_rfl hh
  exact ⟨_, _, _, _, D, T, ⟨m', hm⟩, c1 _ T fun m => (mem m).1, fun c => c2 ((mem _).1 c), c3, all⟩

variable [Fintype α] [DecidableEq α] [Fintype X]

/-- lonely nodes are rare for any F: given the other secrets, at most |Lab| secrets make a node lonely -/
theorem lonely_le [Fintype Lab] (u : Fin U) (D : Fin N → α) (t : Fin (N + 1)) (ht : S.h ≤ t) :
    cnt (fun s => S.Lonely pid (Function.update ω (u, t, (addr S.h S.w t D).2) s) u (addr S.h S.w t D))
      ≤ Fintype.card Lab := by
  classical
  have bl : ∀ s, S.block pid (Function.update ω (u, t, (addr S.h S.w t D).2) s) u (addr S.h S.w t D)
      = S.block pid ω u (addr S.h S.w t D) := fun s =>
    hblk_below _ _ _ _ _ _ _ fun b hb => S.sec_update ω _ s u b fun c => by
      have := congrArg (fun p => p.2.1) c
      exact hb.ne' this
  have lb : ∀ s, S.label pid (Function.update ω (u, t, (addr S.h S.w t D).2) s) u (addr S.h S.w t D)
      = S.F (pid u) (addr S.h S.w t D) (S.emb s) (S.block pid ω u (addr S.h S.w t D)) := fun s => by
    rw [← bl s]; show S.F _ _ (S.sec _ _ _) _ = _
    rw [S.sec_at _ u D ht t.2, Function.update_self]; rfl
  rw [cnt_eq, ← card_univ]
  refine card_le_card_of_injOn (fun s => S.F (pid u) (addr S.h S.w t D) (S.emb s)
    (S.block pid ω u (addr S.h S.w t D))) (by simp) fun s hs s' _ e => ?_
  have := (mem_filter.1 (mem_coe.1 hs)).2
  unfold Lonely at this
  rw [bl, lb] at this
  exact this.unique rfl e.symm

#print axioms check_needed
#print axioms splice_forges
#print axioms main_splice
#print axioms selectors_forge
#print axioms factor_two
#print axioms cover_spec
#print axioms not_found
#print axioms lonely_le
end Scheme
end Walk
