import KeysThatCompose.Background.Matching
import KeysThatCompose.Reduction.Ties

/-!
# Eight tournaments identify every letter (Sections 4 and 10.4)

We are given eight tournaments on the letters, and their images under an unknown key. In the first, pick a letter `v`
that wins a middling share of its games. After a guess at its image, the set of letters that it beats is known on both
sides. Count the wins of every letter against this set in the other seven tournaments. If the tournaments are relabeled
independently at random, these counts tell all letters apart, and matching them on the two sides gives the key.
-/

noncomputable section
namespace KeysThatCompose
open Complexity Filter Finset

section
variable {n : ℕ}

/-- The wins of `x`, in each of the last seven tournaments, against the letters that `v` beats in the first. -/
def record (Γ : Fin 8 → Games n) (v x : Fin n) : Fin 7 → ℕ := fun r => wins (Γ r.succ) {y | Γ 0 v y} x

/-- Guess that the key sends `v` to `v'`, and match the letters by their records. -/
def identify (Γ Γ' : Fin 8 → Games n) (v v' : Fin n) : Key n :=
  matchColors (fun x => record Γ v x) fun x => record Γ' v' x

/-- Every key is found from the images of the tournaments under it, given the right guess at one letter. -/
def Identifies (Γ : Fin 8 → Games n) : Prop := ∃ v, ∀ g : Key n, identify Γ (fun r => relabel g (Γ r)) v (g v) = g

theorem record_relabel (Γ : Fin 8 → Games n) (g : Key n) (v x : Fin n) :
    record (fun r => relabel g (Γ r)) (g v) (g x) = record Γ v x := by
  funext r
  unfold record wins
  exact (card_equiv g fun _ => by simp).symm

theorem identifies_of_injective {Γ : Fin 8 → Games n} {v : Fin n} (distinct : Function.Injective (record Γ v)) :
    Identifies Γ :=
  ⟨v, fun g => matchColors_eq distinct (record_relabel Γ g v)⟩

/-- Two letters seldom tie in all of seven tournaments. Here `t` is the cube root of the number of letters. -/
theorem pr_seven_ties_le {Γ : Fin 7 → Games n} (tournament : ∀ r, IsTournament (Γ r)) {A : Finset (Fin n)}
    (middling : Middling A) {t : ℝ} (cube : n = t ^ 3) (large : 40320 ≤ t) :
    (((unif (Key n)).iid (Fin 7)).pr fun ρ => ∃ p : Fin n × Fin n,
      p.1 ≠ p.2 ∧ ∀ r, wins (relabel (ρ r) (Γ r)) A p.1 = wins (relabel (ρ r) (Γ r)) A p.2) ≤ 40 ^ 7 / t := by
  have pos : 0 < t := by linarith
  refine (Law.pr_exists_le_card_mul_const _ (p := (40 / t) ^ 7) fun p => ?_).trans_eq ?_
  · obtain ⟨x, y⟩ := p
    by_cases same : x = y
    · exact (Law.pr_eq_zero _ fun _ tie => tie.1 same).trans_le (by positivity)
    refine (Law.pr_mono _ fun _ => And.right).trans ?_
    rw [Law.iid, Law.pr_pi_forall _ fun r ρ => wins (relabel ρ (Γ r)) A x = wins (relabel ρ (Γ r)) A y]
    refine (Finset.prod_le_prod₀ (fun _ _ => Law.pr_nonneg ..) fun r _ =>
      ties_are_rare (tournament r) middling same cube large).trans_eq ?_
    rw [prod_const, card_univ, Fintype.card_fin]
  · rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, cube]
    field_simp

/-- **Eight tournaments identify every letter,** except with probability `40⁷ n^(-1/3)`. This bound is why the main
theorem needs so very many letters. -/
theorem eight_tournaments {Γ : Fin 8 → Games n} (tournament : ∀ r, IsTournament (Γ r)) {t : ℝ} (cube : n = t ^ 3)
    (large : 40320 ≤ t) :
    1 - 40 ^ 7 / t ≤ ((unif (Key n)).iid (Fin 8)).pr fun ρ => Identifies fun r => relabel (ρ r) (Γ r) := by
  rw [Law.iid, Law.pi_finCons, Law.pr_bind]
  refine Law.const_le_ex _ fun first => ?_
  have many : (10 : ℝ) < n := by linarith [le_self_pow₀ (a := t) (by linarith) three_ne_zero]
  obtain ⟨v, middling⟩ := ((tournament 0).relabel first).exists_middling (by exact_mod_cast many)
  refine (sub_le_sub_left (pr_seven_ties_le (fun r => tournament r.succ) middling cube large) 1).trans ?_
  rw [← Law.pr_not, Law.pr_map]
  refine Law.pr_mono _ fun ρ noTies => identifies_of_injective (v := v) fun x y same => ?_
  by_contra ne
  exact noTies ⟨(x, y), ne, fun r => congrFun same r⟩

end

/-- With enough letters, they do so nine times out of ten. -/
theorem eventually_identifies : ∀ᶠ n in atTop, ∀ Γ : Fin 8 → Games n, (∀ r, IsTournament (Γ r)) →
    9 / 10 ≤ ((unif (Key n)).iid (Fin 8)).pr fun ρ => Identifies fun r => relabel (ρ r) (Γ r) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ((10 * 40 ^ 7 : ℝ) ^ 3)] with n huge Γ tournament
  obtain ⟨t, nonneg, cube⟩ : ∃ t : ℝ, 0 ≤ t ∧ n = t ^ 3 :=
    ⟨_, by positivity, (Real.rpow_inv_natCast_pow n.cast_nonneg three_ne_zero).symm⟩
  have large : 10 * 40 ^ 7 ≤ t := le_of_pow_le_pow_left₀ three_ne_zero nonneg (cube ▸ huge)
  have small : 40 ^ 7 / t ≤ 1 / 10 := by rw [div_le_iff₀ (by linarith)]; linarith
  linarith [eight_tournaments tournament cube (by linarith)]

@[ptime] theorem ptime_identify {α : Type} {e : α → Tree} {n : α → ℕ} {Γ Γ' : ∀ a, Fin 8 → Games (n a)}
    {v v' : ∀ a, Fin (n a)} (hn : PTime e n) (hΓ : PTime e Γ) (hΓ' : PTime e Γ') (hv : PTime e v) (hv' : PTime e v') :
    PTime e fun a => identify (Γ a) (Γ' a) (v a) (v' a) := by
  unfold identify record wins
  ptime

end KeysThatCompose
