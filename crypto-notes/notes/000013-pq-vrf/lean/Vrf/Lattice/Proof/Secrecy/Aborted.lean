import Vrf.Lattice.Proof.Secrecy.AbortedReal
import Vrf.Qrom.Played
import Vrf.Core.Proof.Tables
/-! # Steps 2 to 4 of Theorem 4, from Vrf.Aborts.Claim -/
noncomputable section
namespace Vrf.Lattice.Secrecy
open Classical Common Core Streams Math Prog Qrom
variable {P : Params} {D : Player P Prop} {q d h N : ℕ}

instance (c : Bytes ⊕ Ask) : Nonempty (Reply P c) := by
  rcases c with p | x | (_ | _) | x
  exacts [inferInstanceAs (Nonempty P.Stream), ⟨none⟩, ⟨(none, [], none, [])⟩, ⟨none⟩, ⟨()⟩]
theorem route_other {p : Bytes} (c : kind P p ≠ .hash 1) : route P p = call (R := Answers P) (.other p) := if_neg c
theorem route_request (k : Public P) (x : Input) {t : Fin 256} (c : t ≠ 1) (v : Bytes) :
    route P (hashIn P k.pk x t v) = call (R := Answers P) (.other (hashIn P k.pk x t v)) :=
  route_other (by simpa [kind_hash (pk_length k)] using c)
theorem outside_counted (f : Fair P D q d h N) {a o : Calls P → Bool} (a₁ : ∀ z, a (.other z)) (a₂ : ∀ z, a (.hash z))
    (o₁ : ∀ z, o (.other z) = false) (o₂ : ∀ r, o (.attempt r) = false) (k : Key P) : Counted a o 1 q d h (outside P D k) := by
  have := around _ _ _ _ _ _ _ _ D (honest (route P) (fun r _ _ => call (R := Answers P) (.attempt r)) true (pure k)) _ _
    a o 1 q d h 1 0 0 0 f.1 (fun c s u => ?_) (fun _ => Proof.own_zero (fun c s u => ?_) _ _) fun _ _ => trivial
  · rw [show 0 + 0 + 0 + 1 * h = h by omega] at this
    exact ((plays _ _ _ _ _ _ _ _ _ _).2.2.2.2 _ this).1 ()
  · rcases c with p | c
    · refine ⟨route P p, ?_, rfl⟩
      unfold route; split
      exacts [⟨a₂ _, Bool.toNat_le _, fun _ => trivial⟩, ⟨a₁ _, Bool.toNat_le _, fun _ => trivial⟩]
    · cases u
  · rcases c with p | c
    · exact (u rfl).elim
    · refine (host_avoids s (fun x => ?_) (fun x v => ?_) (fun _ _ _ _ _ _ => .call (by simp [o₂])) _ c).calls <;>
        rw [route_request _ _ (by decide)] <;> exact .call (by simp [o₁])
theorem outside_calls (f : Fair P D q d h N) {o : Calls P → Bool} (o₁ : ∀ z, o (.other z) = false) (o₂ : ∀ z, o (.hash z) = false)
    (k : Key P) : Law.Calls o (outside P D k) (4096 * N) := by
  rw [outside, run_honest, pure_bind]
  refine Hop.calls_add (n := 4096 * N) (m := 0) (calls_serve_mul (m := (!·.isLeft)) (fun c s => ?_) (f.2 _) _) fun _ => trivial
  refine (host_calls (fun p => ?_) (fun _ _ _ => ?_) (pure s.1) c s).law
  · unfold route; split
    exacts [.call_zero (o₂ _) _, .call_zero (o₁ _) _]
  · exact .call_one _
theorem only_of_avoids {E : Walk.Request P → Prop} {p : Prog (Calls P) (Answers P) Prop}
    (a : Avoids (fun c => ∃ r, c = .attempt r ∧ ¬ E r) p) : Aborts.Only E p := by
  induction p with
  | ret => trivial
  | draw _ _ ih => exact fun b => ih b (a b)
  | ask c k ih => exact ⟨fun r e => by_contra fun n => a.1 ⟨r, e, n⟩, fun v => ih v (a.2 v)⟩
attribute [local irreducible] kind in
/-- Each attempt is asked under the key, with the claim of its input. -/
theorem outside_only {E : Walk.Request P → Prop} (k : Key P)
    (e : ∀ x b c, claimOf P (dot P b k.2.k) = some c → E (k.2, ⟨k.1.K, k.1.K7, k.1.pk, x, b, c⟩)) : Aborts.Only E (outside P D k) := by
  let C (c : Calls P) : Prop := ∃ r, c = .attempt r ∧ ¬ E r
  have R (p) : Avoids C (route P p) := by
    unfold route; split <;> exact ⟨fun ⟨_, v, _⟩ => (nomatch v), fun _ => trivial⟩
  have step (c) (s : Key P × Memo P) (i : s.1 = k) :
      Avoids C (hostOf (route P) (fun r _ _ => call (R := Answers P) (.attempt r)) true c s) := by
    subst i
    rcases c with p | c
    · exact Avoids.map _ (R p)
    · refine host_avoids (H := route P) (att := fun r _ _ => call (R := Answers P) (.attempt r)) (memo := true) s (fun _ => R _)
        (fun _ _ => R _) (fun x b c _ _ u => ?_) (pure s.1) c
      refine ⟨fun ⟨r, v, n⟩ => ?_, fun _ => trivial⟩
      exact n (Aborts.Call.attempt.inj v ▸ e x b c u)
  have := avoids_serve (I := fun s : Key P × Memo P => s.1 = k)
    (fun c s i => ⟨step c s i, hostOf_keeps c i⟩) (D fun _ => k.1.pk) (s := (k, [])) rfl
  rw [outside, run_honest, pure_bind]
  exact only_of_avoids (this.map _)
theorem heaviest_le (K : Head P) (K7 : Binding P) : heaviest K K7 ≤ 1 := iSup_le fun _ => PMF.coe_le_one ..
/-- A point fixes the binding cells. -/
theorem spread (r : Walk.Request P) : Spread (((Walk.exact P).start r).map (Walk.point r)) (heaviest r.2.K r.2.K7).toReal := fun a => by
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (heaviest_le ..)) ?_
  by_cases e : ∃ y, Walk.point r y = a
  · obtain ⟨y, rfl⟩ := e
    refine le_trans ?_ (le_iSup _ (bindCells r.2.K7 y.1 (y.expand r.2.K)))
    rw [← mean_ind_eq, ← mean_ind_eq, mean_map, mean_map]
    refine mean_ind_mono _ fun y' _ u => ?_
    have := ((hashIn_inj rfl).1 u).2.2.2
    simp only [State.message, firstMessage, List.append_assoc, List.append_cancel_left_eq] at this
    exact List.append_inj_left this (bindCells_length.trans bindCells_length.symm)
  · rw [← mean_ind_eq, mean_map, (mean_ind_eq_zero ..).2 fun y _ u => e ⟨y, u⟩]; exact zero_le
/-- The keys on which the exact prover has the simulator's law. -/
def Good (k : Key P) : Prop := k.2.Small ∧ k.2.Short P.a ∧ k.2.s0.inner k.2.s0 = P.weight ∧ ∃ A A7, k = made k.2 k.1.repeats A A7
theorem bad_le (long : Long P) {a : ℝ} (s : ShortKeys P a) : mass ((rom P).law (idealKey P)) {k | ¬ Good k} ≤ 2⁻¹ ^ a := by
  refine le_trans (ENNReal.toReal_mono (by rw [← mean_ind]; exact mean_ind_ne_top _ _) ?_) s
  rw [← mean_ind, ← mean_ind, mean_idealKey]
  refine mean_mono _ fun S hS => mean_le _ fun rep _ => mean_le _ fun A _ => mean_le _ fun A7 _ => ind_mono fun n u => ?_
  exact n ⟨Walk.small_of_mem hS, u, Walk.weight_of_mem long.2.2.1 hS, A, A7, rfl⟩
theorem heavy_le {c : ℕ} (t : Tags P c) : mean ((rom P).law (idealKey P))
    (fun k => if Good k then .ofReal (heaviest k.1.K k.1.K7).toReal else 0) ≤ .ofReal (2⁻¹ ^ (c / 2)) := by
  rw [mean_idealKey]
  refine mean_le _ fun S _ => mean_le _ fun rep _ => le_trans ?_ ((t S).1.trans_eq ?_)
  · simp only [mean_bind', mean_pure']
    refine mean_mono _ fun A _ => mean_mono _ fun A7 _ => ?_
    split
    exacts [ENNReal.ofReal_toReal_le, zero_le]
  · rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

theorem aborted : Aborted := by
  intro claim P _ rule D q d h N ok f a b c pre short ⟨η₁, η₂, p₁, p₂, sum, ready⟩ tags n e gap base
  have := claim _ _ _ _ _ _ _ _ Walk.point Walk.shown (rom P) (idealKey P) (outside P D) (Walk.specified P rule) (Walk.exact P)
    (fun r => Walk.simulate r.2) Good (fun k => (heaviest k.1.K k.1.K7).toReal) e η₁ η₂ {.walk, .bound, .guard} q d h (4096 * N)
    (Proof.whole_tabled (Proof.whole_random _) _) (fun v u => by cases v <;> simp_all [Walk.shown]) 
    (outside_counted f (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl) (outside_calls f (fun _ => rfl) fun _ => rfl)
    (by positivity) p₁ p₂ (heavy_le tags) fun k g => outside_only k fun x b c u => by
      obtain ⟨s₁, s₂, s₃, A, A7, e⟩ := g
      have o : Walk.Honest (k.2, ⟨k.1.K, k.1.K7, k.1.pk, x, b, c⟩) := by
        have := Walk.honest_of_claimOf A A7 s₁ s₂ s₃ k.1.pk x u
        rwa [show Head.make A k.2 = k.1.K by rw [e]; rfl, show Binding.make A7 k.2 = k.1.K7 by rw [e]; rfl] at this
      exact ⟨spread (k.2, _), ready rule pre _ o⟩
  have card : (({.walk, .bound, .guard} : Finset (Verdict P)).card : ℝ) = 3 := by
    rw [Finset.card_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩]; norm_num
  have t : (η₁ + η₂) * tries P D ≤ 2⁻¹ ^ b * tries P D := mul_le_mul_of_nonneg_right sum ENNReal.toReal_nonneg
  have s := bad_le ok.long short
  rw [← fresh_eq ok.long] at this
  simp only [card, Nat.cast_mul, Nat.cast_ofNat, show (2 * 3 + 1 : ℝ) = 7 by norm_num] at this
  exact ⟨this.1.trans (add_le_add_left (add_le_add s t) _), fun z => (this.2 z).trans (add_le_add_left (add_le_add s t) _)⟩
end Vrf.Lattice.Secrecy
