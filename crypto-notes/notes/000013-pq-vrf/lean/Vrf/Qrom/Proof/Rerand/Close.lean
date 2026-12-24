import Vrf.Qrom.Proof.Rerand.Core
import Quantum.Proof.LoggedTop
import Vrf.Qrom.Counted
import Vrf.Qrom.Statement.Rerand
/-! # Close samples, beside any environment of tables

A second cell at each point holds a foreign value with a chance at most `ε`. One world reads it and the other does not. -/
noncomputable section
namespace Vrf.Qrom.Rerand
open Classical Common Quantum Matrix Reset Hiding Function
open Puncture (tab Term liftMix close_real)
open scoped ENNReal
variable {Q X P α β : Type} {R : Q → Type} {S : Regs}

/-- The value that world `b` reads. -/
def reads (b : Bool) (_ : X) (r : P) (o : Option P) : P := if b then o.getD r else r
/-- The point of call number `i` among those to cells. -/
def pick (i : ℕ) : On R X P β → On R X P (Option X)
  | .ask (.inl y) k => .ask (.inl y) fun r => pick i (k r)
  | .ask (.inr x) k => if i = 0 then .ret (some x) else .ask (.inr x) fun r => pick (i - 1) (k r)
  | _ => .ret none
theorem law_marked {G σ : Type} {RG : G → Type} {a : G → Bool} {h : (x : G) → σ → PMF (RG x × σ)} (hs : Still a h) {f : Prog G RG β}
    (u : Live.Marked a f) (s) : ∃ v, lawWith h f s = .pure (v, s) := by
  induction f with
  | ret b => exact ⟨b, rfl⟩
  | draw p k ih => exact u.elim
  | ask x k ih =>
    obtain ⟨r, hr⟩ := hs x s u.1
    simpa only [lawWith, hr, PMF.pure_bind] using ih r (u.2 r)
/-- Runs a naming program on the first cells, and tells whether the second cell of its point is foreign. -/
def named (p : On R X P (Option X)) : OnTwo R X P (Option P) Prop :=
  (p.via fun | .inl y => .ask (.inl y) .ret | .inr x => .ask (.inr (.inl x)) .ret).bind fun
    | none => .ret False
    | some x => .ask (.inr (.inr x)) fun o => .ret (o ≠ none)
theorem named_le (E : Env Q R) (ρ : X → PMF P) (κ : X → PMF (Option P)) {ε : ℝ≥0∞}
    (hκ : ∀ x, Common.mean (κ x) (fun o => ind (o ≠ none)) ≤ ε) (p : On R X P (Option X)) :
    Term.val E (laws ρ κ) ⟨named p, ind⟩ ≤ ε := by
  have key (T : Side (Cells X P (Option P))) (hT : ∀ x, T (.inr x) = none) (e) :
      Quantum.mean E.answer (low (laws ρ κ) (named p) T) e (fun r => ind r.1) ≤ ε := by
    induction p generalizing T e with
    | ret o =>
      cases o with
      | none => exact (Quantum.mean_ret ..).trans_le (by simp)
      | some x =>
        refine (congrArg (Quantum.mean E.answer · e _) (low_none _ _ (hT x))).trans_le ?_
        simp only [Quantum.mean_draw, low_ret, Quantum.mean_ret]
        exact hκ x
    | draw q k ih => exact (Quantum.mean_draw ..).trans_le ((wsum_le fun b _ => ih b T hT e).trans (psum_const q _).le)
    | ask c k ih =>
      rcases c with y | x
      · exact (Quantum.mean_ask ..).trans_le ((wsum_le fun r _ => ih r.1 T hT r.2).trans (psum_const _ _).le)
      · cases h : T (.inl x) with
        | some v => exact (congrArg (Quantum.mean E.answer · e _) (low_some _ _ h)).trans_le (ih v T hT e)
        | none =>
          refine (congrArg (Quantum.mean E.answer · e _) (low_none _ _ h)).trans_le ((Quantum.mean_draw ..).trans_le
            ((wsum_le fun v _ => ih v _ (fun z => ?_) e).trans (psum_const _ _).le))
          rw [upd_ne (by simp)]; exact hT z
  rw [Term.val, Env.law, avg_bind]
  refine (wsum_le fun e _ => ?_).trans (psum_const _ _).le
  rw [Textbook.avg_map, aside_eq_low]
  exact key _ (fun _ => rfl) e

section
variable (E : Env Q R) (g : (z : X ⊕ X) → Cells X P (Option P) z)
/-- The host of world `b` on the tables `g`. -/
def world (b : Bool) := tab (V := fun _ : X => P) E fun x => reads b x (g (.inl x)) (g (.inr x))
def score (r : Option X × E.σ) : ℝ≥0∞ := ind (∃ x ∈ r.1, g (.inr x) ≠ none)
theorem world_eq (b : Bool) : (fun c => lawWith (tab E g) (both (reads b) c)) = world E g b := by
  funext c e
  rcases c with y | x
  · exact law_call _ _ _
  · simp only [both, lawWith, tab, PMF.pure_bind, world]
theorem at_both (b : Bool) (p : On R X P α) (φ e) :
    Term.at E ⟨p.via (both (reads b)), φ⟩ g e = Quantum.mean (world E g b) p e fun r => φ r.1 := by
  simp only [Term.at, Quantum.mean, law_via, world_eq]
theorem at_named (p : On R X P (Option X)) (e) : Term.at E ⟨named p, ind⟩ g e = Quantum.mean (world E g false) p e (score E g) := by
  refine (Quantum.mean_bind ..).trans ?_
  rw [Quantum.mean, Quantum.mean, law_via]
  refine tsum_congr fun r => congrArg₂ _ ?_ ?_
  · refine congrFun (congrArg (fun h => ⇑(lawWith h p e)) ?_) r
    funext c e
    rcases c with y | x <;> exact law_call _ _ _
  · rcases r with ⟨_ | x, e⟩
    · simp [score]
    · simp [score, Quantum.mean_ask, tab]
theorem world_same {x : X} (h : g (.inr x) = none) (e) : world E g true (.inr x) e = world E g false (.inr x) e := by
  simp [world, tab, reads, h]
theorem pick_hits {a : Q → Bool} (hs : Still a E.answer) {f : On R X P β} {j} (u : Reads (Sum.elim a fun _ => true) Sum.isRight f j) (e)
    (h : lawWith (world E g true) f e ≠ lawWith (world E g false) f e) :
    ∃ i < j, 1 ≤ Quantum.mean (world E g false) (pick i f) e (score E g) := by
  induction f generalizing j with
  | ret b => exact (h rfl).elim
  | draw p k ih => exact u.elim
  | ask c k ih =>
    obtain ⟨r, hr⟩ := Puncture.still_tab E hs _ c e u.1
    replace hr : world E g false c e = _ := hr
    rcases c with y | x
    · simp only [lawWith, show world E g true (.inl y) e = world E g false (.inl y) e from rfl, hr, PMF.pure_bind] at h
      obtain ⟨i, hi, l⟩ := ih r (u.2.2 r) h
      exact ⟨i, hi, by simpa only [pick, Quantum.mean_ask, hr, tsum_pure_mul'] using l⟩
    by_cases bad : g (.inr x) = none
    · simp only [lawWith, world_same E g bad, hr, PMF.pure_bind] at h
      obtain ⟨i, hi, l⟩ := ih r (u.2.2 r) h
      exact ⟨i + 1, Nat.add_lt_of_lt_sub hi, by simpa only [pick, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, Quantum.mean_ask, hr,
        tsum_pure_mul'] using l⟩
    · exact ⟨0, u.2.1, by rw [pick, if_pos rfl, Quantum.mean_ret, score, ind_pos ⟨x, rfl, bad⟩]⟩
end

theorem mix {E : Env Q R} {a : Q → Bool} (hE : Tabled E a) {t : Tree S (Q ⊕ X) (Two R fun _ => P) Prop} {ψ j q d c}
    (hψ : Quantum.mass ψ = 1) (ht : t.Caps Sum.isRight (Reads (Sum.elim a fun _ => true) Sum.isRight · j) q d c) (ρ : X → PMF P)
    (κ : X → PMF (Option P)) {ε : ℝ} (h0 : 0 ≤ ε) (hκ : ∀ x, Common.mean (κ x) (fun o => ind (o ≠ none)) ≤ .ofReal ε) :
    |E.Pr (aside (fun x => (ρ x).bind fun r => (κ x).map (·.getD r)) (t.shadow ψ)) - E.Pr (aside ρ (t.shadow ψ))| ≤
      loss j q d c ε / 2 := by
  let Pr (b : Bool) := E.Pr (aside (laws ρ κ) ((t.shadow ψ).via (both (reads b))))
  have V (b : Bool) : Term.val E (laws ρ κ) ⟨(t.shadow ψ).via (both (reads b)), ind⟩ = .ofReal (Pr b) := by
    simp only [Pr, Env.Pr]
    rw [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← mean_ind_true]; rfl
  have := (close_real S Pr (fun _ => ENNReal.toReal_nonneg) (W := q * (j * ε)) (e := c * ε) (by positivity) (by positivity) d
    fun K L x y x' y' leaf _ s r hr => ?_).1
  · have e : (fun x => (ρ x).bind fun r => (κ x).map (reads false x r)) = ρ := funext fun x =>
      (congrArg _ (funext fun r => PMF.map_const ..)).trans (PMF.bind_pure _)
    simp only [Pr, pr_same E (same_both ρ κ _ _), e] at this
    refine this.trans (le_of_eq ?_)
    rw [loss, show (d : ℝ) * (q * (j * ε)) = j * q * d * ε by ring]; ring
  have := liftMix hE (laws ρ κ) (Finset.univ : Finset (Option (Fin c ⊕ Fin q × Fin j))) ⟨(t.shadow ψ).via (both (reads s)), ind⟩
    (fun | none => ⟨(t.shadow ψ).via (both (reads !s)), ind⟩
         | some (.inl i) => ⟨named (atCall Sum.isRight Sum.getRight? t ψ i), ind⟩
         | some (.inr i) => ⟨named (atSlot (pick i.2) t ψ i.1), ind⟩)
    (fun | none => K | some (.inl _) => K | some (.inr _) => L * .ofReal (4 * (r + d))) (x + y) (x' + y') fun E hs g e => ?_
  · simp only [Fintype.sum_option, Fintype.sum_sum_type, V, ← Finset.mul_sum] at this
    refine this.trans (add_le_add_left ?_ _)
    rw [add_assoc]
    refine add_le_add_right (add_le_add (mul_le_mul_right ?_ _) (mul_le_mul_right ?_ _)) _
    · refine (Finset.sum_le_sum fun i _ => named_le E ρ κ hκ _).trans ?_
      simp [ENNReal.ofReal_mul]
    · refine (Finset.sum_le_sum fun i _ => named_le E ρ κ hκ _).trans ?_
      simp [ENNReal.ofReal_mul, mul_assoc]
  let val (b : Bool) (e : E.σ) (f : On R X P S.V) : S.V := Puncture.sure (V := fun _ => P) E (fun x => reads b x (g (.inl x)) (g (.inr x))) e f
  have hv (b f e) (u : Reads (Sum.elim a fun _ => true) Sum.isRight f j) : lawWith (world E g b) f e = .pure (val b e f, e) := by
    have h := law_marked (Puncture.still_tab (V := fun _ => P) E hs fun x => reads b x (g (.inl x)) (g (.inr x))) u.marked e
    simp only [val, Puncture.sure, dif_pos h]; exact h.choose_spec
  have form (b) : Quantum.mean (world E g b) (t.shadow ψ) e (fun r => ind r.1) = t.form (world E g b) (val b) (fun r => ind r.1) ψ e := by
    have := formed _ _ _ _ S t _ _ q d c (world E g b) (val b) (fun r => ind r.1) ψ e ht (hv b)
    rwa [hψ, ENNReal.ofReal_one, mul_one] at this
  have nm := names _ _ _ _ _ S t _ _ q d c (world E g false) (val false) (score E g) ψ e ht (hv false)
  have h1 := nm.1 (fun s f => val true s f ≠ val false s f) j pick fun e f u hh => by
    obtain ⟨i, hi, l⟩ := pick_hits E g hs u e fun n => hh (by
      rw [hv _ _ _ u, hv _ _ _ u] at n; exact congrArg Prod.fst (Game.pure_inj n))
    exact l.trans (Finset.single_le_sum (f := fun i => Quantum.mean (world E g false) (pick i f) e (score E g))
      (fun _ _ => zero_le) (Finset.mem_range.2 hi))
  have h2 := nm.2 (fun _ c => ∃ x ∈ c.getRight?, g (.inr x) ≠ none) Sum.getRight? fun e c hc =>
    ⟨by rcases c with y | x <;> simp at hc ⊢, (ind_pos hc).ge⟩
  have key := core leaf (world E g) val (bad := fun _ c => ∃ x ∈ c.getRight?, g (.inr x) ≠ none) (φ := fun r => ind r.1)
    (fun _ => ind_le_one _) (fun e c hc => by
      rcases c with y | x
      · rfl
      · exact world_same E g (not_not.1 fun n => hc ⟨x, rfl, n⟩) e) s t ψ ψ e r hr ht
  simp only [Bool.cond_self, sub_self, mass_zero, mul_zero, ENNReal.ofReal_zero, zero_add, Textbook.M, hψ, ENNReal.ofReal_one,
    mul_one, Finset.sum_range] at key h1 h2
  simp only [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type, ← Finset.mul_sum, at_both, at_named, form]
  refine key.trans ((add_le_add (add_le_add_left (mul_le_mul_right (add_le_add_right h2 _) _) _)
    (mul_le_mul_right (mul_le_mul_right h1 _) _)).trans (le_of_eq (by ring)))

/-- Two laws share a part, off a foreign mass that is their distance. -/
theorem common_part (ν ν' : PMF P) : ∃ (ρ : PMF P) (κ κ' : PMF (Option P)), ν = ρ.bind (fun r => κ.map (·.getD r)) ∧
    ν' = ρ.bind (fun r => κ'.map (·.getD r)) ∧ Common.mean κ (fun o => ind (o ≠ none)) = excess ν ν' ∧
    Common.mean κ' (fun o => ind (o ≠ none)) = excess ν ν' := by
  let m := ∑' x, min (ν x) (ν' x)
  have mt : m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (excess_add_min ν ν' ▸ le_add_self)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : PMF P, ∀ x, m * ρ x = min (ν x) (ν' x) := by
    by_cases h : m = 0
    · exact ⟨ν, fun x => by rw [h, zero_mul, ENNReal.tsum_eq_zero.1 h x]⟩
    · exact ⟨.normalize _ h mt, fun x => by
        rw [PMF.normalize_apply, mul_comm, mul_assoc, ENNReal.inv_mul_cancel h mt, mul_one]⟩
  have one (ν ν' : PMF P) (hm : excess ν ν' + m = 1) (hρ : ∀ x, m * ρ x = min (ν x) (ν' x)) : ∃ κ : PMF (Option P),
      ν = ρ.bind (fun r => κ.map (·.getD r)) ∧ Common.mean κ (fun o => ind (o ≠ none)) = excess ν ν' := by
    let w : Option P → ℝ≥0∞ | none => m | some x => ν x - ν' x
    have sum (φ : Option P → ℝ≥0∞) : ∑' o, w o * φ o = m * φ none + ∑' x, (ν x - ν' x) * φ (some x) := by
      rw [ENNReal.tsum_eq_add_tsum_ite none, ← (Option.some_injective P).tsum_eq]
      · simp [w]
      · rintro (_ | x) h <;> simp at h ⊢
    have all : ∑' o, w o = 1 := by simpa only [Pi.one_apply, mul_one] using (sum 1).trans (by simpa [excess, add_comm] using hm)
    let κ : PMF (Option P) := ⟨w, ENNReal.summable.hasSum_iff.2 all⟩
    refine ⟨κ, ext_mean fun φ => ?_,
      (sum _).trans (by simp [excess])⟩
    simp only [Common.mean_bind, Common.mean_map]
    rw [Common.mean_comm]
    refine .trans ?_ (sum _).symm
    simp only [Option.getD_none, Option.getD_some, Common.mean_const]
    rw [Common.mean, Common.mean, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    exact tsum_congr fun x => by rw [← mul_assoc, hρ, ← add_mul, add_comm, tsub_add_min]
  obtain ⟨κ, h⟩ := one ν ν' (excess_add_min ..) hρ
  obtain ⟨κ', h'⟩ := one ν' ν (excess_comm ν ν' ▸ excess_add_min ..) fun x => min_comm (ν x) _ ▸ hρ x
  exact ⟨ρ, κ, κ', h.1, h'.1, h.2, excess_comm ν ν' ▸ h'.2⟩
/-- **Close samples.** -/
theorem close {E : Env Q R} {a : Q → Bool} (hE : Tabled E a) {p : On R X P Prop} {j q d c}
    (hp : Counted (Sum.elim a fun _ => true) Sum.isRight j q d c p) (ν ν' : X → PMF P) {ε : ℝ} (h0 : 0 ≤ ε)
    (h : ∀ x, excess (ν x) (ν' x) ≤ .ofReal ε) : |E.Pr (aside ν p) - E.Pr (aside ν' p)| ≤ loss j q d c ε := by
  obtain ⟨B, caps, same⟩ := hp
  choose ρ κ κ' e e' b b' using fun x => common_part (ν x) (ν' x)
  have u := mix hE caps.1 (caps.2 ()) ρ κ h0 fun x => (b x).trans_le (h x)
  have u' := mix hE caps.1 (caps.2 ()) ρ κ' h0 fun x => (b' x).trans_le (h x)
  rw [← funext e] at u; rw [← funext e'] at u'
  rw [pr_same E (same.aside ν), pr_same E (same.aside ν'), Attacker.shadow]
  rw [abs_le] at *; constructor <;> linarith [u.1, u.2, u'.1, u'.2]
end Vrf.Qrom.Rerand
