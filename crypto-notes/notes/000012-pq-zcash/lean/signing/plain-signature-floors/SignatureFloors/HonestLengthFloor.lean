-- Part of the proof of the length bounds (definitions in ExperimentDefinitions).
import SignatureFloors.LengthFloorJoint
import SignatureFloors.HonestLengthStatement
import SignatureFloors.CutScheme
/-! Restrict the signature type to the honest strings, and cut the algorithms off at their joint bounds. -/
open Finset Real
open scoped Classical
noncomputable section
namespace PlainSigFloors
open CellLearner
section
variable {X Y M M' R0 R SK PK S S' : Type} (e : M' → M) (g : S' → S) (p : S → S')

def Late.onSig : Late X Y M' S' → Late X Y M S
  | .giveup => .giveup
  | .out m s => .out (e m) (g s)
  | .query x k => .query x fun y => (k y).onSig
  | .sample x k => .sample x fun y => (k y).onSig
  | @Late.coin _ _ _ _ Ω _ L k => .coin Ω L fun ω => (k ω).onSig
def Early.onSig : Early X Y M' S' → Early X Y M S
  | .late a => .late (a.onSig e g)
  | .query x k => .query x fun y => (k y).onSig
  | .sign m k => .sign (e m) fun s => (k (p s)).onSig
  | @Early.coin _ _ _ _ Ω _ L k => .coin Ω L fun ω => (k ω).onSig
lemma Late.onSig_ok : ∀ (a : Late X Y M' S') T, a.Plain ∧ a.Calls T →
    (a.onSig e g).Plain ∧ (a.onSig e g).Calls T
  | .giveup, _, _ => ⟨trivial, trivial⟩
  | .out _ _, _, _ => ⟨trivial, trivial⟩
  | .query _ k, _, h => ⟨fun y => (Late.onSig_ok (k y) _ ⟨h.1 y, h.2.2 y⟩).1, h.2.1,
      fun y => (Late.onSig_ok (k y) _ ⟨h.1 y, h.2.2 y⟩).2⟩
  | .sample _ _, _, h => h.1.elim
  | @Late.coin _ _ _ _ _ _ _ k, _, h => ⟨fun y => (Late.onSig_ok (k y) _ ⟨h.1 y, h.2 y⟩).1,
      fun y => (Late.onSig_ok (k y) _ ⟨h.1 y, h.2 y⟩).2⟩
lemma Early.onSig_ok : ∀ (a : Early X Y M' S') N T,
    a.Plain ∧ a.Calls N T → (a.onSig e g p).Plain ∧ (a.onSig e g p).Calls N T
  | .late a, _, _, h => a.onSig_ok e g _ h
  | .query _ k, _, _, h => ⟨fun y => (Early.onSig_ok (k y) _ _ ⟨h.1 y, h.2.2 y⟩).1, h.2.1,
      fun y => (Early.onSig_ok (k y) _ _ ⟨h.1 y, h.2.2 y⟩).2⟩
  | .sign _ k, _, _, h => ⟨fun s => (Early.onSig_ok (k (p s)) _ _ ⟨h.1 _, h.2.2 _⟩).1, h.2.1,
      fun s => (Early.onSig_ok (k (p s)) _ _ ⟨h.1 _, h.2.2 _⟩).2⟩
  | @Early.coin _ _ _ _ _ _ _ k, _, _, h => ⟨fun y => (Early.onSig_ok (k y) _ _ ⟨h.1 y, h.2 y⟩).1,
      fun y => (Early.onSig_ok (k y) _ _ ⟨h.1 y, h.2 y⟩).2⟩

variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype M'] [Nonempty M'] [Fintype R0] [Fintype R]
namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S) (f0 : X → Y) (v : ℕ)

/-- Messages in `M'`, signatures in `S'`; the verifier rejects at once where it would read more than `v` cells. -/
def narrow : Scheme X Y M' R0 R SK PK S' where
  μ := sc.μ
  coin0 := sc.coin0
  coin := sc.coin
  Gen := sc.Gen
  Sign k m r := (sc.Sign k (e m) r).bind fun s => .ret (p s)
  Ver k m s := if ((sc.Ver k (e m) (g s)).calls f0).toFinset.card ≤ v then sc.Ver k (e m) (g s) else .ret false

variable {e} (he : Function.Injective e)
include he
lemma narrow_late (pk : PK) (ms : List M') : ∀ (a : Late X Y M' S') f,
    (sc.narrow e g p f0 v).winLate pk ms a f ≤ sc.winLate pk (ms.map e) (a.onSig e g) f
  | .giveup, _ => le_rfl
  | .out m s, f => ind_mono fun H => ⟨fun c => H.1 ((List.mem_map_of_injective he).1 c), by
      have h2 := H.2
      simp only [narrow] at h2
      split_ifs at h2
      · exact h2
      · exact absurd h2 (by simp [Q.run])⟩
  | .query x k, f => narrow_late pk ms (k (f x)) f
  | .sample _ _, _ => Law.E_mono _ fun _ => narrow_late pk ms _ _
  | @Late.coin _ _ _ _ _ _ _ _, _ => Law.E_mono _ fun _ => narrow_late pk ms _ _
lemma narrow_early (sk pk f) : ∀ (a : Early X Y M' S') ms,
    (sc.narrow e g p f0 v).winEarly sk pk f a ms ≤ sc.winEarly sk pk f (a.onSig e g p) (ms.map e)
  | .late a, ms => sc.narrow_late g p f0 v he pk ms a f
  | .query x k, ms => narrow_early sk pk f (k (f x)) ms
  | .sign m k, ms => Law.E_mono _ fun r' => by
      simp only [narrow, Q.run_bind, Q.run]; exact narrow_early sk pk f _ (m :: ms)
  | @Early.coin _ _ _ _ _ _ _ _, _ => Law.E_mono _ fun _ => narrow_early sk pk f _ _
lemma narrow_adv (A) : (sc.narrow e g p f0 v).adv A ≤ sc.adv fun k => (A k).onSig e g p :=
  Law.E_mono _ fun _ => Law.E_mono _ fun _ => sc.narrow_early g p f0 v he _ _ _ _ []
omit he

variable {sc g p} {Q0 q : ℕ}
lemma narrow_card (hd : sc.DetQuery) (k m s f) :
    (((sc.narrow e g p f0 v).Ver k m s).calls f).toFinset.card ≤ v := by
  simp only [narrow]
  split_ifs with h
  · rwa [hd k _ _ f f0]
  · simp [Q.calls]
lemma narrow_det (hd : sc.DetQuery) : ((sc.narrow e g p f0 v).cut f0 Q0 q v).DetQuery := by
  intro k m s f f'
  have e : ∀ f, ((((sc.narrow e g p f0 v).cut f0 Q0 q v).Ver k m s).calls f).toFinset
      = (((sc.narrow e g p f0 v).Ver k m s).calls f).toFinset := fun f =>
    Q.cut_calls_eq false (narrow_card f0 v hd k m s f)
  rw [e, e]
  simp only [narrow]
  split_ifs
  · exact hd ..
  · rfl
lemma narrow_verT (hc : ∀ r f ρ, ((sc.verT r f ρ f).calls f0).toFinset.card ≤ v)
    (hs : ∀ r0 f m r, g (p ((sc.Sign (sc.sk r0 f) m r).run f)) = (sc.Sign (sc.sk r0 f) m r).run f) (r f ρ) :
    (sc.narrow e g p f0 v).verT r f ρ f = sc.verT r f (e ρ.1, ρ.2) f := by
  simp only [verT, narrow, Q.run_bind, Q.run]
  change (if ((sc.Ver (sc.pk r f) (e ρ.1) (g (p ((sc.Sign (sc.sk r f) (e ρ.1) ρ.2).run f)))).calls f0).toFinset.card ≤ v
    then sc.Ver (sc.pk r f) (e ρ.1) (g (p ((sc.Sign (sc.sk r f) (e ρ.1) ρ.2).run f))) else _) = _
  rw [hs]; exact if_pos (hc r f (e ρ.1, ρ.2))
lemma narrow_joint {v' : ℕ} (hb : sc.Joint Q0 q v')
    (hv : ∀ r f ρ, (sc.narrow e g p f0 v).verT r f ρ f = sc.verT r f (e ρ.1, ρ.2) f) :
    (sc.narrow e g p f0 v).Joint Q0 q v' := by
  refine ⟨hb.gen, fun r f ρ => ?_, fun r f ρ => ?_⟩
  · simp only [Scheme.V, hv]
    have := hb.run r f (e ρ.1, ρ.2)
    simpa only [Scheme.narrow, Q.calls_bind, Q.calls, List.append_nil, Scheme.V, Scheme.sk] using this
  · simp only [Scheme.V, hv]; exact hb.ver r f _
end Scheme
end

theorem honestLengthFloor : HonestLengthFloor := by
  obtain ⟨c, c0, H⟩ := lengthFloorClosed
  refine ⟨16 * c, by omega, ?_⟩
  intro X Y M R0 R SK PK S _ _ _ _ _ _ sc S0 Q0 q qs l lam hb hd hs hS h2 h1 hα l1 l2 hM hL
  obtain ⟨f0⟩ := law_nonempty (Law.pi sc.μ)
  obtain ⟨r0⟩ := law_nonempty sc.coin0
  obtain ⟨r1⟩ := law_nonempty sc.coin
  let p : S → S0 := fun s => if h : s ∈ S0 then ⟨s, h⟩ else ⟨_, hs r0 f0 (Classical.arbitrary M) r1⟩
  have hv := Scheme.narrow_verT (sc := sc) (e := id) (g := Subtype.val) (p := p) f0 q
    (fun r f ρ => by rw [Scheme.verT, hd _ _ _ f0 f]; exact hb.ver r f ρ) fun r f m r' => by
    simp only [p, dif_pos (hs r f m r')]
  have hj := Scheme.narrow_joint f0 q hb hv
  have q2 : (2 : ℝ) ≤ q := by exact_mod_cast h2
  have c1 : (1 : ℝ) ≤ c := by exact_mod_cast c0
  have L1 : 1 ≤ logb 2 q := by
    rw [le_logb_iff_rpow_le (by norm_num) (by linarith)]; simpa using q2
  have L2 : logb 2 ((2 * q : ℕ) : ℝ) = 1 + logb 2 q := by
    push_cast; rw [logb_mul (by norm_num) (by linarith), logb_self_eq_one (by norm_num)]
  push_cast at l2
  have l16 : 16 ≤ lam := by nlinarith
  have key := H X Y M R0 R SK PK S0 ((sc.narrow id Subtype.val p f0 q).cut f0 Q0 q q) Q0 q q (2 * q) qs l lam
    (Scheme.cut_bounds ..) (Scheme.narrow_det f0 q hd) (by simpa using hS) h2 (by omega) h1
    (by simp only [Scheme.alpha, Scheme.cut_acc f0 hj]
        simp only [Scheme.Acc, hv]; exact hα)
    (by push_cast; linarith) (by rw [L2]; nlinarith) (by linarith)
    (le_trans (rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hM)
    fun A N T a b d => ((Scheme.cut_adv f0 hj A).trans (sc.narrow_adv _ _ f0 q Function.injective_id A)).trans
      (hL _ N T a b fun k => Early.onSig_ok _ _ _ _ _ _ (d k))
  rw [L2] at key
  have G0 : 0 < min (qs : ℝ) (2 ^ (lam / 8)) := lt_min (by exact_mod_cast h1) (by positivity)
  generalize min (qs : ℝ) (2 ^ (lam / 8)) = G at *
  have hx : logb 2 (G / ((1 + Q0) * (q : ℝ) ^ (16 * c))) ≤ logb 2 (G / ((1 + Q0) * ((2 * q : ℕ) : ℝ) ^ c)) := by
    refine logb_le_logb_of_le (by norm_num) (by positivity) ?_
    refine div_le_div_of_nonneg_left G0.le (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [pow_mul]; refine pow_le_pow_left₀ (by positivity) ?_ _
    push_cast
    exact le_trans (by nlinarith) (pow_le_pow_right₀ (show (1 : ℝ) ≤ q by linarith) (show 2 ≤ 16 by norm_num))
  generalize logb 2 (G / ((1 + Q0) * (q : ℝ) ^ (16 * c))) = x at *
  generalize logb 2 (G / ((1 + Q0) * ((2 * q : ℕ) : ℝ) ^ c)) = x' at *
  generalize logb 2 q = L at *
  push_cast
  rcases le_total x 0 with h | h
  · have a : 1 / (16 * (c : ℝ)) * lam ^ 2 * x / L ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) h) (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) l]
  · have a : 1 / (16 * (c : ℝ)) * lam ^ 2 * x / L ^ 2 ≤ 1 / (4 * c) * lam ^ 2 * x' / (1 + L) ^ 2 :=
      calc _ = 1 / (4 * c) * lam ^ 2 * x / (2 * L) ^ 2 := by field_simp; ring
        _ ≤ 1 / (4 * c) * lam ^ 2 * x / (1 + L) ^ 2 := by gcongr; linarith
        _ ≤ _ := by gcongr
    linarith
end PlainSigFloors
#print axioms PlainSigFloors.honestLengthFloor
