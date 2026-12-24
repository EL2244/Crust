import Vrf.Qrom.Witness.NormalTries
import Quantum.Witness.HideCase
/-! # The premises on the outer hash hold together -/
noncomputable section
namespace Vrf.Qrom.Normal.Witness
open Classical Vrf.Core Function Vrf.Math
open Quantum (Tabled Attacker Tree Code)
open Common hiding right map_bind
open scoped ENNReal
/-- A claim on the small scheme at each size. -/
def Sized (P : (X V : Type) → [Fintype X] → [Fintype V] → [Nonempty V] → Bool → Prop) : Prop :=
  ∀ (X V : Type) [Fintype X] [Fintype V] [Nonempty V] c, P X V c
/-- The premises of (a), (b), (c) and requests in superposition on the scheme: exact and still simulators, values with chance 1/|V|, proofs
that verify, and no clash for one user. -/
def Simulated : Prop := Sized fun X V _ _ _ c => (∀ n, (∀ A, (sim X V n c).delta .closed (fun _ => unif V) A = 0) ∧
    (sim X V n c).Still (fun _ => unif V) 0 ∧ (∀ e t, NoDraw ((sim X V n c).defined e t)) ∧ (values X V n c).Short 0) ∧
  Tabled Env.closed all ∧ Spread (unif V) (1 / Fintype.card V) ∧ (∀ x, (toy X V).gapAt .closed x () = 0) ∧
  clash (named (X := X)) (sim X V 1 c) .closed (fun _ => unif V) = 0 ∧ clashes (S := users X V 1 c) (named (X := X)) .closed = 0
/-- Adv_unp is at most 1/|V| for all players. -/
def Unguessed : Prop := Sized fun X V _ _ _ c => ∀ n B,
  (probed (values X V n c) false).chance .closed (guesses _ false) B ≤ 1 / Fintype.card V
/-- The root term is needed: h classical calls of H′ gain h ε (1 - 1/|Y|)^h against both simulators, while the other terms are 0. -/
def Gains : Prop := Sized fun X V _ _ _ c => ∀ (Y : Type) [Fintype Y] [Nonempty Y] x (l : List V), l.Nodup →
  let A := tries (S := users X V 1 c) id named Y (0, x) l; let δ : ℝ := l.length / Fintype.card V * (1 - 1 / Fintype.card Y) ^ l.length
  (∀ k, Counted Sum.isLeft onHash 0 0 0 l.length (A k)) ∧
  (simulator id named (sim X V 1 c) fun _ => unif V).delta (world .closed _ (unif Y)) (fun _ => unif Y) A = δ ∧
  (honest (values X V 1 c) Y id named).delta (world .closed _ (unif Y)) (fun _ => unif Y) A = δ
/-- With 16 values and 2 outputs one call gains 1/32 under the bound 1/4. With one value and 16 outputs it gains 15/16. -/
def Numbers : Prop := let δ (V Y : Type) [Fintype V] [Nonempty V] [Fintype Y] [Nonempty Y] (v : V) :=
    (simulator id named (sim Unit V 1 true) fun _ => unif V).delta (world .closed _ (unif Y)) (fun _ => unif Y) (tries id named Y (0, ()) [v])
  δ (Fin 16) Bool 0 = 1 / 32 ∧ √(work (0 * 0) 0 1 * (1 / 16)) = 1 / 4 ∧ δ Unit (Fin 16) () = 15 / 16
/-- It asks for the output, marks in superposition the values at which H′ gives it, and tests the state. -/
def searcher : Attacker (Fin 1 → Unit) _ (Above (S := users Unit (Fin 64) 1 true) id named (Y := Bool)) Prop :=
  open Quantum.Hiding.Wit in ⟨regs 64, vec (flat 64), fun k => .ask (.inr (.output (0, ()))) fun o => .layer {0}
    (fun v => .ask (.inl (.inr (named k (0, ()), v))) fun y => .ret (if o = some y then 1 else 0))
    (.act 1 (test (vec (flat 64))) fun i => .ret (i = 1))⟩
/-- A quantum attacker with one request meets the premises of (a), (b) and (c), and (a) and (c) give it the bound 1/4. -/
def Searched : Prop := let S := users Unit (Fin 64) 1 true; let o := (hashed S Bool id named).mark
  searcher.Caps o 1 1 1 0 ∧ searcher.Meets onHash (Law.Plain o · 1) 1 1 0 ∧ (∀ v : searcher.S.V, v + v = 0) ∧
  Sends o searcher.shadow 1 ∧ (∃ enc : ∀ x, Above (S := S) id named (Y := Bool) x → ZMod 2, ∀ x, o x → Injective (enc x)) ∧
  (simulator id named (sim Unit _ 1 true) fun _ => unif _).delta (world .closed _ (unif Bool)) (fun _ => unif Bool) searcher.shadow ≤ 1 / 4 ∧
  (honest (values Unit _ 1 true) Bool id named).delta (world .closed _ (unif Bool)) (fun _ => unif Bool) searcher.shadow ≤ 1 / 4
def HoldsClaim : Prop := Simulated ∧ Unguessed ∧ Gains ∧ Numbers ∧ Searched

section
variable {X V : Type} [Fintype X] [Fintype V] [Nonempty V] {n : ℕ} {c : Bool}
theorem zero_of {Q : Type} {R : Q → Type} (E : Env Q R) {p : Prog Q R Prop} (h : Leaves Not p) : E.Pr p = 0 :=
  le_antisymm (Env.pr_le_ofReal _ le_rfl ((Env.law_true _ _).trans_le (mean_le _ fun s _ => mean_le _ fun r hr =>
    (ind_neg (lawWith_leaves h s r hr)).trans_le zero_le))) (Env.pr_nonneg _ _)
omit [Fintype X] in
theorem alone (k : Fin 1 → Unit) : Injective (named (X := X) k) := fun _ _ e => Prod.ext (Subsingleton.elim ..) (Prod.mk.inj e).2
theorem spread : Spread (unif V) (1 / Fintype.card V) := fun _ => by simp
theorem mean_keys (e : Fin n × X) (F : V → ℝ≥0∞) :
    mean (fixed (fun _ => ()) (users X V n c).start) (fun y => F ((y.2 e.1).1 e.2)) = mean (unif V) F := by
  have := congrArg (mean · F) (Tape.lazy_eq_pi (fun _ : Fin n × X => unif V) (call e))
  rw [start_keys, mean_map]
  simp only [mean_bind, fixed_call, mean_pure] at this
  exact this.symm.trans (congrArg (mean · F) (PMF.bind_pure _))
theorem mean_mem {l : List V} (hl : l.Nodup) : mean (unif V) (fun v => ind (v ∈ l)) = .ofReal (l.length / Fintype.card V) := by
  rw [mean_unif, ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    ← List.toFinset_card_of_nodup hl]
  unfold ind; congr 1; convert Finset.sum_boole (· ∈ l) Finset.univ; ext; simp
theorem mean_notMem {l : List V} (hl : l.Nodup) : mean (unif V) (fun v => ind (v ∉ l)) = .ofReal (1 - l.length / Fintype.card V) := by
  rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, ← mean_mem hl]
  exact ENNReal.eq_sub_of_add_eq (mean_ind_ne_top _ _) ((add_comm ..).trans (mean_ind_add_not ..))
theorem closedAt (S : System Empty Nothing) (h : ∀ e, ¬ S.opens [] e) (e) : ¬ System.Opened (S := S) [] e :=
  fun ⟨_, s, o⟩ => h e (List.suffix_nil.1 s ▸ o)
theorem shut (e) : ¬ System.Opened (S := users X V n c) [] e := closedAt _ (fun _ => by simp) e
theorem matched_shut {Q J Y En : Type} {R : Q → Type} {S : System Q R} {cell : En → S.Entry} {name : S.Pub → En → J}
    (M : (hashed S Y cell name).Sim) (l val k z) (h : ∀ e, owner name k z.1 = some e → ¬ System.Opened l e) :
    M.under l (matched cell name val k z) = left (right (call (R := fun _ => Y) z)) := by
  unfold matched
  cases o : owner name k z.1
  · rfl
  · exact congrArg (Prog.bind · _) (if_neg (h _ o))
end
theorem simulated : Simulated := fun X V _ _ _ c =>
  ⟨fun n => ⟨sim_delta X V n c, by rintro (⟨⟨⟩⟩ | _ | _ | ⟨⟨⟩⟩) _ ⟨⟩, fun _ _ => trivial, fun _ _ _ => trivial, fun _ p => p.elim⟩,
    Quantum.Lifting.tabled_fixed _ _, spread, fun x => zero_of _ fun _ => (by rintro (⟨⟨⟩⟩ | h); exact h rfl),
    zero_of _ (not_not.2 (alone _)), zero_of _ (Hop.leaves_map _ fun _ => not_not.2 (alone _))⟩
theorem unguessed : Unguessed := fun X V _ _ _ c n B => by
  have a := (hiddenIsUnpredictable _ _ (probed (values X V n c) false) 1).1 (fun _ => unif V) _ .closed
    (fun k => Option.toList <$> B k) (by positivity) fun _ => spread
  have b := fun A => (deltaHides _ _ _ fun _ => unif V).1 (simChecks X V n c) .closed A
  simp only [simChecks_delta, add_zero, abs_nonpos_iff] at b
  rw [b, zero_add, Nat.cast_one, one_mul] at a
  refine le_trans (Prog.Below.pr (.right _ fun y => ?_) _) a
  refine .trans (.right _ ?_) (.of_same (.of_eq ((congrArg (Prog.bind · _) (serve_map ..)).trans (Law.map_bind ..)).symm))
  rintro ⟨_ | g, s⟩
  exacts [.refl _, .pure .inl]
theorem gains : Gains := fun X V _ _ _ c Y _ _ x l hl => by
  have le : (l.length / Fintype.card V : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hl.length_le_card) (by positivity)
  have real := real_tries (S := users X V 1 c) (Y := Y) id named (0, x) hl (fun y => (y.2 0).1 x) (fun _ => rfl) (sub_nonneg.2 le)
    ((mean_keys (0, x) fun v => ind (v ∉ l)).trans (mean_notMem hl))
  have fin (M : (hashed (users X V 1 c) Y id named).Sim) (h : (world .closed _ (unif Y)).Pr
      ((M.game fun _ => unif Y).run (tries id named Y (0, x) l) ()) = 1 - (1 - 1 / Fintype.card Y) ^ l.length) : M.delta (world .closed _ (unif Y)) (fun _ => unif Y)
      (tries id named Y (0, x) l) = l.length / Fintype.card V * (1 - 1 / Fintype.card Y) ^ l.length := by
    rw [System.Sim.delta, real, h]
    have := share_le (Y := Y)
    exact (congrArg _ (by ring)).trans (abs_of_nonneg (by positivity))
  refine ⟨fun k => .classical (tries_calls ..), fin _ (ideal_tries _ _ _ _ hl (pure ()) (fun _ _ => ()) (fun _ => ((fun _ => (), (), []), []))
    rfl (fun _ => rfl) fun _ v => ?_), fin _ (ideal_tries _ _ _ _ hl (users X V 1 c).start (·.1) (fun y => ((y.1, y.2, fun _ => none), []))
    ?_ (fun _ => rfl) fun _ v => ?_)⟩
  · exact (congrArg (_ <$> ·) ((via_map ..).trans (congrArg (_ <$> ·) (matched_shut _ _ _ _ _ fun e _ => shut e))))
  · rfl
  · exact (congrArg (_ <$> ·) ((via_map ..).trans (congrArg (_ <$> ·) (matched_shut _ _ _ _ _ fun e _ => shut e))))
theorem numbers : Numbers := by
  refine ⟨(gains Unit (Fin 16) true Bool () [0] (by simp)).2.1.trans (by norm_num), ?_,
    (gains Unit Unit true (Fin 16) () [()] (by simp)).2.1.trans (by norm_num)⟩
  rw [Real.sqrt_eq_iff_mul_self_eq (by simp [work]) (by norm_num)]; norm_num [work]
theorem searched : Searched := by
  have meets (m : _ → Bool) (h : m (.inr (.output (0, ()))) = false) :
      searcher.Meets m (Law.Plain (hashed (users Unit (Fin 64) 1 true) Bool id named).mark · 1) 1 1 0 :=
    ⟨Quantum.Hiding.Wit.mass_flat, fun _ => ⟨by rw [h]; rfl, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl,
      Quantum.Hiding.Wit.test_keeps Quantum.Hiding.Wit.mass_flat, fun _ => trivial⟩⟩⟩
  obtain ⟨s, t, sp, -, c, c'⟩ := simulated Unit (Fin 64) true
  have q : √(4 * (1 / 64) : ℝ) = 1 / 4 := by rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
  refine ⟨meets _ rfl, meets _ rfl, (by decide : ∀ v : ZMod 2, v + v = 0), fun _ => ⟨le_rfl, fun _ => Hop.calls_add (n := 0) (m := 0)
    (Hop.calls_add (m := 0) (Hop.calls_each (n := 0) fun _ => ⟨le_rfl, fun _ => trivial⟩) fun _ => trivial) fun _ _ _ => trivial⟩,
    ⟨fun | .inl (.inr _), y => if y then 1 else 0 | _, _ => 0, ?_⟩, ?_, ?_⟩
  · rintro ((⟨⟨⟩⟩ | _) | _ | _ | ⟨⟨⟩⟩) ⟨⟩
    exact (by decide : Injective fun y : Bool => (if y then 1 else 0 : ZMod 2))
  · have := (pseudorandom _ _ Bool _ _ _ id named (unif Bool) _ _ _ (s 1).2.1).2 _ _ searcher.shadow 1 1 1 0 t (by positivity) (fun _ => sp)
      fun k => (counting.1 _ _ _ _ searcher _ 1 1 1 0 (meets _ rfl)).1 k _ _ (fun _ => id) (by rintro ((_ | _) | _) h <;> first | rfl | cases h)
    rw [(s 1).1, c] at this
    refine this.trans (le_of_eq ?_)
    rw [← q]; norm_num [work]
  · have := (unpredictable _ _ Bool _ _ _ (values Unit _ 1 true) id named (unif Bool) _ t 0 searcher 1 1 0 (s 1).2.2.2 (meets _ rfl)).1
    rw [c', add_zero] at this
    refine this.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (unguessed Unit _ true 1 _) (by norm_num)))
      (by norm_num)).trans (le_of_eq ?_))
    rw [Real.sqrt_eq_iff_mul_self_eq (y := 1 / 8) (by positivity) (by norm_num) |>.2 (by norm_num)]; norm_num
theorem holdsClaim : HoldsClaim := ⟨simulated, unguessed, gains, numbers, searched⟩
end Vrf.Qrom.Normal.Witness
