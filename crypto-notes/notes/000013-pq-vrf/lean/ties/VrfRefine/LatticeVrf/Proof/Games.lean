import VrfRefine.LatticeVrf.Statement.Games
import VrfRefine.LatticeVrf.Proof.Prove
import Vrf.Core.Proof.Recode
import Vrf.Core.Proof.Tables
import Vrf.Lattice.Main
/-! # From the calls to the games -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice Vrf.Core Classical Quantum MeasureTheory
open Common (Bytes Env sample unif Prog)
variable {α : Type}
theorem result_of {c : Result α} {a d : α} (h : c ⦃ r => r = a ⦄) : result c d = a := by
  obtain ⟨r, rfl, rfl⟩ := WP.spec_imp_exists h
  have h : ∃ b, (ok r : Result α) = .ok b := ⟨r, rfl⟩
  rw [result, dif_pos h]; simp
theorem onBytes_fits (b : Bytes) (h : b.length ≤ Usize.max) : ∃ s : Slice U8, bytes s.val = b ∧ ∀ k : Slice U8 → Result α, onBytes b k = k s := by
  obtain ⟨v, e, hv⟩ := WP.spec_imp_exists (vec_spec b h)
  exact ⟨v.deref, by simpa using hv, fun k => by rw [onBytes, e, bind_tc_ok]⟩
theorem onBytes_long (b : Bytes) (h : ¬ b.length ≤ Usize.max) (k : Slice U8 → Result α) (d) : result (onBytes b k) d = d := by
  rw [onBytes, Rust.vec, dif_neg h, result, dif_neg]; simp
theorem onInput (hw : Wide) (x : Input) : ∃ s : Slice U8, input s = x ∧ ∀ k : Slice U8 → Result α, onBytes x.1 k = k s :=
  let ⟨s, h, e⟩ := onBytes_fits x.1 (by have := x.2; rw [hw]; omega); ⟨s, Subtype.ext h, e⟩
theorem map_ok {β : Type} (f : α → β) (a : α) : f <$> (ok a : Result α) = ok (f a) := by
  first | rfl | exact bind_tc_ok a _ | simp [Functor.map]
theorem made_iff {g k} : Made g k ↔ keyOf g k.seed = k := by rw [Made, run_expandSeed]; exact ⟨pure_inj, congrArg _⟩

section
variable (hw : Wide) {rule : Rule} (hp : ProvesBy rule) {X D g} (hX : Computes X g) (hD : Cached X D)
include hX hD
theorem keygen_agrees : Agree (.fixed g) (scheme cat1 rule).keygen (code rule X D g).keygen := (agreeFixed _ _ _ g _ _).2 <| by
  refine (fixed_bind g _ _).trans (Eq.trans (congrArg _ (funext fun seed => ?_)) (fixed_bind g _ _).symm)
  have := (generates X D g hX hD (arr 32#usize seed)).1
  rw [show fixed 32 (arr 32#usize seed).val = seed from fixed_arr 32#usize seed, fixed_map, run_expandSeed, PMF.pure_bind] at this
  rw [fixed_bind, fixed_map, run_expandSeed, PMF.pure_bind, PMF.pure_bind, fixed_pure,
    result_of (WP.spec_mono this fun _ h => (pure_inj h).symm)]
include hw
theorem eval_agrees (pk k x) : Agree (.fixed g) ((scheme cat1 rule).eval pk k x) ((code rule X D g).eval pk k x) := by
  by_cases h : Made g k
  · refine (agreeFixed _ _ _ g _ _).2 ?_
    obtain ⟨s, rfl, e⟩ := onInput (α := Option Output) hw x
    have := evaluates_model X D g hX hD (arr 32#usize k.seed) s
    rw [show fixed 32 (arr 32#usize k.seed).val = k.seed from fixed_arr 32#usize _, fixed_bind, h, PMF.pure_bind] at this
    obtain ⟨y, ey, hy⟩ := WP.spec_imp_exists this
    show Common.fixed g (some <$> evaluate cat1 k _) = Common.fixed g (if _ then _ else _)
    rw [if_pos h, fixed_map, hy, PMF.pure_bind, fixed_pure, e, result_of (a := some y) (by rw [ey, map_ok]; exact (WP.spec_ok _).2 rfl)]
  · exact Agree.of_eq (if_neg h).symm
include hp in
theorem prove_agrees (pk k x a) : Agree (.fixed g) ((scheme cat1 rule).prove pk k x a) ((code rule X D g).prove pk k x a) := by
  refine (agreeFixed _ _ _ g _ _).2 ((fixed_map g _ _).trans (Eq.trans ?_ (fixed_map g _ _).symm))
  by_cases h : Made g k
  · obtain ⟨s, rfl, e⟩ := onInput (α := Option Bytes) hw x
    have := hp X D g hX hD (arr 32#usize k.seed) s (arr 32#usize a)
    rw [show fixed 32 (arr 32#usize k.seed).val = k.seed from fixed_arr 32#usize _, show fixed 32 (arr 32#usize a).val = a from fixed_arr 32#usize _,
      fixed_map, fixed_bind, h, PMF.pure_bind] at this
    obtain ⟨m, hm⟩ : ∃ m, Common.fixed g (prove rule k (input s) a) = .pure m := ⟨_, run_prove g rule k _ a⟩
    rw [hm, PMF.pure_bind] at this
    rw [hm, PMF.pure_bind, PMF.pure_bind, if_pos h, e, result_of (a := m.1) (WP.spec_mono this fun π hπ => by
      obtain ⟨l, -, hl⟩ := WP.spec_imp_exists hπ; exact (congrArg Prod.fst (pure_inj hl)).symm)]
  · simp only [if_neg h]
theorem verify_agrees (pk x π) : Agree (.fixed g) ((scheme cat1 rule).verify pk x π) ((code rule X D g).verify pk x π) := by
  refine (agreeFixed _ _ _ g _ _).2 ?_
  show Common.fixed g (verify cat1 pk x π) = .pure (result _ none)
  have big := usize_big
  by_cases c : pk.length ≤ Usize.max
  · obtain ⟨k, rfl, e⟩ := onBytes_fits (α := Option Output) pk c
    obtain ⟨s, rfl, e'⟩ := onInput (α := Option Output) hw x
    rw [e, e']
    by_cases c' : π.length ≤ Usize.max
    · obtain ⟨p, rfl, e''⟩ := onBytes_fits (α := Option Output) π c'
      obtain ⟨o, eo, ho⟩ := WP.spec_imp_exists (verifies_model X D g hX hD k s p)
      rw [e'', ho, result_of (a := o) (by rw [eo]; exact (WP.spec_ok _).2 rfl)]
    · rw [onBytes_long _ c', run_verify, if_neg fun h => c' ?_]
      have := h.2.2.1
      rw [List.length_drop, show cat1.body = 852 from rfl, show cat1.longest = 99 from rfl] at this; omega
  · rw [onBytes_long _ c, run_verify, if_neg fun h => c ?_]
    rw [h.1.1, show cat1.offset 7 = 323328 by decide +kernel]; omega
end
theorem reached : Reached := fun rule X D g => by
  refine ⟨fun k hk => ?_, fun pk k x a => ?_⟩
  · rw [show Common.fixed g (code rule X D g).keygen = _ from fixed_bind g _ _] at hk
    obtain ⟨seed, -, hk⟩ := (PMF.mem_support_bind_iff _ _ _).1 hk
    rw [fixed_map, run_expandSeed, PMF.pure_bind, PMF.mem_support_pure_iff] at hk
    rw [hk]; exact made_iff.2 rfl
  · have all {β γ : Type} (f : β → γ × SecretKey cat1) (hf : ∀ b, (f b).2 = k) (p : Hashing cat1 β) : Common.Leaves (·.2 = k) (f <$> p) := by
      induction p with
      | ret b => exact hf b
      | draw _ _ ih => exact ih
      | ask _ _ ih => exact ih
    exact all _ (fun _ => rfl) _

theorem mean_pr (p : Hashing cat1 Prop) : meanOf (fun g => (Env.fixed g).Pr p) = (rom cat1).Pr p := (((means _ _).2 _ p).2).symm
theorem mean_of {f : Oracle → ℝ} {p : Hashing cat1 Prop} (h : ∀ g, (Env.fixed g).Pr p = f g) : meanOf f = (rom cat1).Pr p :=
  (funext h : _ = f) ▸ mean_pr p
theorem mean_of₂ {f : Oracle → ℝ} {p q : Hashing cat1 Prop} (h : ∀ g, (Env.fixed g).Pr p - (Env.fixed g).Pr q = f g) :
    meanOf f = (rom cat1).Pr p - (rom cat1).Pr q := by
  rw [← funext h, ← mean_pr, ← mean_pr]; exact integral_sub ((means _ _).2 _ p).1 ((means _ _).2 _ q).1
theorem twin_same {Q R} (E : Env Q R) (S : System Q R) (start output act done opens peek) (hd : done = S.done) (ho : opens = S.opens) :
    let T := Vrf.Core.Proof.twin S start output act done opens peek; let T' := S.recode start output act peek
    (∀ A, T'.real E A = T.real E A) ∧ (∀ μ A, T'.pseudorandom E μ A = T.pseudorandom E μ A) ∧
      ∀ n A, T'.chance E (T'.predicts n) A = T.chance E (T.predicts n) A := by
  subst hd ho; exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
theorem verdicts_of {S} {C : Oracle → Code S} (h : ∀ g k x π, Agree (.fixed g) (S.verify k x π) ((C g).verify k x π)) : SameVerdicts C :=
  have V g := recodeVerifier _ Unit _ (.fixed g) S.toVerifier _ (h g)
  ⟨fun T A => mean_of fun g => (V g).1 T A, fun A => mean_of fun g => (V g).2.1 A, fun A => mean_of fun g => (V g).2.2.1 A,
    fun T A => mean_of fun g => (V g).2.2.2.1 T A, fun w A => mean_of fun g => (V g).2.2.2.2.1 w A,
    fun m N χ w A => mean_of fun g => ((V g).2.2.2.2.2.1 m N χ w A).1⟩
theorem owners_of {S} {C : Oracle → Code S} (h1 : ∀ g, Agree (.fixed g) S.keygen (C g).keygen)
    (h2 : ∀ g k s x, Agree (.fixed g) (S.eval k s x) ((C g).eval k s x)) (h3 : ∀ g k s x a, Agree (.fixed g) (S.prove k s x a) ((C g).prove k s x a))
    (h4 : ∀ g k x π, Agree (.fixed g) (S.verify k x π) ((C g).verify k x π)) : SameOwners C := by
  have W g := recodeScheme _ _ (.fixed g) S _ _ _ _ (h1 g) (h2 g) (h3 g) (h4 g)
  have Z g (U : S.Users) := let T' := (C g).scheme.system U
    twin_same (.fixed g) (S.system U) T'.start T'.output T'.act T'.done T'.opens T'.peek (by funext a r; cases a <;> rfl) rfl
  exact ⟨fun x a => mean_of fun g => (W g).1 x a, fun U => ⟨fun due A => mean_of fun g => ((W g).2 U).2.2.1 due A,
    fun A => mean_of fun g => ((W g).2 U).2.2.2.1 A, fun A => mean_of fun g => ((W g).2 U).2.2.2.2.1 A,
    fun A => mean_of fun g => ((W g).2 U).2.2.2.2.2 A, fun A => mean_of fun g => (((W g).2 U).2.1.2.2.1 A).trans ((Z g U).1 A),
    fun μ A => mean_of₂ fun g => (((W g).2 U).2.1.2.2.2.1 μ A).trans ((Z g U).2.1 μ A),
    fun n A => mean_of fun g => (((W g).2 U).2.1.2.1 n A).trans ((Z g U).2.2 n A)⟩⟩
theorem carries : Carries := ⟨fun hw _ _ _ h => verdicts_of fun g => verify_agrees hw (h g).1 (h g).2,
  fun hw _ _ _ _ hp h => owners_of (fun g => keygen_agrees (h g).1 (h g).2) (fun g => eval_agrees hw (h g).1 (h g).2)
    (fun g => prove_agrees hw hp (h g).1 (h g).2) fun g => verify_agrees hw (h g).1 (h g).2⟩
theorem returns : Returns := fun hw X D g hX hD seed rnd x => by
  have done {β : Type} {r : Result β} {p} (h : r ⦃ p ⦄) : ∃ y, r = ok y := let ⟨y, e, _⟩ := WP.spec_imp_exists h; ⟨y, e⟩
  obtain ⟨s, -, e⟩ := onInput (α := Option Output) hw x
  obtain ⟨s', -, e'⟩ := onInput (α := Option Bytes) hw x
  refine ⟨done (generates X D g hX hD _).1, ?_, e' _ ▸ done (proves_by X D g hX hD _ s' _), fun pk π h1 h2 => ?_⟩
  · obtain ⟨y, ey⟩ := done (evaluates_model X D g hX hD (arr 32#usize seed) s)
    exact ⟨some y, by rw [e, ey, map_ok]⟩
  · obtain ⟨k, -, ek⟩ := onBytes_fits (α := Option Output) pk (by rw [hw]; omega)
    obtain ⟨p, -, ep⟩ := onBytes_fits (α := Option Output) π (by rw [hw]; omega)
    rw [ek, e, ep]; exact done (verifies_model X D g hX hD k s p)
theorem codeUnique : CodeUnique := fun hw rule X D h =>
  have C := carries.1 hw rule X D h
  let ⟨plain, u⟩ := (theorem1.1 rule).1
  ⟨⟨plain, fun A q d n c l s => (C.1 ⟨_, plain⟩ _).trans_le (u A q d n c l s)⟩,
    fun A q d n c => (C.2.1 _).trans_le ((theorem1.1 rule).2 A q d n c)⟩
theorem codeHonest : CodeHonest := fun hw rule X D hr hp h U A q d n N c s =>
  (((carries.2 hw rule X D hr hp h).2 U).2.2.1 _).trans_le (honestKeys.1.2 rule U A q d n N c s)
theorem key_result {X D g} (hX : Computes X g) (hD : Cached X D) (seed : Seed) : @publicKey X D (arr 32#usize seed) = ok (keyOf g seed).pk := by
  obtain ⟨pk, e, h⟩ := WP.spec_imp_exists (generates X D g hX hD (arr 32#usize seed)).1
  rw [show fixed 32 (arr 32#usize seed).val = seed from fixed_arr 32#usize seed, fixed_map, run_expandSeed, PMF.pure_bind] at h
  rw [e, pure_inj h]
theorem codeAnySeed : CodeAnySeed := fun hw X D h A q d n c => by
  refine (mean_of fun g => ?_).trans_le (honestKeys.1.1 A q d n c)
  have rule := exactRule cat1
  rw [Env.Pr, Env.Pr, Env.law_fixed, Env.law_fixed, fixed_map, fixed_bind]
  congr 3; funext a
  have v := (agreeFixed _ _ _ g _ _).1 (verify_agrees hw (rule := rule) (h g).1 (h g).2 (keyOf g a.1).pk a.2.1 a.2.2)
  have y := (agreeFixed _ _ _ g _ _).1 (eval_agrees hw (rule := rule) (h g).1 (h g).2 [] (keyOf g a.1) a.2.1)
  obtain ⟨o, ho⟩ : ∃ o, Common.fixed g (evaluate cat1 (keyOf g a.1) a.2.1) = .pure o := ⟨_, run_evaluate ..⟩
  have y : PMF.pure (some o) = .pure (result _ none) :=
    ((fixed_map g _ _).trans (by rw [ho, PMF.pure_bind])).symm.trans (y.trans (congrArg _ (if_pos (made_iff.2 rfl))))
  rw [fixed_bind, run_expandSeed, PMF.pure_bind, fixed_bind, show Common.fixed g (verify cat1 _ _ _) = .pure _ from v, PMF.pure_bind,
    fixed_bind, ho, PMF.pure_bind, fixed_pure, lied, key_result (h g).1 (h g).2, bind_tc_ok, pure_inj y]
  rfl
theorem codeUnbiased : CodeUnbiased := fun hw rule X D h =>
  have C := carries.1 hw rule X D h
  ⟨fun A q d n c T ε e => (C.2.2.2.1 T _).trans_le ((theorem2.1.2 rule).1 A q d n c T ε e),
    fun m N χ w ε A q d n c e => (congrArg (· - _) (C.2.2.2.2.2 m N χ w _)).trans_le ((theorem2.1.2 rule).2 m N χ w ε A q d n c e)⟩
theorem codeComplete : CodeComplete := fun hw rule X D hr hp h =>
  have C := carries.2 hw rule X D hr hp h
  ⟨fun x a => (C.1 x a).trans_le (theorem3.2.2.2.1.1 rule hr x a),
    fun A q d n N c s => ⟨((C.2 _).1 _ _).trans_le (theorem3.2.2.2.1.2 rule hr A q d n N c s),
      ((C.2 _).1 _ _).trans_le (gapsSplit.1 rule hr A q d n N c s)⟩⟩
theorem codeSecret : CodeSecret := fun hw rule X D hr hp h v hv => by
  have C := (carries.2 hw rule X D hr hp h).2 ((scheme cat1 rule).lasting 1 false true)
  have T : let S : Claims.Step6 := ⟨cat1, v.1, v.2.1⟩; S.Secrecy 135 v.2.2 ∧ S.Pseudorandom 135 v.2.2 ∧ S.Unaltered 135 v.2.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    exacts [⟨theorem4.1.1, theorem4.1.2.1, theorem5.1.1⟩, ⟨theorem4.2.1.1, theorem4.2.1.2.1, theorem5.2.1.1⟩]
  exact ⟨fun A q d n N c s b => (congrArg (|· - _|) (C.2.2.2.2.1 _)).trans_le ((T.1 rule hr).2 A q d n N c s b),
    fun A q d n N c s b => (congrArg abs (C.2.2.2.2.2.1 _ _)).trans_le (T.2.1 rule hr A q d n N c s b),
    fun A q d n N c s b => (C.2.2.2.1 _).trans_le (T.2.2 rule hr A q d n N c s b)⟩
theorem codeMany : CodeMany := fun hw rule X D hr hp h v hv n => by
  have C := (carries.2 hw rule X D hr hp h).2 (Claims.Step6.crowd cat1 rule n)
  have T : let S : Claims.Step6 := ⟨cat1, v.1, v.2.1⟩; S.ManyPseudorandom 135 v.2.2 ∧ S.ManyUnaltered 135 v.2.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    exacts [⟨manyKeys.1.1, manyKeys.1.2.1⟩, ⟨manyKeys.2.1.1, manyKeys.2.1.2.1⟩]
  exact ⟨fun A q d k N c s b => (congrArg abs (C.2.2.2.2.2.1 _ _)).trans_le (T.1 rule hr n A q d k N c s b),
    fun A q d k N c s b => (C.2.2.2.1 _).trans_le (T.2 rule hr n A q d k N c s b)⟩
end VrfRefine.LatticeVrf
