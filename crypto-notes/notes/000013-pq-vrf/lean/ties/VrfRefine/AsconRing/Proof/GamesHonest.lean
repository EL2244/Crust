import VrfRefine.AsconRing.Proof.GamesTurn
import VrfRefine.AsconRing.Proof.GamesCode
import Vrf.Ring.Proof.PresetsCode
import Vrf.Ring.Witness.Code
/-! # The bounds of the model, for the crate -/
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas.Std Classical Common Function Vrf.Ring Vrf.Ring.Code Vrf.Nizk MeasureTheory
open Vrf.Core hiding table
open Vrf.Vole (val val_via)
set_option exponentiation.threshold 1100
theorem nv_eq : setup.nv In Bytes = nv := (codeStall.1 In Bytes).1
theorem write_calls {o} {j k : ℕ} (h₁ : ∀ z, (o (.inl (.inl z))).toNat ≤ j) (h₂ : ∀ z, (o (.inl (.inr z))).toNat ≤ k) (l x m π) :
    (strings.write l x m π).Calls o (j * 2 + k * (nv + 16)) := by
  simp only [strings]
  split
  · refine Scheme.calls_up' (Prog.Calls.bind (Scheme.calls_up' ?_) fun c => .map ?_)
    · exact ⟨(h₁ _).trans (by omega), fun _ => ⟨by have := h₁ (.inl none); have := h₁ (.inl (some x)); dsimp only at *; omega, fun _ => trivial⟩⟩
    · exact .via (fun z => (Prog.Calls.call _).mono (by simpa using h₂ z)) (nv_eq ▸ setup.tag_calls lanes In Bytes .none _ _)
  · trivial
theorem plays_of (h : Single) : Plays := ⟨strings_exact.pk, strings_exact.sk,
  Wire.lifts fun l x m π => (write_calls (j := 1) (k := 1) (fun _ => le_rfl) (fun _ => le_rfl) l x m π).mono (by omega),
  fun _ _ _ hX => Wire.carries strings_exact (code_fits h hX)⟩
variable {ω : setup.Outputs lanes In Bytes} {α β : Type}
theorem owns_turned {A : Unit → Prog _ (Calls ω) (List strings.Claim)} {a h q n} (f : Owns A a h q n) :
    rings.Owns (strings.claims (turned A)) (fun _ => true) a (2 * h) q n := by
  refine ⟨.map ((turned_calls (k := 1) f.1 fun y => ?_).mono (one_mul a).le), .map (turned_calls f.2.1 fun y => ?_),
    .map ((turned_calls (k := 1) f.2.2.1 fun y => ?_).mono (one_mul q).le),
    Vrf.Nizk.leaves_map_iff.2 (Vrf.Nizk.leaves_map_iff.2 (Vrf.Nizk.leaves_mono (leaves_served (Vrf.Nizk.leaves_via f.2.2.2 _) _ _) fun _ e => (List.length_map _).trans_le e))⟩
  · exact back_calls y (fun _ => .inl (Nat.zero_le _)) (by rintro _ rfl; exact le_rfl) fun _ _ => Nat.zero_le _
  · refine back_calls y (fun _ => ?_) (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _
    rcases y with (_ | _) | _
    exacts [.inr nofun, .inl le_rfl, .inr nofun]
  · exact back_calls y (fun _ => .inl (Nat.zero_le _)) (fun _ _ => Nat.zero_le _) (by rintro _ rfl; exact le_rfl)
theorem carried_calls {U : ℕ} (f : α → β) {A : strings.Player (Calls ω) U α} {o o'} {a n j k : ℕ} (pk)
    (h : ∀ pk, (turn (A pk)).Calls o' a) (h' : ∀ pk, (A pk).Calls second n) (e : ∀ z, o (.inl z) = o' (.inl z))
    (e' : ∀ c, (o (.inr c)).toNat ≤ j) (w : ∀ l x m π, (strings.write l x m π).Calls (fun z => o (.inl z)) k) :
    (carried f A pk).Calls o (a + (j + k) * n) := by
  rw [carried, Wire.relay_run]
  refine .map (calls_via_pair (c₂ := second) (fun c => ?_) (h _) ((turn_calls (k := 1) (h' _) (fun y => ?_) fun _ => le_rfl).mono (one_mul n).le))
  · rcases c with z | c
    · exact ⟨by rw [e]; exact Nat.le_add_right .., fun _ => trivial⟩
    · exact (Wire.pass_calls w e' c).mono (by simp)
  · exact back_calls y (fun _ => .inl (Nat.zero_le _)) (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _
theorem plays_carried {U : ℕ} (f : α → β) {A : strings.Player (Calls ω) U α} {a h q n} (p : Asks A a h q n) :
    rings.Plays (carried f A) (fun _ => true) (a + 2 * n) (2 * h + (nv + 16) * n) q n := by
  refine ⟨fun pk => (carried_calls f (j := 0) (o' := (· matches .inl (.inl (.inl _)))) pk (fun pk => turn_calls (k := 1) (p pk).1 (fun y => ?_) fun _ => le_rfl)
      (fun pk => (p pk).2.2.2) ?_ (fun _ => le_rfl) (write_calls (j := 1) (k := 0) (fun _ => le_rfl) fun _ => le_rfl)).mono (by omega),
    fun pk => (carried_calls f (j := 0) (o' := (· matches .inl (.inl (.inr _)))) pk (fun pk => turn_calls (k := 2) (p pk).2.1 (fun y => ?_) fun _ => le_rfl)
      (fun pk => (p pk).2.2.2) ?_ (fun _ => le_rfl) (write_calls (j := 0) (k := 1) (fun _ => le_rfl) fun _ => le_rfl)).mono (by simp),
    fun pk => (carried_calls f (j := 0) (o' := (· matches .inl (.inr _))) pk (fun pk => turn_calls (k := 1) (p pk).2.2.1 (fun y => ?_) fun _ => le_rfl)
      (fun pk => (p pk).2.2.2) ?_ (fun _ => le_rfl) (write_calls (j := 0) (k := 0) (fun _ => le_rfl) fun _ => le_rfl)).mono (by simp),
    fun pk => (carried_calls f (j := 1) (a := 0) (o' := fun _ => false) pk (fun pk => .none _ _)
      (fun pk => (p pk).2.2.2) (fun _ => rfl) (fun _ => le_rfl) (write_calls (j := 0) (k := 0) (fun _ => le_rfl) fun _ => le_rfl)).mono (by simp)⟩
  · exact back_calls y (fun _ => .inl (Nat.zero_le _)) (by rintro _ rfl; exact le_rfl) fun _ _ => Nat.zero_le _
  · rintro ((_ | _) | _) <;> rfl
  · refine back_calls y (fun _ => ?_) (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _
    rcases y with (_ | _) | _
    exacts [.inr nofun, .inl le_rfl, .inr nofun]
  · rintro ((_ | _) | _) <;> rfl
  · exact back_calls y (fun _ => .inl (Nat.zero_le _)) (fun _ _ => Nat.zero_le _) (by rintro _ rfl; exact le_rfl)
  · rintro ((_ | _) | _) <;> rfl
theorem card_out : Fintype.card Out = 2 ^ 256 := by simp
theorem shared (a h q n) : type_of% (codedShared setup lanes In Bytes Out .none rings (fun _ => true) a h q n small card_out rfl) :=
  codedShared setup lanes In Bytes Out .none rings (fun _ => true) a h q n small card_out rfl
theorem anyKey_of (s : Single) : AnyKey := fun ω u F hF => by
  have fit t := code_fits s (hF t)
  have e {α} (A : Unit → Prog _ (Calls ω) α) (t) : fixed t (A ()) = fixed (under t) ((A ()).via (backAt (spare t))) :=
    (Vrf.Math.fixed_via _ _ _ (fixed_backAt t) _).symm
  refine ⟨fun A a h q n f => ?_, fun T p A q hT hq => ?_⟩
  · have k := (shared a (2 * h) q n).1 _ (owns_turned f)
    simp only [Nat.cast_mul, Nat.cast_ofNat, nv_eq] at k
    exact ⟨owns_turned f, below (((keeps_turned A).map _).after _) (fun t => Wire.wrong_le strings_exact (fit t)
        (T := design.truth Out fun _ _ _ => trivial) (fun _ _ => val_via ..) (A' := fun _ => (A ()).via (backAt (spare t))) (e A t)) (k.1 _),
      below (((keeps_turned A).map _).after _) (fun t => Wire.exceeds_le strings_exact (fit t)
        (A' := fun _ => (A ()).via (backAt (spare t))) (e A t)) k.2⟩
  · let T' (x : In) : Set Out := {y | ∃ x', input x' = x ∧ y ∈ T x'}
    have j : T' ∘ strings.inp = T := funext fun x => Set.ext fun y => ⟨fun ⟨_, a, b⟩ => strings_exact.inp a ▸ b, fun b => ⟨x, rfl, b⟩⟩
    have h0 : 0 ≤ p := ENNReal.toReal_nonneg.trans (hT empty)
    refine below (((keeps_turned A).map strings.claim).after _) (fun t => j ▸ Wire.hits_le strings_exact (fit t) T'
      (A' := fun _ => (A ()).via (backAt (spare t))) (e A t)) (hits_rare rings T' h0 (fun x => ?_) (fun _ => strings.claim <$> turned A ())
        (.map ((turned_calls (k := 1) hq fun y => ?_).mono (one_mul q).le)))
    · by_cases c : ∃ x', input x' = x
      · obtain ⟨x', rfl⟩ := c; exact (congrArg (mass _) (congrFun j x')).trans_le (hT x')
      · rw [show T' x = ∅ from Set.eq_empty_of_forall_notMem fun y ⟨x', a, _⟩ => c ⟨x', a⟩, mass]; simpa using h0
    · exact back_calls y (fun _ => .inl (Nat.zero_le _)) (fun _ _ => Nat.zero_le _) (by rintro _ rfl; exact le_rfl)
theorem keeps_game {U : ℕ} (c : Quantum.Code _ (Two Hashes (model.system U false).Reply) β Unit Hashes Prop) (f : α → β)
    (A : strings.Player (Calls ω) U α) : Keeps (fun b => unif ((blocks ω).E b)) (c.run (carried f A) ())
      fun x => c.run ((strings.relay U false f).run fun pk => (A pk).via (lift (backAt x))) () :=
  keeps_run c (P := fun x => (strings.relay U false f).run fun pk => (A pk).via (lift (backAt x))) (keeps_carried f A) ()
theorem zk_le (h : ℝ) (n : ℕ) : zkErr h n (h + 2 * n * nv) + 2 * (h + 2 * n * nv) ^ 2 / 2 ^ 256 + n * (setup.whole In Bytes).faker.stuck ≤ zk h n := by
  rw [zk, div_eq_mul_one_div (n : ℝ)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (codeStall.1 In Bytes).2 n.cast_nonneg)
theorem honest_of (s : Single) : Honest := fun ω u F hF U a h q n => by
  intro S G h' forge
  have fit t := code_fits s (hF t)
  have k := (shared (a + 2 * n) (2 * h + (nv + 16) * n) q n).2 U
  have c : ((2 * h + (nv + 16) * n : ℕ) : ℝ) = h' := by simp [h']
  refine ⟨fun _ _ f _ p => plays_carried f p, fun A p l => ?_, fun hn => ⟨fun d A p => ?_, fun d A p => ?_⟩⟩
  · refine below (keeps_game _ _ A) (fun t => Wire.gaps_le false strings_exact (fit t) (fixed_backAt t) A)
      ((k.1 _ (plays_carried _ p) fun pk => ?_).trans (codeStall.2 _))
    · rw [carried, Wire.relay_run]
      refine Vrf.Nizk.leaves_map_iff.2 (Vrf.Nizk.leaves_via ?_ _)
      refine Vrf.Nizk.leaves_map_iff.2 (Vrf.Nizk.leaves_mono (leaves_served (Vrf.Nizk.leaves_via (l _) _) _ _) fun _ e => ?_)
      exact (List.length_map _).trans e
  · refine below (keeps_game _ _ A) (fun t => Wire.forges_le false strings_exact (fit t) (fixed_backAt t) A)
      (((k.2 hn).1 d _ (plays_carried _ p)).trans ?_)
    simp only [c, forge, ext, nv_eq]; linarith [zk_le (h' + nv + 16) n]
  · refine below (keeps_game _ _ A) (fun t => Wire.frames_le false strings_exact (fit t) (fixed_backAt t) A)
      (((k.2 hn).2.1 d _ (plays_carried _ p)).trans ?_)
    simp only [c, forge, ext, nv_eq]
    iterate 8 refine add_le_add ?_ le_rfl
    exact zk_le ..
end VrfRefine.AsconRing
