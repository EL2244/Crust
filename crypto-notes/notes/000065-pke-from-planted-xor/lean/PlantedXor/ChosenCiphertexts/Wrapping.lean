import PlantedXor.ChosenCiphertexts.Authenticator
import PlantedXor.ChosenCiphertexts.Simulation
import Shared.Probability.Distance

/-!
# From an encapsulation with tags to encryption

An encapsulation carries a *tag* that determines its session key, and the secret key can be *punctured* at a tag, after
which it still opens encapsulations with all other tags. The session key masks the message and authenticates the whole
ciphertext, as in the transformation of Boneh and Katz.

With a punctured key one can answer every question that has another tag than the challenge. A question with the same tag
has the same session key, so it is rejected unless it is a forgery.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography

/-- A key encapsulation with tags. -/
structure TagKEM (PK SK Tag Sealed Key : Type) where
  gen : Law (PK × SK)
  encap : PK → Law ((Tag × Sealed) × Key)
  decap : SK → Tag × Sealed → Option Key
  puncture : SK → Tag → SK

/-- How keys and ciphertexts are written, and how a session key yields a pad and a key for `k` bits of authentication. -/
structure Layout (PK SK Head Key M PK' SK' C : Type) [Bits Head] [Bits M] (k : ℕ) where
  publicKey : PK ≃ PK'
  secretKey : SK ≃ SK'
  parse : C ≃ (Head × M) × Str k
  derive : Key → M × HashKey (Head × M) (Fin k)

namespace Layout
variable {PK SK Head Key M PK' SK' C : Type} [Bits Head] [Bits M] [AddCommGroup M] {k : ℕ}
  (F : Layout PK SK Head Key M PK' SK' C k)

/-- The ciphertext for the message `m`, given an encapsulation `head` and the pad and key `d` derived from it. -/
def wrap (head : Head) (d : M × HashKey (Head × M) (Fin k)) (m : M) : C :=
  F.parse.symm ((head, m + d.1), affineHash d.2 (head, m + d.1))

/-- Decryption, given a way to open encapsulations. -/
def unwrap (decap : Head → Option Key) (c : C) : Option M :=
  (decap (F.parse c).1.1).bind fun key =>
    if affineHash (F.derive key).2 (F.parse c).1 = (F.parse c).2 then some ((F.parse c).1.2 - (F.derive key).1) else none

end Layout

namespace TagKEM
variable {PK SK Tag Sealed Key M PK' SK' C : Type} (K : TagKEM PK SK Tag Sealed Key)

/-- A key pair, and an encapsulation with its session key. -/
def run : Law ((PK × SK) × (Tag × Sealed) × Key) := K.gen.bind fun keys => (K.encap keys.1).map fun c => (keys, c)

/-- The same with the secret key punctured at the tag. -/
def viewOf (x : (PK × SK) × (Tag × Sealed) × Key) : ((PK × SK) × Tag × Sealed) × Key :=
  (((x.1.1, K.puncture x.1.2 x.2.1.1), x.2.1), x.2.2)

/-- What is known to someone who holds the punctured key, and the session key. -/
def view : Law (((PK × SK) × Tag × Sealed) × Key) := K.run.map K.viewOf

/-- Some encapsulation with the same tag has another session key. -/
def Ambiguous (x : (PK × SK) × (Tag × Sealed) × Key) : Prop :=
  ∃ sealed key, K.decap x.1.2 (x.2.1.1, sealed) = some key ∧ key ≠ x.2.2

/-- The properties that need no assumption. -/
structure Sound (η : ℝ) : Prop where
  correct : ∀ keys ∈ K.gen.support, ∀ c ∈ (K.encap keys.1).support, K.decap keys.2 c.1 = some c.2
  punctured : ∀ keys ∈ K.gen.support, ∀ τ c, c.1 ≠ τ → K.decap (K.puncture keys.2 τ) c = K.decap keys.2 c
  binding : K.run.pr K.Ambiguous ≤ η

variable [Bits Tag] [Bits Sealed] [Bits M] [AddCommGroup M] {k : ℕ} (F : Layout PK SK (Tag × Sealed) Key M PK' SK' C k)

/-- The encryption scheme. -/
def encryption : Encryption PK' SK' M C where
  gen := K.gen.map fun keys => (F.publicKey keys.1, F.secretKey keys.2)
  enc pk m := (K.encap (F.publicKey.symm pk)).map fun c => F.wrap c.1 (F.derive c.2) m
  dec sk := F.unwrap (K.decap (F.secretKey.symm sk))

/-- The game as it is played with a punctured key. -/
def player [DecidableEq Tag] : Player (((PK × SK) × Tag × Sealed) × Key) PK' M C where
  publicKey v := F.publicKey v.1.1.1
  decrypt v c := if (F.parse c).1.1.1 = v.1.2.1 then none else F.unwrap (K.decap v.1.1.2) c
  challenge v m := F.wrap v.1.2 (F.derive v.2) m
  authentic v c := decide (affineHash (F.derive v.2).2 (F.parse c).1 = (F.parse c).2)

variable {K} {η : ℝ}

theorem Sound.encryption_correct (h : K.Sound η) : (K.encryption F).Correct 0 := by
  refine fun m => Law.ex_le_const_support _ fun _ generated => (Law.pr_eq_zero_iff.2 fun _ encrypted => not_not.2 ?_).le
  obtain ⟨keys, hkeys, rfl⟩ := Law.mem_support_map.1 generated
  obtain ⟨c, hc, rfl⟩ := Law.mem_support_map.1 encrypted
  simp only [Equiv.symm_apply_apply] at hc
  simp [encryption, Layout.unwrap, Layout.wrap, h.correct keys hkeys c hc]

variable [DecidableEq Tag]

/-- The player answers correctly on every ciphertext that is not authentic. -/
theorem Sound.decrypt_eq (h : K.Sound η) {x} (mem : x ∈ K.run.support) (bound : ¬K.Ambiguous x) {c : C}
    (invalid : (K.player F).authentic (K.viewOf x) c ≠ true) :
    F.unwrap (K.decap x.1.2) c = (K.player F).decrypt (K.viewOf x) c := by
  obtain ⟨keys, hkeys, mem⟩ := Law.mem_support_bind.1 mem
  obtain ⟨challenge, -, rfl⟩ := Law.mem_support_map.1 mem
  by_cases same : (F.parse c).1.1.1 = challenge.1.1
  · refine Eq.trans (Option.bind_eq_none_iff.2 fun key opens => ite_eq_right fun valid => ?_) (ite_eq_left same).symm
    exact bound ⟨(F.parse c).1.1.2, key, same ▸ opens, fun eq => invalid (decide_eq_true (eq ▸ valid))⟩
  · exact Eq.trans (congrArg (Option.bind · _) (h.punctured keys hkeys _ _ same).symm) (ite_eq_right same).symm

theorem Sound.faithful [DecidableEq C] (h : K.Sound η) {State : Type} (A : Attacker PK' M C State) (b : F2) :
    |((K.encryption F).ccaGame A.choose A.guess b).pr (· = 1) - K.view.pr ((K.player F).output A b · = 1)| ≤
      η + K.view.pr ((K.player F).alarm A b · = 1) := by
  have game : (K.encryption F).ccaGame A.choose A.guess b = K.run.map fun x =>
      let chosen := A.choose (F.unwrap (K.decap x.1.2)) ((K.player F).publicKey (K.viewOf x))
      let challenge := (K.player F).challenge (K.viewOf x) (chosen.1 b)
      A.guess (fun c => if c = challenge then none else F.unwrap (K.decap x.1.2) c) (chosen.2, challenge) := by
    simp only [Encryption.ccaGame, encryption, run, player, viewOf, Law.map_bind, Law.bind_map, Law.map_map,
      Equiv.symm_apply_apply]
    congr!
  rw [game]
  refine (close_map_map K.run _ (fun x => (K.player F).output A b (K.viewOf x)) (· = 1)).trans
    (le_trans (Law.pr_mono_support _ fun x mem differ => ?_) ((K.run.pr_or_le _ _).trans (add_le_add h.binding le_rfl)))
  by_contra fine
  obtain ⟨bound, quiet⟩ := not_or.1 fine
  obtain ⟨early, late⟩ := not_or.1 (mt (K.player F).forgery_eq_one.2 quiet)
  refine differ ?_
  dsimp only
  rw [A.asks_early _ _ _ fun c asked => h.decrypt_eq F mem bound fun valid => early ⟨c, asked, valid⟩]
  refine A.asks_late _ _ _ fun c asked => ?_
  split_ifs with same
  · exact (ite_eq_left (by simp [same, player, Layout.wrap])).symm
  · exact h.decrypt_eq F mem bound fun valid => late ⟨c, asked, same, valid⟩

/-- **The player simulates the scheme,** where a view is ideal if its session key is uniform and independent of the rest. -/
theorem Sound.simulates [DecidableEq C] [Faithful Tag] [Faithful Sealed] [Faithful M] [Finite M] [Finite Key] [Nonempty Key]
    (h : K.Sound (1 / 2 ^ k)) (uniform : law F.derive = unif _) (known : Law ((PK × SK) × Tag × Sealed)) :
    (K.player F).Simulates (K.encryption F) K.view (known.prod (unif Key)) (1 / 2 ^ k) := by
  obtain ⟨key₀⟩ := ‹Nonempty Key›
  refine ⟨h.faithful F, fun A => ?_, fun A b Q few => ?_⟩
  -- The pad hides the message.
  · rw [Law.pr_prod, Law.pr_prod]
    refine known.ex_congr fun w => ?_
    let dec := (K.player F).decrypt (w, key₀)
    let accepts (c : C) := A.guess dec ((A.choose dec (F.publicKey w.1.1)).2, c) = 1
    have hidden (m : M) : ((unif Key).pr fun key => accepts (F.wrap w.2 (F.derive key) m)) =
        (unif _).pr fun d : M × HashKey _ (Fin k) => accepts (F.parse.symm ((w.2, d.1), affineHash d.2 (w.2, d.1))) :=
      (pr_unif_comp uniform fun d => accepts (F.wrap w.2 d m)).trans
        (pr_unif_equiv ((Equiv.addLeft m).prodCongr (.refl _))
          fun d => accepts (F.parse.symm ((w.2, d.1), affineHash d.2 (w.2, d.1))))
    exact (hidden ((A.choose dec (F.publicKey w.1.1)).1 0)).trans (hidden ((A.choose dec (F.publicKey w.1.1)).1 1)).symm
  -- The key of the authenticator is used only once.
  · rw [Law.pr_prod]
    refine known.ex_le_const fun w => ?_
    let dec := (K.player F).decrypt (w, key₀)
    let chosen := A.choose dec (F.publicKey w.1.1)
    have few_late (d) : (A.late dec (chosen.2, F.wrap w.2 d (chosen.1 b))).length ≤ Q := by
      obtain ⟨key, rfl⟩ := mem_support_law.1 (uniform.symm ▸ mem_support_unif d)
      exact (few b (w, key)).2
    refine le_trans (Law.pr_mono _ fun key forged => ?_) ((pr_unif_comp uniform fun d =>
      (∃ c ∈ A.early dec (F.publicKey w.1.1), affineHash d.2 (F.parse c).1 = (F.parse c).2) ∨
        ∃ c ∈ A.late dec (chosen.2, F.wrap w.2 d (chosen.1 b)),
          c ≠ F.wrap w.2 d (chosen.1 b) ∧ affineHash d.2 (F.parse c).1 = (F.parse c).2).trans_le ?_)
    · exact ((K.player F).forgery_eq_one.1 forged).imp (fun ⟨c, mem, valid⟩ => ⟨c, mem, of_decide_eq_true valid⟩)
        fun ⟨c, mem, new, valid⟩ => ⟨c, mem, new, of_decide_eq_true valid⟩
    rw [pr_unif_prod]
    refine Law.ex_le_const _ fun pad => (Law.pr_or_le _ _ _).trans (add_le_add ?_ ?_)
    · exact pr_guess F.parse (few b (w, key₀)).1
    · exact pr_forge F.parse (w.2, chosen.1 b + pad)
        (fun σ => A.late dec (chosen.2, F.parse.symm ((w.2, chosen.1 b + pad), σ)))
        fun σ => by simpa [Layout.wrap, affineHash, linearHash] using few_late (pad, 0, σ)

end TagKEM
end PlantedXor
