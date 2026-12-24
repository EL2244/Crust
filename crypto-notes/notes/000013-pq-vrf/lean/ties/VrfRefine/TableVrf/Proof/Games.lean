import VrfRefine.TableVrf.Statement.Games
import VrfRefine.TableVrf.Proof.TableVerify
import Vrf.Core.Proof.Recode
import Vrf.Core.Proof.Tables
import Vrf.Hash.ChainTree.Main
import Vrf.Hash.Bias.Proof.Checks
/-! From the calls to the games. -/
noncomputable section
namespace VrfRefine.TableVrf
open Classical Aeneas Aeneas.Std Result Rust table_vrf Vrf.Hash Vrf.Core Vrf.Core.Proof Common Quantum MeasureTheory
variable {α : Type}
theorem got_ok (a : Option α) : got (ok a) = a := by
  have h : ∃ b, (ok a : Result (Option α)) = ok b := ⟨a, rfl⟩
  rw [got, dif_pos h]; simp
theorem got_of {c : Result (Option α)} {a : Option α} (h : c ⦃ r => r = a ⦄) : got c = a := by
  obtain ⟨r, e, rfl⟩ := WP.spec_imp_exists h; rw [e, got_ok]
theorem word_val {n : ℕ} (h : n < 2 ^ 32) : (word n).val = n := u32_mk_val n h
theorem onSlice_fits (b : Bytes) (h : b.length ≤ Usize.max) : ∃ s : Slice U8, bytes s.val = b ∧ ∀ k : Slice U8 → Result α, onSlice b k = k s := by
  obtain ⟨v, e, hv⟩ := WP.spec_imp_exists (vec_spec b h)
  exact ⟨v.deref, by simpa using hv, fun k => by rw [onSlice, e, bind_tc_ok]⟩
theorem onSlice_long (b : Bytes) (h : ¬ b.length ≤ Usize.max) (k : Slice U8 → Result (Option α)) : got (onSlice b k) = none := by
  rw [onSlice, vec, dif_neg h, got, dif_neg]; simp
/-- A verifier on bytes that meets the claim Verifies gives the model's verdict on encoded values. -/
theorem verdict_of {a b : ℕ} (ha : a ≤ 48) {check : Slice U8 → Slice U8 → Result (Option Digest)} {V : Str a → Str b × List Node → Option Node}
    (short : ∀ k π, V k π ≠ none → (wire π).length ≤ 1000)
    (h : ∀ pk π, check pk π ⦃ r => ∀ y, r.map (Rust.fixed 32 ·.val) = some y ↔ ∃ k p, bytes pk.val = .ofFn k ∧ bytes π.val = wire p ∧ V k p = some y ⦄)
    (k : Str a) (π : Str b × List Node) :
    (got (onSlice (.ofFn k) fun k => onSlice (wire π) fun p => check k p)).map (Rust.fixed 32 ·.val) = V k π := by
  have big := usize_big
  obtain ⟨s, hs, e⟩ := onSlice_fits (α := Option Digest) (.ofFn k) (by simp; omega)
  rw [e]
  by_cases c : (wire π).length ≤ Usize.max
  · obtain ⟨p, hp, e⟩ := onSlice_fits (α := Option Digest) (wire π) c
    obtain ⟨r, e', hr⟩ := WP.spec_imp_exists (h s p)
    rw [e, e', got_ok]
    refine Option.ext fun y => (hr y).trans ⟨?_, fun u => ⟨k, π, hs, hp, u⟩⟩
    rintro ⟨k', π', h1, h2, h3⟩
    rwa [List.ofFn_injective (hs.symm.trans h1), wire_inj (hp.symm.trans h2)]
  · rw [onSlice_long _ c]; by_contra n
    exact c ((short k π fun u => n u.symm).trans (by omega))

theorem avg_pr (p : Prog Bytes (Nodes Bytes) Prop) : avg (fun g => (Env.fixed g).Pr p) = (rom Bytes).Pr p :=
  (((means Bytes (Nodes Bytes)).2 _ p).2).symm
theorem avg_sub (p q : Prog Bytes (Nodes Bytes) Prop) :
    avg (fun g => (Env.fixed g).Pr p - (Env.fixed g).Pr q) = (rom Bytes).Pr p - (rom Bytes).Pr q := by
  rw [← avg_pr, ← avg_pr]; exact integral_sub ((means Bytes (Nodes Bytes)).2 _ p).1 ((means Bytes (Nodes Bytes)).2 _ q).1
theorem avg_of {f : (Bytes → Node) → ℝ} {p} (h : ∀ g, (Env.fixed g).Pr p = f g) : avg f = (rom Bytes).Pr p :=
  (funext h : _ = f) ▸ avg_pr p
theorem avg_of₂ {f : (Bytes → Node) → ℝ} {p q} (h : ∀ g, (Env.fixed g).Pr p - (Env.fixed g).Pr q = f g) :
    avg f = (rom Bytes).Pr p - (rom Bytes).Pr q := (funext h : _ = f) ▸ avg_sub p q
theorem late_agree {K B Show : Type} {g β} {l l' : K × B → Show → Prog Bytes (Nodes Bytes) Prop} {A}
    (e : ∀ f σ, Agree (.fixed g) (l f σ) (l' f σ)) : late g β l A = late g β l' A :=
  Agree.pr (Agree.after _ fun r => Agree.elim r.2 _ fun f => e f r.1)
theorem avg_late {K B Show : Type} {β} {l : K × B → Show → Prog Bytes (Nodes Bytes) Prop} {A} {f : (Bytes → Node) → ℝ}
    (e : ∀ g, late g β l A = f g) : avg f = Bias.late β l A := (avg_of e).trans (Bias.env_pr _)
theorem accepted_agree {S} {C : Code S} {g} (h : C.Fits g) {k} (key) (σ : Fin k → S.In × S.Proof) :
    Agree (.fixed g) (Bias.accepted S.toVerifier key σ) (Bias.accepted C.scheme.toVerifier key σ) :=
  Agree.map (Agree.each fun j => Agree.elim (key (σ j).1) _ fun pk => Agree.map (h.verify pk (σ j).1 (σ j).2) _) _
theorem twin_same {Q R} (E : Env Q R) (S : System Q R) (start output act done opens peek) (hd : done = S.done) (ho : opens = S.opens) :
    let T := twin S start output act done opens peek; let T' := S.recode start output act peek
    (∀ A, T'.real E A = T.real E A) ∧ (∀ μ A, T'.pseudorandom E μ A = T.pseudorandom E μ A) ∧
      ∀ n A, T'.chance E (T'.predicts n) A = T.chance E (T.predicts n) A := by
  subst hd ho; exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
theorem carries {S} {C : (Bytes → Node) → Code S} (h : ∀ g, (C g).Fits g) : Carries S C := by
  have V g := recodeVerifier _ Unit _ (.fixed g) S.toVerifier _ (h g).verify
  have W g := (recodeScheme _ _ (.fixed g) S _ _ _ _ (h g).keygen (h g).eval (h g).prove (h g).verify).2
  have Z g (U : S.Users) := let T' := (C g).scheme.system U
    twin_same (.fixed g) (S.system U) T'.start T'.output T'.act T'.done T'.opens T'.peek (by funext a r; cases a <;> rfl) rfl
  refine ⟨fun A => avg_of fun g => ((V g).2.1 A),
    fun T A => avg_of fun g => ((V g).1 T A), fun A => avg_of fun g => ((V g).2.2.1 A),
    fun T A => avg_of fun g => ((V g).2.2.2.1 T A),
    fun w A => avg_of fun g => ((V g).2.2.2.2.1 w A),
    fun m N χ w A => avg_of fun g => ((V g).2.2.2.2.2.1 m N χ w A).1,
    fun _ _ k β key W A => avg_late fun g => late_agree fun f σ => Agree.map (accepted_agree (h g) (key f) σ) _,
    fun U =>
    ⟨fun A => avg_of fun g => ((W g U).2.1.2.2.1 A).trans ((Z g U).1 A),
    fun μ A => avg_of₂ fun g => ((W g U).2.1.2.2.2.1 μ A).trans ((Z g U).2.1 μ A),
    fun n A => avg_of fun g => ((W g U).2.1.2.1 n A).trans ((Z g U).2.2 n A),
    fun A => avg_of fun g => ((W g U).2.2.2.2.1 A),
    fun A => avg_of fun g => ((W g U).2.2.2.2.2 A)⟩⟩
theorem sound {S} {C : Code S} {g} (h : C.Fits g) (c : (∀ x a, S.gapAt (.fixed g) x a = 0) ∧ ∀ U due A,
    (S.system U).chance (.fixed g) (Scheme.gaps U due) A = 0 ∧ (S.system U).chance (.fixed g) (Scheme.errs U) A = 0) : Sound C g := by
  have W := recodeScheme _ _ (.fixed g) S _ _ _ _ h.keygen h.eval h.prove h.verify
  exact ⟨fun x a => (W.1 x a).symm.trans (c.1 x a), fun U due A =>
    ⟨((W.2 U).2.2.1 due A).symm.trans (c.2 U due A).1, ((W.2 U).2.2.2.1 A).symm.trans (c.2 U due A).2⟩⟩
theorem hides {S} {C : (Bytes → Node) → Code S} (h : Carries S C) {U : S.Users} [Fintype S.Out] [Nonempty S.Out]
    {M : (S.system U).Sim} {δ ε : ℝ} (s : Secrecy.Secret M δ ε) : Hides C U M δ ε :=
  ⟨fun A q d k p => by rw [(h.2.2.2.2.2.2.2 U).1]; exact (s.ideal A q d k p).2,
   fun A q d k p => (congrArg abs ((h.2.2.2.2.2.2.2 U).2.1 (fun _ : (S.system U).Entry => unif S.Out) A)).trans_le (s.tested A q d k p)⟩
theorem figures {S} {C : (Bytes → Node) → Code S} (h : Carries S C) {U : S.Users} [Fintype S.Out] [Nonempty S.Out]
    {M : (S.system U).Sim} {ε : ℝ} {P} (s : Secrecy.Figures M ε P) : Figures C U M ε P :=
  have e (A : (S.system U).Player Prop) := congrArg (|· - (rom Bytes).Pr ((M.game fun _ => unif S.Out).run (Secrecy.only P A) ())|)
    ((h.2.2.2.2.2.2.2 U).1 (Secrecy.only P A))
  ⟨fun A q p => (e A).trans_le (s.2.1 A q p), fun A q k p => (e A.shadow).trans_le (s.2.2 A q k p)⟩
theorem fair {S} {C : (Bytes → Node) → Code S} (h : Carries S C) [Fintype S.In] [Fintype S.Out] [Nonempty S.Out] {v : ℕ}
    (s : Bias.Bounds S.toVerifier v (3 / 2 ^ 256)) : Fair C v := by
  refine ⟨fun k W ε h0 hW => ?_, fun m N χ want μ h1 h0 => ?_⟩
  · have u := s.1 k W ε h0 hW
    have e (A : Prog Bytes (Nodes Bytes) (List S.Claim)) := h.2.2.2.2.1 (fun L => ∃ pk w, W pk w ∧ ∀ z ∈ w, (pk, z) ∈ L) fun _ => A
    exact ⟨fun A q c l => (e A).trans_le (u.1 A q c l), fun A q d n c l => (e (A.shadow ())).trans_le (u.2 A q d n c l)⟩
  · simp only [h.2.2.2.2.2.1]; exact s.2.2 m N χ want μ h1 h0
theorem tabled_fixed (g : Bytes → Node) : Tabled (Env.fixed (R := Nodes Bytes) g) All := whole_tabled (whole_fixed g) _
theorem agree_pure {g : Bytes → Node} {p : Prog Bytes (Nodes Bytes) α} {a : α} (h : Common.fixed g p = .pure a) :
    Agree (.fixed g) p (pure a) := (agreeFixed _ _ _ g _ _).2 h

namespace Table
variable {e : Point Table.Key Half (Slice U8) ↪ Bytes} (he : Spells e) {g : Bytes → Node} {X : Ext} (hX : Computes g X)
include hX
theorem owner_spec (s : Node) : let pk := Table.key (M := Id) (onTable g) 20 s
    ∃ k, owner X s = ok k ∧ table.SecretKey.impl.public_key k ⦃ u => pub u = pk ⦄ ∧ ∀ (c : U32) (h : c.val < 2 ^ 20),
      (∀ m, (k.evaluate c m >>= types.Output.to_bytes) ⦃ y =>
        Rust.fixed 32 y.val = Table.eval (M := Id) (onTable g) 20 s pk ⟨c.val, h⟩ (bytes m.val) ⦄) ∧
      k.prove c ⦃ π => proof π = Table.prove (M := Id) (onTable g) 20 s pk ⟨c.val, h⟩ ⦄ := by
  have := WP.spec_imp_exists (owns g X hX (arr 32#usize s))
  rwa [show Rust.fixed 32 (arr 32#usize s).val = s from fixed_arr 32#usize s] at this
theorem keyOf_eq (s : Node) : keyOf X s = Table.key (M := Id) (onTable g) 20 s := by
  obtain ⟨k, e, h, -⟩ := owner_spec hX s
  rw [keyOf, got_of (a := some (Table.key (M := Id) (onTable g) 20 s))]; · rfl
  rw [e, bind_tc_ok]
  step with h as ⟨u, hu⟩
  have w := parsers.2.1 u
  step with w as ⟨b, hb⟩
  rw [fixed_of hb, hu]
include he
theorem fits : (code e X).Fits g := by
  have H : ∀ p, (Sim.fixed (V := Nodes Bytes) g).rel (oracle e p) (onTable g (named p)) := fun p => by
    show Common.fixed g (call (e p)) = _; rw [he p]; rfl
  have slot (c : Fin (2 ^ 20)) : ∃ h, (⟨(word c).val, h⟩ : Fin (2 ^ 20)) = c :=
    have := word_val (n := c) (c.2.trans (by decide)); ⟨this.symm ▸ c.2, Fin.ext this⟩
  refine ⟨Agree.after _ fun s => ?_, fun pk s x => ?_, fun pk s x a => ?_, fun pk x π => agree_pure ?_⟩
  · refine agree_pure ?_
    rw [fixed_bind, show Common.fixed g _ = _ from Table.sim_key _ H 20 s, PMF.pure_bind, keyOf_eq hX]; rfl
  · simp only [code]; split
    · obtain ⟨k, e, -, h⟩ := owner_spec hX s
      obtain ⟨c, ec⟩ := slot x.1
      refine agree_pure (((Sim.fixed g).map some (Table.sim_eval _ H 20 s pk x.1 x.2)).trans (congrArg _ (got_of ?_).symm))
      obtain ⟨b, eb, hb⟩ := WP.spec_imp_exists ((h _ c).1 x.2)
      rw [e, bind_tc_ok, ← LawfulMonad.bind_assoc, eb, bind_tc_ok, hb, ec, ‹pk = _›, keyOf_eq hX]
      exact WP.spec_ok _ |>.2 rfl
    · exact Agree.refl _
  · simp only [code]; split
    · obtain ⟨k, e, -, h⟩ := owner_spec hX s
      obtain ⟨c, ec⟩ := slot x.1
      refine agree_pure (((Sim.fixed g).map _ (Table.sim_prove _ H 20 s pk x.1)).trans (congrArg (fun u => PMF.pure ((u, ()), s)) (got_of ?_).symm))
      obtain ⟨b, eb, hb⟩ := WP.spec_imp_exists (h _ c).2
      rw [e, bind_tc_ok, eb, bind_tc_ok, hb, ec, ‹pk = _›, keyOf_eq hX]
      exact WP.spec_ok _ |>.2 rfl
    · exact Agree.refl _
  · obtain ⟨c, ec⟩ := slot x.1
    refine (Table.sim_verify _ H 20 pk x.1 x.2 π).trans (congrArg _ (verdict_of (V := fun k p =>
      Table.verify (M := Id) (onTable g) 20 k x.1 (bytes x.2.val) p) le_rfl (fun k p u => (sizes.2.1 _ _ _ _ _ _ u).le.trans (by decide)) (fun k p => ?_) pk π).symm)
    refine WP.spec_mono (verifies g X hX k (word x.1) x.2 p) fun r h y => (h y).trans ?_
    exact ⟨fun ⟨k, p, _, u⟩ => ⟨k, p, ec ▸ u⟩, fun ⟨k, p, u⟩ => ⟨k, p, c, ec.symm ▸ u⟩⟩
omit he hX
theorem plays : Plays := fun e he => ⟨fun g _ hX =>
  have c := Table.correct _ _ e 20 _ (tabled_fixed g); have u := (Table.unique _ _ e 20).1 (.fixed g)
  ⟨fits he hX, sound (fits he hX) ⟨fun x _ => c.1 x, c.2⟩, fun A =>
    ((recodeVerifier _ Unit _ _ _ _ (fits he hX).verify).2.1 A).symm.trans_le ((u A (tabled_fixed g)).1.trans (u A (tabled_fixed g)).2)⟩,
  fun _ hF => have c := carries fun g => fits he (hF g); have u := Table.unique _ _ e 20
    ⟨c, fun A q h => (c.1 A).trans_le ((u.1 _ A (tabled_rom _)).1.trans (u.2.2.1 A q h)),
      fun A q d k h => (c.1 _).trans_le ((u.1 _ _ (tabled_rom _)).1.trans (u.2.2.2 A q d k h))⟩⟩
theorem secret_of (h : Secrecy.Merkle) : Secret := fun e he F hF n corrupt hn =>
  hides (carries fun g => fits he (hF g)) (h _ _ e 20 n corrupt (by decide) hn)
theorem page_of (b : Bias.Table) (p : Secrecy.Page) : Page := fun e he _ hF => have c := carries fun g => fits he (hF g)
  ⟨fair c (b _ _ e 20 (by decide)), fun n corrupt hn => figures c (p.2 _ _ e 20 n corrupt le_rfl hn).2⟩
end Table

namespace Chain
open chain_tree
variable {e : Point Node Node (Slice U8) ↪ Bytes} (he : Spells e) {l : Layout} {g : Bytes → Node} {X : Ext} (hX : Computes g X)
theorem place_slot (l : Layout) (p : shape.Pos) : ∃ h, place l ⟨(slot l p).val, h⟩ = p := by
  have h1 : p.1.val < 1024 := p.1.2
  have h2 : p.2.val < 1024 := p.2.2
  cases l <;> simp only [slot] <;> refine ⟨by rw [word_val (by omega)]; omega, Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩ <;>
    simp only [place] <;> rw [word_val (by omega)] <;> omega
include hX
theorem owner_spec (s : Node) : let pk := ChainTree.key (M := Id) (onChains g) shape s
    ∃ k, owner l X s = ok k ∧ k.public_key ⦃ u => full u.root = pk ⦄ ∧ ∀ p : shape.Pos,
      (∀ m, k.evaluate (slot l p) m ⦃ v => types.Output.to_bytes v.1 ⦃ y =>
        Rust.fixed 32 y.val = ChainTree.eval (M := Id) (onChains g) shape s pk p (bytes m.val) ⦄ ⦄) ∧
      k.prove (slot l p) ⦃ π => proof π.1 = ChainTree.prove (M := Id) (onChains g) shape s p ⦄ := by
  obtain ⟨G, h1, h2⟩ := owns g X hX (arr 32#usize s) l
  rw [show Rust.fixed 32 (arr 32#usize s).val = s from fixed_arr 32#usize s] at h2
  obtain ⟨k, e, hk⟩ := WP.spec_imp_exists h1
  refine ⟨k, e, WP.spec_mono (h2 k hk).1 fun _ h => h.2, fun p => ?_⟩
  obtain ⟨c, ec⟩ := place_slot l p
  have := (h2 k hk).2 _ c
  rw [ec] at this
  exact ⟨fun m => WP.spec_mono (this.1 m) fun _ h => h.2, WP.spec_mono this.2 fun _ h => h.2⟩
theorem keyOf_eq (s : Node) : keyOf l X s = ChainTree.key (M := Id) (onChains g) shape s := by
  obtain ⟨k, e, h, -⟩ := owner_spec (l := l) hX s
  rw [keyOf, got_of (a := some (ChainTree.key (M := Id) (onChains g) shape s))]; · rfl
  rw [e, bind_tc_ok]
  step with h as ⟨u, hu⟩
  have w := parsers.2.1 u
  step with w as ⟨b, hb⟩
  rw [fixed_of hb, hu]
include he
theorem fits : (code e l X).Fits g := by
  have H : ∀ p, (Sim.fixed (V := Nodes Bytes) g).rel (oracle e p) (onChains g (named p)) := fun p => by
    show Common.fixed g (call (e p)) = _; rw [he p]; rfl
  refine ⟨Agree.after _ fun s => ?_, fun pk s x => ?_, fun pk s x a => ?_, fun pk x π => agree_pure ?_⟩
  · refine agree_pure ?_
    rw [fixed_bind, show Common.fixed g _ = _ from ChainTree.sim_key _ H shape s, PMF.pure_bind, keyOf_eq hX]; rfl
  · simp only [code]; split
    · obtain ⟨k, e, -, h⟩ := owner_spec (l := l) hX s
      refine agree_pure (((Sim.fixed g).map some (ChainTree.sim_eval _ H shape s pk x.1 x.2)).trans (congrArg _ (got_of ?_).symm))
      obtain ⟨v, ev, hv⟩ := WP.spec_imp_exists ((h x.1).1 x.2)
      obtain ⟨b, eb, hb⟩ := WP.spec_imp_exists hv
      rw [e, bind_tc_ok, ev, bind_tc_ok, eb, bind_tc_ok, hb, ‹pk = _›, keyOf_eq hX]
      exact WP.spec_ok _ |>.2 rfl
    · exact Agree.refl _
  · obtain ⟨k, e, -, h⟩ := owner_spec (l := l) hX s
    refine agree_pure (((Sim.fixed g).map _ (ChainTree.sim_prove _ H shape s x.1)).trans
      (congrArg (fun u => PMF.pure ((u, ()), s)) (got_of ?_).symm))
    obtain ⟨b, eb, hb⟩ := WP.spec_imp_exists (h x.1).2
    rw [e, bind_tc_ok, eb, bind_tc_ok, hb]
    exact WP.spec_ok _ |>.2 rfl
  · obtain ⟨c, ec⟩ := place_slot l x.1
    refine (ChainTree.sim_verify _ H shape pk x.1 x.2 π).trans (congrArg _ (verdict_of (V := fun k p =>
      ChainTree.verify (M := Id) (onChains g) shape k x.1 (bytes x.2.val) p) (by decide) (fun k p u => ?_) (fun k p => ?_) pk π).symm)
    · rw [verify_if] at u
      split at u
      · rename_i v; rw [wire_length, v.1]; decide
      · exact absurd rfl u
    refine WP.spec_mono (verifies g X hX l k (slot l x.1) x.2 p) fun r h y => (h y).trans ?_
    exact ⟨fun ⟨k, p, _, u⟩ => ⟨k, p, ec ▸ u⟩, fun ⟨k, p, u⟩ => ⟨k, p, c, ec.symm ▸ u⟩⟩
omit he hX
theorem plays : Plays := fun e l he => ⟨fun g _ hX =>
  have c := ChainTree.correct _ _ e shape _ (tabled_fixed g); have u := (ChainTree.unique _ _ e shape).1 (.fixed g)
  ⟨fits he hX, sound (fits he hX) ⟨fun x _ => c.1 x, c.2⟩, fun A =>
    ((recodeVerifier _ Unit _ _ _ _ (fits he hX).verify).2.1 A).symm.trans_le ((u A (tabled_fixed g)).1.trans (u A (tabled_fixed g)).2)⟩,
  fun _ hF => have c := carries fun g => fits (l := l) he (hF g); have u := ChainTree.unique _ _ e shape
    ⟨c, fun A q h => (c.1 A).trans_le ((u.1 _ A (tabled_rom _)).1.trans (u.2.2.1 A q h)),
      fun A q d k h => (c.1 _).trans_le ((u.1 _ _ (tabled_rom _)).1.trans (u.2.2.2 A q d k h))⟩⟩
theorem secret_of (h : Secrecy.Chain) : Secret := fun e l he F hF n corrupt => by
  have := hides (carries fun g => fits (l := l) he (hF g)) (h _ _ e shape n corrupt (n * 2 ^ 20 / 2 ^ 256) (le_of_eq (by
    simp only [shape]; norm_num; ring)))
  convert this using 4
  simp only [shape]; norm_num
theorem page_of (b : Bias.ChainTree) (p : Secrecy.Page) : Page := fun e l he _ hF => have c := carries fun g => fits (l := l) he (hF g)
  ⟨fair c (b _ _ e shape), fun n corrupt hn => figures c (p.1 _ _ e shape n corrupt (by decide) hn).1⟩
end Chain
end VrfRefine.TableVrf
