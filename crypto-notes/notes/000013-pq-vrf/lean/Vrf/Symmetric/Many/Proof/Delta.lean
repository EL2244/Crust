import Vrf.Symmetric.Many.Proof.DeltaIdeal
import Vrf.Symmetric.Many.Proof.Counts
import Vrf.Symmetric.Secret.Proof.Delta
/-! # δ from hiding, the listing game and the telling game, for many users -/
noncomputable section
namespace Vrf.Symmetric.Many
open Classical Vrf.Core Function Vole AsconVrf
open Common hiding right Block PK
open Nizk (World calls_serve_le)
open Hop (calls_call calls_add calls_le)
variable {G Z W P P' K Y α : Type} {RG : G → Type} {V : Z → Type}

section Counts
variable (F : Frame RG V W K) {N : ℕ} {rel rel' : F.St → W → Prop} (Γ' : Nizk.System rel' V P' K) (μ : PMF Y) (A : (users F N Γ' Y).Player Prop)
theorem keeper_calls {o o' n} (h₁ : ∀ c, o' (.inl c) → o (.inl (.inl c))) (h₂ : ∀ g z, o' (.inr (.act (.inr g))) → o (.inl (.inr z)))
    (h₃ : ∀ x c, o' (.inr (.act (.inl x))) → o (.inr c)) (h : ∀ k, Law.Calls o (A k) n) (pk) : Law.Calls o' ((keeper F N Γ' μ).run A pk) n := by
  refine calls_aside _ (calls_le (n := 0) trivial (fun _ => calls_add (m := 0) (calls_serve_le (fun x s => ?_) (h _) _) fun _ => trivial) (by omega))
  have le : ∀ {a b : Bool}, (a → b) → a.toNat ≤ b.toNat := by decide
  rcases x with (c | z) | e | (⟨i, x, a⟩ | i) | p
  · exact Law.calls_map.2 (calls_call _ (le (h₁ c)))
  · simp only [keeper]; cases known F s.1 s.2.2 z
    · exact calls_add (m := 0) (tip_calls fun u => by exact calls_call _ (le (h₂ u z))) fun _ => Law.calls_map.2 (calls_call _ le_rfl)
    · exact Law.calls_mono (Law.calls_map.2 (calls_call _ le_rfl)) (Nat.zero_le _)
  · exact Law.calls_mono (Law.calls_map.2 (calls_call _ le_rfl)) (Nat.zero_le _)
  · exact Law.calls_map.2 (calls_call _ (le (h₃ _ _)))
  · trivial
  · exact p.elim
theorem keeper_names {n} (h : ∀ k, Law.Calls Sum.isRight (A k) n) (pk) : Ends (·.2.length ≤ n) ((keeper F N Γ' μ).run A pk) := by
  refine Ends.aside _ ((ends_size (o₂ := Sum.isRight) (k₁ := 1) (k₂ := 0) (·.2.1.length) (fun x s => ?_) (h _) (h _) _).bind fun r hr =>
    hr.trans_eq (by simp))
  rcases x with (c | z) | e | (⟨i, x, a⟩ | i) | p
  · exact (Ends.all _ fun _ => by simp).map
  · simp only [keeper]; cases known F s.1 s.2.2 z
    exacts [Ends.then _ fun _ => (Ends.all _ fun _ => by simp).map, (Ends.all _ fun _ => by simp).map]
  · exact (Ends.all _ fun _ => by simp).map
  · exact (Ends.all _ fun _ => by simp).map
  · exact Nat.le_add_right ..
  · exact p.elim
variable [Nonempty F.D] [Nonempty F.H] [Nonempty F.X] (Γ : Nizk.System rel V P K) (J : Subjects V F.St) (rc : P → P') (once : Prop) (y₀ : F.Val)
theorem teller_step (o : (G ⊕ Z) ⊕ (F.keyed.testedAny N).Ask → Bool) (hz : ∀ z, o (.inl (.inr z)) = false) {w v : ℕ}
    (hw : ∀ pk d x y, Law.Calls (fun g => o (.inl (.inl g))) (F.claim pk d x y) w) (hv : ∀ x, (o (.inr (.output x))).toNat ≤ v) (c s) :
    Law.Calls o ((teller F N Γ' Γ J rc once y₀).host c s)
      ((onOracle (o ∘ .inl) c).toNat + w * (onOracle J.holds c).toNat + (v + w) * (onAct c).toNat) := by
  have z {β} (p : Prog Z V β) : Law.Calls (o ∘ .inl) (Nizk.own p : World RG V β) 0 := calls_right (calls_none _ hz)
  have pa {β n} {p : World RG V β} (h : Law.Calls (o ∘ .inl) p n) (c) : Law.Calls (o ∘ .inl) (p.via (F.patch Γ c)) n :=
    Nizk.calls_via_one (fun | .inl _ => calls_call _ le_rfl | .inr _ => Law.calls_mono (z _) (Nat.zero_le _)) h
  rcases c with (c | c) | x | (x | y) | p
  · exact Law.calls_map.2 (calls_left (pa (calls_call _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..))) _))
  · refine Law.calls_map.2 (calls_left (pa ?_ _))
    simp only [Subjects.world, Subjects.relay, onOracle, Subjects.holds, Sum.elim_inr]
    cases J.get c
    · exact calls_call _ (by simp [hz])
    · exact calls_le (m := 0) (calls_left (Law.calls_map.2 (calls_add (n := 0) trivial fun _ => hw ..)))
        (fun _ => Law.calls_map.2 (calls_call _ (by simp [hz]))) (by simp only [Option.isSome_some, Bool.toNat_true]; omega)
  · trivial
  · refine Law.calls_map.2 ?_
    cases (s.2.2.1 x).filter fun _ => once
    · exact calls_le (Law.calls_map.2 (calls_call _ (hv x))) (fun _ => calls_add (Nizk.calls_via_one (fun _ => calls_call _ le_rfl) (calls_left (hw ..)))
        fun _ => calls_add (m := 0) (Nizk.calls_via_one (fun _ => calls_call _ le_rfl) (z _)) fun _ => trivial) (by simp [onAct, onOracle])
    · trivial
  · trivial
  · exact p.elim
theorem teller_calls (o : (G ⊕ Z) ⊕ (F.keyed.testedAny N).Ask → Bool) (hz : ∀ z, o (.inl (.inr z)) = false) {w v b r u n : ℕ}
    (hw : ∀ pk d x y, Law.Calls (fun g => o (.inl (.inl g))) (F.claim pk d x y) w) (hv : ∀ x, (o (.inr (.output x))).toNat ≤ v)
    (hb : ∀ pk, Law.Calls (o ∘ .inl) (F.read pk) b) {B : (proving F N Γ').guessing.Player (Prop × List (Seat F N))}
    (h₁ : ∀ k, Law.Calls (onOracle (o ∘ .inl)) (B k) r) (h₂ : ∀ k, Law.Calls (onOracle J.holds) (B k) u) (h₃ : ∀ k, Law.Calls onAct (B k) n) (pk) :
    Law.Calls o ((teller F N Γ' Γ J rc once y₀).run B pk) (N * b + (r + w * u + (v + w) * n)) := by
  refine calls_add (calls_add (m := 0) (calls_left (reads_calls F hb _)) fun _ => trivial) fun y => calls_add (m := 0) ?_ fun _ => trivial
  simpa [Fin.sum_univ_three] using Nizk.calls_serve (Finset.univ : Finset (Fin 3)) ![onOracle (o ∘ .inl), onOracle J.holds, onAct] ![1, w, v + w]
    (h := (teller F N Γ' Γ J rc once y₀).host) (o' := o) (m := ![r, u, n])
    (fun c s => by simpa [Fin.sum_univ_three] using teller_step F Γ' Γ J rc once y₀ o hz hw hv c s) (p := B y.1)
    (fun i _ => by fin_cases i; exacts [h₁ _, h₂ _, h₃ _]) y.2
end Counts
variable (F : Frame RG V W K) [Nonempty F.D] [Nonempty F.H] [Nonempty F.X] {N : ℕ} {rel rel' : F.St → W → Prop} (Γ' : Nizk.System rel' V P' K)
  (Γ : Nizk.System rel V P K) (J : Subjects V F.St) (rc : P → P') in
theorem delta_counts (T once y₀) (μ : PMF Y) (A : (users F N Γ' Y).Player Prop) (u n h b pk)
    (hb : ∀ pk, Law.Calls Sum.isRight (F.read pk) b) (hu : ∀ k, Law.Calls (below Sum.isRight) (A k) u) (hn : ∀ k, Law.Calls Sum.isRight (A k) n)
    (hh : ∀ k, Law.Calls onOuter (A k) h) : let B := listed F N Γ' Γ J rc once T y₀ μ A pk; let C := told F N Γ' Γ J rc once y₀ μ A pk
    Law.Calls onValue B (2 * n) ∧ (∀ j, (∀ z, (T.salted z).length ≤ j) → Law.Calls onGuess B (h + j * (u + N * b))) ∧
    (∀ t na, (∀ v z, (Γ.guess v z).length ≤ t) → (∀ s π, Law.Calls (fun _ => true) (T.audit s π) na) → Ends (·.length ≤ t * (u + N * b + n * na)) B) ∧
    Law.Calls onValue C n ∧ Law.Calls (· matches .inr (.peek _)) C 0 ∧
    ∀ o v a b c d e, F.Costs (Sum.elim o fun _ => false) a b c d e → (∀ k, Law.Calls (below (Sum.elim o fun _ => false)) (A k) v) →
      Law.Calls (onOracle (Sum.elim o fun _ => false)) B (v + 2 * N * b + (u + n) * (c + d)) ∧
      Law.Calls (onOracle (Sum.elim o fun _ => false)) C (v + N * b + (u + n) * (c + d)) := by
  have or {m r} (h : ∀ k, Law.Calls (below m) (A k) r) := keeper_calls F Γ' μ A (o' := onOracle m) (fun _ h => h) nofun nofun h
  have ac := keeper_calls F Γ' μ A (o' := onAct) nofun nofun (fun _ _ _ => rfl) hn
  have ho : ∀ k, Law.Calls (below J.holds) (A k) u := fun k => via_self (A k) ▸ Nizk.calls_via_one (fun c => calls_call _ (by
    rcases c with ((c | c) | c) | c <;> simp [below, Subjects.holds, Bool.toNat_le])) (hu k)
  have r := renamer_counts F Γ Γ' J rc fun pk => Prod.snd <$> (keeper F N Γ' μ).run A pk
  have u' := r.2.2.2.1 u b hb fun k => Law.calls_map.2 (or hu k)
  have c := lister_counts F Γ T _ once y₀ pk (r.1 n fun k => Law.calls_map.2 (ac k))
  have none {o : (G ⊕ Z) ⊕ (F.keyed.testedAny N).Ask → Bool} (h : ∀ c, o (.inl c) = false) : ∀ k, Law.Calls (onOracle (o ∘ Sum.inl)) ((keeper F N Γ' μ).run A k) 0 :=
    fun _ => calls_none _ fun | .inl c => h c | .inr _ => rfl
  refine ⟨two_mul n ▸ c.1 n (r.2.2.1 n fun k => (keeper_names F Γ' μ A hn k).map), fun j hj => (c.2.2 _ u').1 h j hj (r.2.1 h fun k =>
    Law.calls_map.2 (keeper_calls F Γ' μ A (o' := onGuess) nofun (fun _ _ _ => rfl) nofun hh k)), (c.2.2 _ u').2,
    Law.calls_mono (teller_calls F Γ' Γ J rc once y₀ onValue (fun _ => rfl) (w := 0) (v := 1) (b := 0) (fun _ _ _ _ => calls_none _ fun _ => rfl)
      (fun _ => le_rfl) (fun _ => calls_none _ fun _ => rfl) (none fun _ => rfl) (or ho) ac pk) (by omega),
    Law.calls_mono (teller_calls F Γ' Γ J rc once y₀ _ (fun _ => rfl) (w := 0) (v := 0) (b := 0) (fun _ _ _ _ => calls_none _ fun _ => rfl)
      (fun _ => le_rfl) (fun _ => calls_none _ fun _ => rfl) (none fun _ => rfl) (or ho) ac pk) (by omega), fun o v a b' c' d e hc hv => ⟨?_, ?_⟩⟩
  · exact Law.calls_mono (c.2.1 _ _ _ _ _ _ _ 0 0 hc (fun _ _ => calls_none _ fun _ => rfl) (fun _ _ => calls_none _ fun _ => rfl)
      (r.2.2.2.2 o v u a b' c' d e hc (fun k => Law.calls_map.2 (or hv k)) fun k => Law.calls_map.2 (or ho k))) (le_of_eq (by ring))
  · exact Law.calls_mono (teller_calls F Γ' Γ J rc once y₀ (onOracle (Sum.elim o fun _ => false)) (fun _ => rfl) (v := 0) (fun _ _ _ _ => claim_calls F hc ..) (fun _ => le_rfl)
      hc.read (or hv) (or ho) ac pk) (le_of_eq (by ring))
theorem deltaCounts : DeltaCounts := fun _ _ _ _ _ _ _ _ F _ _ _ _ _ Γ' Γ J rc _ T once y₀ _ => delta_counts F Γ' Γ J rc T once y₀
theorem deltaHashes : DeltaHashes := fun G Z W P P' K RG V F _ _ _ rel rel' Γ' Γ J rc N T once y₀ Y μ A u n a b ns na pk ha hb hs ht hu hn => by
  have or := keeper_calls F Γ' μ A (o' := onOracle Sum.isRight) (fun _ h => h) nofun nofun hu
  have ac := keeper_calls F Γ' μ A (o' := onAct) nofun nofun (fun _ _ _ => rfl) hn
  have r := renamer_counts F Γ Γ' J rc fun pk => Prod.snd <$> (keeper F N Γ' μ).run A pk
  have c := lister_counts F Γ T _ once y₀ pk (r.1 n fun k => Law.calls_map.2 (ac k))
  refine ⟨Law.calls_mono (c.2.1 _ _ _ _ _ _ _ ns na (costs_right F ha hb) hs ht (r.2.2.2.1 u b hb fun k => Law.calls_map.2 (or k))) (le_of_eq (by ring)),
    calls_le (calls_add (m := 0) (calls_left (reads_calls F hb _)) fun _ => trivial) (fun y => calls_add (m := 0)
      (calls_two (k₁ := 1) (k₂ := ns) (fun c s => ?_) (or _) (ac _) _) fun _ => trivial) (le_of_eq (by ring))⟩
  have pa {β n} {p : World RG V β} (h : Law.Calls Sum.isRight p n) (c) : Law.Calls Sum.isRight (p.via (F.patch Γ c)) n :=
    Nizk.calls_via_one (fun x => by
      rcases x with x | z
      · exact calls_call _ le_rfl
      simp only [Frame.patch, Nizk.System.patched]
      cases Γ.set c z
      exacts [calls_call _ le_rfl, trivial]) h
  rcases c with (c | c) | x | (x | y) | p
  · exact Law.calls_map.2 (calls_left (pa (calls_call _ (Nat.zero_le _)) _))
  · refine Law.calls_map.2 (calls_left (pa ?_ _))
    simp only [Subjects.world, Subjects.relay]
    cases J.get c
    · exact calls_call _ le_rfl
    · exact calls_le (n := 0) (calls_left (calls_none _ fun _ => rfl)) (fun _ => Law.calls_map.2 (calls_call _ le_rfl)) le_rfl
  · trivial
  · refine Law.calls_map.2 ?_
    cases (s.2.2.1 x).filter fun _ => once
    · exact calls_le (Law.calls_map.2 (calls_call _ le_rfl)) (fun _ => calls_add (n := 0)
        (Nizk.calls_via_one (o := Sum.isRight) (fun | .inl _ => calls_call _ le_rfl | .inr _ => calls_call _ le_rfl) (calls_left (calls_none _ fun _ => rfl)))
        fun _ => calls_add (m := 0) (Nizk.calls_via_one (o := Sum.isRight) (fun | .inl _ => calls_call _ le_rfl | .inr _ => calls_call _ le_rfl)
          (Nizk.calls_own (hs ..))) fun _ => trivial) (by simp [onAct, onOracle])
    · trivial
  · trivial
  · exact p.elim
theorem simulable : Simulable := fun G Z W P P' K RG V F _ _ _ rel rel' Γ' Γ J rc N E m T good once y₀ ε hT hl hr c₁ c₂ hh hq h0 hs o o' hε
    Y μ ω η A u n a b ha hb hu hn => by
  have hE := steady_of_tabled hT
  let B := (keeper F N Γ' μ).run A
  let B' := (renamer₂ F Γ Γ' J rc).run B
  have r := renamer_counts F Γ Γ' J rc fun pk => Prod.snd <$> B pk
  have q (k) : Law.Calls (onOracle Sum.isRight) (B' k) (u + N * b) := Law.calls_map.1 (snd_renamer F Γ Γ' J rc B k ▸ r.2.2.2.1 u b hb
    (fun k => Law.calls_map.2 (keeper_calls F Γ' μ A (o' := onOracle Sum.isRight) (fun _ h => h) nofun nofun hu k)) k)
  have q' (k) : Law.Calls onAct (B' k) n := Law.calls_map.1 (snd_renamer F Γ Γ' J rc B k ▸ r.1 n
    (fun k => Law.calls_map.2 (keeper_calls F Γ' μ A (o' := onAct) nofun nofun (fun _ _ _ => rfl) hn k)) k)
  have key (φ : Prop → Prop) : (beside E (.random fun _ => μ)).Pr (φ <$> (users F N Γ' Y).bare.run A ()) ≤ ε (u + N * (a + 2 * b)) n +
      F.keyed.listingAny N E (listed F N Γ' Γ J rc once T y₀ μ A) + E.Pr (φ <$> (F.keyed.testedAny N).bare.run (told F N Γ' Γ J rc once y₀ μ A) ()) +
      F.keyed.flawed N good E := by
    have h := costs_right F ha hb
    have f : Nizk.Asker.Fits ((asker₂ F Γ good once φ).run B' ()) (u + N * (a + 2 * b)) n := fits_iff.2
      ⟨calls_le (calls_add (up_calls F (Law.calls_map.2 (Hop.calls_each fun _ => ha))) fun _ => Law.calls_map.2 (up_calls F (reads_calls F hb _))) (fun y =>
        calls_add (m := 0) (calls_two (asker_step F Γ h good once) (q _) (q' _) _) fun r =>
          Law.calls_map.2 (Law.calls_map.2 (up_calls F (Law.calls_map.2 (calls_mapM (k := 0)
            (fun _ => Law.calls_map.2 (value_calls F h ..)) _))))) (by ring_nf; omega),
      calls_le (calls_add (up_proofs F _) fun _ => Law.calls_map.2 (up_proofs F _)) (fun y =>
        calls_add (m := 0) (calls_serve_le (asker_proofs F Γ good once) (q' _) _) fun r => Law.calls_map.2 (Law.calls_map.2 (up_proofs F _))) (by omega)⟩
    have s₀ := hε _ _ _ f
    have s₁ := hE.pr_le fun g => held_le F Γ' g μ φ A
    have s₂ := verdict_named F Γ φ Γ' J rc B hE hl hr c₁ c₂
    have s₃ := hE.pr_le fun g => (verdict_real F Γ g good once φ B' hh hs o).trans (F.real_le Γ T g _)
    have s₄ := hE.pr_le_add le_rfl fun g => (verdict_ideal F Γ T g good once y₀ φ B' hh hq h0 hs o').trans (by rw [ENNReal.ofReal_zero, add_zero])
    have s₅ := hE.pr_le_add le_rfl fun g => (either_le F g φ ((lister₂ F Γ T once y₀).run B')).trans (by rw [ENNReal.ofReal_zero, add_zero])
    have s₆ := hE.pr_le fun g => tell_le F Γ T g once y₀ φ Γ' J rc h0 B
    have e : (fun k => Prod.snd <$> (lister₂ F Γ T once y₀).run B' k) = listed F N Γ' Γ J rc once T y₀ μ A := funext fun k =>
      (snd_lister ..).trans (congrArg (Quantum.Code.run _ · k) (funext fun k => snd_renamer ..))
    rw [e] at s₅
    rw [Qrom.Normal.beside_pr]
    unfold Keyed.listingAny Keyed.flawed told
    unfold System.chance at *
    unfold Nizk.System.slack at s₀
    linarith
  have k₁ := key id
  have k₂ := key Not
  have t := abs_le.1 (le_refl (F.keyed.tellingAny N E ω η (told F N Γ' Γ J rc once y₀ μ A)) :)
  rw [ideal_same F Γ once rc Γ' J y₀ μ ω η hT A] at t
  rw [id_map, id_map] at k₁
  rw [Common.Env.pr_not, Common.Env.pr_not] at k₂
  refine abs_le.2 ⟨?_, ?_⟩ <;> unfold System.real at * <;> linarith [t.1, t.2]

theorem crate_delta (hf : Flawed) (In : Type) [Finite In] (m : ℕ) (u : Setting) [Finite u.Lane] (ν : ℕ) (hc : u.Crate) (hw : u.Wired) (hν : 0 < ν)
    (A q n) (h₁ : ∀ k, Law.Calls (below Sum.isRight) (A k) q) (h₂ : ∀ k, Law.Calls Sum.isRight (A k) n) :
    let F := aesFrame In (params In u); let Γ' := aesSystem (params In u) Stmt.name 0; let Γ := Cipher.system₂ (params In u) (2 * ν)
    let μ := unif Cipher.Dg
    (simulator F m Γ' Γ saltSubjects dress True _ (unif PK) (unif Block)).delta (beside (aesWorld In u) (.random fun _ => μ)) (fun _ => μ) A ≤
      Cipher.hideErr₂ (params In u) ν (q + m * 1920) n + F.keyed.listingAny m (aesWorld In u) (listed F m Γ' Γ saltSubjects dress True (wary _) (0 : Block) μ A) +
        F.keyed.tellingAny m (aesWorld In u) (unif PK) (unif Block) (told F m Γ' Γ saltSubjects dress True (0 : Block) μ A) + twinErr m := by
  obtain ⟨ok, ex, -⟩ := sets In u hc hw
  have hW : Whole (Env.random (law expand In)) := Proof.whole_random _
  have a := stream_calls (params In u)
  have : Finite (St In) := Finite.of_injective (fun s => (s.pk, s.x, s.y, s.d, s.h)) (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl)
  have := simulable _ _ _ _ _ _ _ _ (aesFrame In (params In u)) _ _ (aesSystem (params In u) Stmt.name 0) (Cipher.system₂ (params In u) (2 * ν))
    saltSubjects dress m (aesWorld In u) _ (wary _) (fun _ => True) True (0 : Block) (Cipher.hideErr₂ (params In u) ν)
    (Proof.whole_tabled (Proof.whole_beside hW (Proof.whole_beside (Proof.whole_random _)
      (Proof.whole_beside (Proof.whole_table ..) (Proof.whole_table ..)))) _)
    ((looseWorlds _ _ _ (Proof.whole_tabled hW _)).2.2 _ hW) (fun σ s w => renamings.2 (params In u) Stmt.name _ _ σ s w rfl)
    (keygen_calls (j := 320 * 0) (a _ 0 fun _ => le_rfl) (a _ 0 fun _ => le_rfl))
    (read_calls (j := 320 * 0) (a _ 0 fun _ => le_rfl) (a _ 0 fun _ => le_rfl))
    (honest _ _ _ _ _ _ _ (fun _ _ _ h => holds_witness h) fun _ => rfl)
    ⟨fun z => !(z matches .inr (.inr _)), fun z hz => ?_, keygen_calls (j := 320 * 0) (a _ 0 fun _ => le_rfl) (a _ 0 fun _ => le_rfl),
      read_calls (j := 320 * 0) (a _ 0 fun _ => le_rfl) (a _ 0 fun _ => le_rfl)⟩ (fun _ => rfl)
    (fun s s' h => by rcases h with rfl | ⟨rfl, -⟩ <;> exact ⟨rfl, rfl⟩)
    (fun _ g s w => ⟨_, (Math.fixed_seq ..).trans ((congrArg (PMF.bind · _) (Math.fixed_sample ..)).trans ((PMF.pure_bind ..).trans
      (fixed_eq_val g (Cipher.noDraw_prove _ _))))⟩) (absurd trivial)
    (fun B q n f => ((watchCounts.2 _ _ _ B).symm ▸ Cipher.hides₂ _ ν inferInstance inferInstance inferInstance ok ex
      (constraints In u.G.K).2.1 hν _ _ _ B q n f :)) _ (unif Cipher.Dg) (unif PK) (unif Block) A q n (2 * (320 * 1)) (2 * (320 * 1))
    (isRight_eq ▸ keygen_calls (a _ 1 fun _ => le_rfl) (a _ 1 fun _ => le_rfl))
    (isRight_eq ▸ read_calls (a _ 1 fun _ => le_rfl) (a _ 1 fun _ => le_rfl)) h₁ h₂
  · exact this.trans (add_le_add_right ((hf In m).1 u) _)
  · rcases z with z | z | z
    exacts [absurd rfl hz, absurd rfl hz, ⟨rfl, fun u v => (congrArg (List.take _) (List.flatMap_eq_nil_iff.2 fun y _ => by cases y.2 <;> rfl)).trans List.take_nil⟩]
theorem hashed_delta (hf : Flawed) (In : Type) (m : ℕ) (G : Gadget) (c : ℕ) (s : Sizes) (co t ε)
    (H : (leanHiding (lean In G c s co t) ((), fun _ _ => ())).Hides Pt.law ε) (A q n) (h₁ : ∀ k, Law.Calls (below Sum.isRight) (A k) q)
    (h₂ : ∀ k, Law.Calls Sum.isRight (A k) n) : let a := ((), fun _ _ => ())
    let F := hashFrame In _; let Γ' := hashSystem (lean In G c s co 0) a Stmt.name; let Γ := leanHiding (lean In G c s co t) a
    let μ := unif Cipher.Dg; let E := hashWorld In G c s
    (simulator F m Γ' Γ hashedSubjects dress False _ (unif PK) (unif Block)).delta (beside E (.random fun _ => μ)) (fun _ => μ) A ≤
      ε q n + m / 2 ^ 128 + F.keyed.listingAny m E (listed F m Γ' Γ hashedSubjects dress False .none (0 : Block) μ A) +
        F.keyed.tellingAny m E (unif PK) (unif Block) (told F m Γ' Γ hashedSubjects dress False (0 : Block) μ A) + twinErr m := by
  have hT := Proof.whole_tabled (Proof.whole_random (law direct In)) fun _ => true
  have := simulable _ _ _ _ _ _ _ _ (hashFrame In _) _ _ (hashSystem (lean In G c s co 0) ((), fun _ _ => ()) Stmt.name)
    (leanHiding (lean In G c s co t) ((), fun _ _ => ())) hashedSubjects dress m (hashWorld In G c s) _ .none (offset · ≠ 0) False
    (0 : Block) _ (tabled_rom_all hT _) ((looseWorlds _ _ _ hT).1 _ _ _ _ _ hashedSubjects_law)
    (fun σ s w => renamings.1 (lean In G c _ co t) _ _ _ _ _ _ _ _ σ s w rfl rfl rfl rfl) (isRight_eq ▸ hash_keygen In) (isRight_eq ▸ hash_read In)
    ((framed In _ _ _ _ _ _ _ _ _ G _ _).2.2 _ _ _ _).2 ⟨fun _ => true, fun _ h => absurd rfl h, hash_keygen In, hash_read In⟩ (fun _ => rfl)
    (fun s s' h => by rcases h with rfl | ⟨rfl, -⟩ <;> exact ⟨rfl, rfl⟩) False.elim (fun _ _ => rfl)
    (fun B q n f => ((watchCounts.1 _ _ _ _ _ _ _ B).1.symm ▸ H _ _ _ B q n f :)) _ (unif Cipher.Dg) (unif PK) (unif Block) A q n 0 0
    (isRight_eq ▸ hash_keygen In) (isRight_eq ▸ hash_read In) h₁ h₂
  exact this.trans ((add_le_add_right ((hf In m).2 _ _ _) _).trans_eq (by simp only [mul_zero, add_zero]; ac_rfl))
end Vrf.Symmetric.Many
