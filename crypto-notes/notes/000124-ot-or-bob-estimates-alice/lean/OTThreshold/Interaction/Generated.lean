import OTThreshold.Interaction.Compile
import OTThreshold.Interaction.Draws

/-! # The views of an efficient protocol

The proofs often say "run the protocol many times", or "let the parties toss more coins and then run another protocol". The
views that result are tuples and tables, and not a single tape with a single list of messages. `Generated μ` says that they
are nevertheless those of a PPT protocol, written in another way, and `Generated.exists_protocol` gives that protocol. -/

noncomputable section
namespace OTThreshold
open Complexity Cryptography

variable {A B A' B' M : ℕ → Type} [∀ κ, Coded (A κ)] [∀ κ, Coded (B κ)] [∀ κ, Coded (A' κ)] [∀ κ, Coded (B' κ)]
  [∀ κ, Coded (M κ)] {I J X Y : Type} [Coded I] [Coded J] [Coded X] [Coded Y] {μ : ∀ κ, Law (A κ × B κ)} {n : ℕ → ℕ}

/-- `μ` is the law of the two views in an efficient protocol without inputs. The parties toss coins and talk, and each view
is the same information as that party's coins together with what was said. -/
inductive Generated (μ : ∀ κ, Law (A κ × B κ)) : Prop
  | intro (C T : ℕ → Type) [∀ κ, Coded (C κ)] [∀ κ, Finite (C κ)] [∀ κ, Nonempty (C κ)] [∀ κ, Coded (T κ)] (R : ℕ → ℕ)
    (τ : ∀ κ, C κ → C κ → T κ) (views : ∀ κ, C κ × C κ → A κ × B κ) (coins : IsTape enc C) (talks : Talks enc R τ)
    (alice : Equivalent (fun ω : Σ κ, C κ × C κ => enc ω.1) (fun ω => (ω.2.1, τ _ ω.2.1 ω.2.2)) fun ω => (views _ ω.2).1)
    (bob : Equivalent (fun ω : Σ κ, C κ × C κ => enc ω.1) (fun ω => (ω.2.2, τ _ ω.2.1 ω.2.2)) fun ω => (views _ ω.2).2)
    (law : ∀ κ, μ κ = ((unif (C κ)).prod (unif (C κ))).map (views κ))

/-- Each party draws a uniform element of a space of bit strings. -/
theorem generated_coins (C : ℕ → Type) [∀ κ, Coded (C κ)] [∀ κ, Bits (C κ)] [∀ κ, Coded (Idx (C κ))]
    [∀ κ, AddCommGroup (C κ)] [∀ κ, LinearBits (C κ)] [∀ κ, Finite (C κ)] (h : PSpace enc C := by ptime) :
    Generated fun κ => (unif (C κ)).prod (unif (C κ)) :=
  ⟨C, _, _, _, fun _ r => r, .of_pspace h, .silent (.const 0), .with_unit, .with_unit, fun _ => rfl⟩

namespace Generated

/-- One algorithm can play both parties. -/
theorem samplable (h : Generated μ) : Samplable μ := by
  obtain ⟨C, T, R, τ, views, coins, talks, alice, bob, law⟩ := h
  exact samplable_iff.2 <| .congr (eq := law) <| (coins.psample.prod coins.psample).map <|
    (alice.forth (fun ω => ω) ptree_ext (PTime.var.fst.pair talks.ptime)).pair
      (bob.forth (fun ω => ω) ptree_ext (PTime.var.snd.pair talks.ptime))

/-- Each party writes its view in another way. -/
theorem recode {φ : ∀ κ, A κ → A' κ} {ψ : ∀ κ, B κ → B' κ} (h : Generated μ) (hφ : Efficient φ) (hψ : Efficient ψ)
    (readA : Readable φ) (readB : Readable ψ) : Generated fun κ => (μ κ).map fun v => (φ κ v.1, ψ κ v.2) := by
  obtain ⟨C, T, R, τ, views, coins, talks, alice, bob, law⟩ := h
  exact ⟨C, T, R, τ, fun κ r => (φ κ (views κ r).1, ψ κ (views κ r).2), coins, talks, alice.trans (readA.equivalent hφ),
    bob.trans (readB.equivalent hψ), fun κ => by rw [law, Law.map_map]⟩

/-- The parties go on to talk about their views. -/
theorem talk {R' : ℕ → ℕ} {τ' : ∀ κ, A κ → B κ → M κ} (h : Generated μ) (talks' : Talks enc R' τ') :
    Generated fun κ => (μ κ).map fun v => ((v.1, τ' κ v.1 v.2), (v.2, τ' κ v.1 v.2)) := by
  obtain ⟨C, T, R, τ, views, coins, talks, alice, bob, law⟩ := h
  exact ⟨C, _, _, _, fun κ r => let v := views κ r; ((v.1, τ' κ v.1 v.2), (v.2, τ' κ v.1 v.2)), coins,
    talks.seq talks' (fun κ r s => (views κ (r, s)).1) (fun κ r s => (views κ (r, s)).2) alice.forth bob.forth,
    .trans .assoc (alice.pair .refl), .trans .assoc (bob.pair .refl), fun κ => by rw [law, Law.map_map]⟩

/-- Two protocols, with independent coins. -/
theorem prod {ν : ∀ κ, Law (A' κ × B' κ)} (h : Generated μ) (h' : Generated ν) :
    Generated fun κ => ((μ κ).prod (ν κ)).map fun v => ((v.1.1, v.2.1), (v.1.2, v.2.2)) := by
  obtain ⟨C, T, R, τ, views, coins, talks, alice, bob, law⟩ := h
  obtain ⟨C', T', R', τ', views', coins', talks', alice', bob', law'⟩ := h'
  let first (ω : Σ κ, (C κ × C' κ) × C κ × C' κ) : Σ κ, C κ × C κ := ⟨ω.1, ω.2.1.1, ω.2.2.1⟩
  let second (ω : Σ κ, (C κ × C' κ) × C κ × C' κ) : Σ κ, C' κ × C' κ := ⟨ω.1, ω.2.1.2, ω.2.2.2⟩
  let both (κ : ℕ) (r : (C κ × C' κ) × C κ × C' κ) :=
    let v := views κ (r.1.1, r.2.1)
    let v' := views' κ (r.1.2, r.2.2)
    ((v.1, v'.1), (v.2, v'.2))
  refine ⟨_, _, _, _, both, coins.prod coins', talks.prod talks',
    .trans .shuffle ((alice.pull first).pair (alice'.pull second)),
    .trans .shuffle ((bob.pull first).pair (bob'.pull second)), fun κ => ?_⟩
  rw [law, law', Law.map_prod_map, prod_shuffle, unif_prod_unif]
  rfl

/-- Polynomially many independent executions. -/
theorem iid (h : Generated μ) (hn : PolyTime n) :
    Generated fun κ => ((μ κ).iid (Fin (n κ))).map fun v => (fun i => (v i).1, fun i => (v i).2) := by
  obtain ⟨C, T, R, τ, views, coins, talks, alice, bob, law⟩ := h
  have copies : Listed enc fun κ => Fin (n κ) := .fin hn.ptime
  let part (p : Σ ω : Σ κ, (Fin (n κ) → C κ) × (Fin (n κ) → C κ), Fin (n ω.1)) : Σ κ, C κ × C κ :=
    ⟨p.1.1, p.1.2.1 p.2, p.1.2.2 p.2⟩
  refine ⟨fun κ => Fin (n κ) → C κ, fun κ => Fin (n κ) → T κ, R, fun κ r s i => τ κ (r i) (s i),
    fun κ r => (fun i => (views κ (r.1 i, r.2 i)).1, fun i => (views κ (r.1 i, r.2 i)).2),
    .pi copies (coins.pull Sigma.fst ptree_ext), .pi copies talks.rounds (talks.pull Sigma.fst ptree_ext),
    .trans .zip (alice.pull part).pi, .trans .zip (bob.pull part).pi, fun κ => ?_⟩
  simp only [law, Law.iid, Law.pi_map, Law.pi_prod, unif_pi]
  rfl

theorem aliceSends {f : ∀ κ, A κ → M κ} (h : Generated μ) (hf : Efficient f) :
    Generated fun κ => (μ κ).map fun v => ((v.1, f κ v.1), (v.2, f κ v.1)) := h.talk (.aliceSends (efficient_iff.1 hf))

theorem bobSends {g : ∀ κ, B κ → M κ} (h : Generated μ) (hg : Efficient g) :
    Generated fun κ => (μ κ).map fun v => ((v.1, g κ v.2), (v.2, g κ v.2)) := h.talk (.bobSends (efficient_iff.1 hg))

/-- Each party tosses `n κ` more coins. -/
theorem withTapes (h : Generated μ) (hn : PolyTime n) : Generated fun κ =>
    (μ κ).bind fun v => ((randomTape (n κ)).prod (randomTape (n κ))).map fun r => ((v.1, r.1), (v.2, r.2)) :=
  have length := hn.ptime
  have write : Efficient fun κ (r : Str (n κ)) => List.ofFn r := by efficient
  h.prod ((generated_coins fun κ => Str (n κ)).recode write write readable_ofFn readable_ofFn)

/-- The parties go on to run `π`, on inputs that they compute from their views. -/
theorem andThen {π : ℕ → ProtocolWithInputs I J X Y} {x : ∀ κ, A κ → I} {y : ∀ κ, B κ → J} (h : Generated μ) (hπ : IsPPT π)
    (hx : Efficient x) (hy : Efficient y) :
    Generated fun κ => (μ κ).bind fun v => ((π κ).views (x κ v.1) (y κ v.2)).map fun u => ((v.1, u.1), (v.2, u.2)) :=
  have talks := hπ.talks.comp (fun κ (w : A κ × Tape) => (x κ w.1, w.2)) (fun κ (w : B κ × Tape) => (y κ w.1, w.2))
    (by ptime [hx.call]) (by ptime [hy.call])
  ((h.withTapes hπ.coins).talk talks).recode
    (φ := fun κ (w : (A κ × Tape) × List Message) => (w.1.1, View.mk (x κ w.1.1) w.1.2 w.2))
    (ψ := fun κ (w : (B κ × Tape) × List Message) => (w.1.1, View.mk (y κ w.1.1) w.1.2 w.2))
    (by efficient [hx.call]) (by efficient [hy.call])
    (fun _ _ _ _ h => (h.fst.pair (View.ptime_tape h.snd)).pair (View.ptime_messages h.snd))
    fun _ _ _ _ h => (h.fst.pair (View.ptime_tape h.snd)).pair (View.ptime_messages h.snd)

/-- **The views are those of a PPT protocol,** with any efficient outputs. A party's view in that protocol is an efficient
function of its view in `μ`, so it tells an efficient attacker nothing more. -/
theorem exists_protocol [Finite X] [Finite Y] {x : ∀ κ, A κ → X} {y : ∀ κ, B κ → Y} (h : Generated μ) (hx : Efficient x)
    (hy : Efficient y) :
    ∃ (π : ℕ → Protocol X Y) (φ : ∀ κ, A κ → View Unit) (ψ : ∀ κ, B κ → View Unit), IsPPT π ∧ Efficient φ ∧ Efficient ψ ∧
      ∀ κ, (π κ).views () () = (μ κ).map (fun v => (φ κ v.1, ψ κ v.2)) ∧
        ∀ v ∈ (μ κ).support, (π κ).outA (φ κ v.1) = x κ v.1 ∧ (π κ).outB (ψ κ v.2) = y κ v.2 := by
  obtain ⟨C, T, R, τ, views, coins, talks, alice, bob, law⟩ := h
  have : Nonempty X := ⟨x 0 (views 0 (Classical.arbitrary _)).1⟩
  have : Nonempty Y := ⟨y 0 (views 0 (Classical.arbitrary _)).2⟩
  obtain ⟨outA, hX, outA_eq⟩ := (alice.forth.map hx).exists_efficient (A := fun κ => C κ × T κ) (.of_listed (.const X))
  obtain ⟨outB, hY, outB_eq⟩ := (bob.forth.map hy).exists_efficient (A := fun κ => C κ × T κ) (.of_listed (.const Y))
  have noInput : Readable fun _ (_ : Unit) => () := fun _ _ _ _ h => h
  obtain ⟨π, tape, write, ppt, htape, hwrite, runs⟩ :=
    (talks.comp (fun κ (w : Unit × C κ) => w.2) (fun κ (w : Unit × C κ) => w.2) (by ptime) (by ptime)).exists_protocol
      (.const _) (.const _) coins noInput noInput (outA := fun κ w => outA κ (w.1.2, w.2))
      (outB := fun κ w => outB κ (w.1.2, w.2)) (by efficient [hX.call]) (by efficient [hY.call])
  have view : Efficient fun κ (w : C κ × T κ) => (tape κ w.1, write κ w.2) := by efficient [htape.call, hwrite.call]
  obtain ⟨φ, hφ, φ_eq⟩ := (alice.back.map view).exists_efficient
  obtain ⟨ψ, hψ, ψ_eq⟩ := (bob.back.map view).exists_efficient
  simp only [Sigma.forall] at outA_eq outB_eq φ_eq ψ_eq
  refine ⟨π, fun κ v => ⟨(), (φ κ v).1, (φ κ v).2⟩, fun κ v => ⟨(), (ψ κ v).1, (ψ κ v).2⟩, ppt, by efficient [hφ.call],
    by efficient [hψ.call], fun κ => ⟨?_, fun v hv => ?_⟩⟩
  · simp only [(runs κ).2.1 () (), law, Law.map_map, φ_eq, ψ_eq]
  · obtain ⟨r, -, rfl⟩ := Law.mem_support_map.1 (law κ ▸ hv)
    simpa only [φ_eq, ψ_eq, outA_eq, outB_eq] using (runs κ).2.2 ((), r.1) ((), r.2)

end Generated

theorem IsPPT.generated {π : ℕ → Protocol X Y} (h : IsPPT π) : Generated fun κ => (π κ).views () () := by
  have forget : Efficient fun (_ : ℕ) (w : Str 0 × View Unit) => w.2 := by efficient
  have read : Readable fun _ (w : Str 0 × View Unit) => w.2 := fun _ _ _ _ h =>
    ((PTime.const (0 : Str 0)).pair h).congr fun _ => Prod.ext (Subsingleton.elim ..) rfl
  simpa using ((generated_coins fun _ => Str 0).andThen (x := fun _ _ => ()) (y := fun _ _ => ()) h (by efficient)
    (by efficient)).recode forget forget read read

end OTThreshold
