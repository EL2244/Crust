import WalkPrivacy.ToyLedgerRuns
import WalkPrivacy.PrivacyInstance
import WalkPrivacy.MixerFreeRuns
/-! privacy: an instance with a remix. -/
open Classical
noncomputable section
namespace WalkPrivacy.WalkResults
open Reproofs Law MaskedHiding NodeHiding NodeHiding.HidingResults WalkPrivacy World
open PrunedLedger (AdvBox tbl Form gameR moveR)

variable {K F Zd Tau Td : Type} [Field K] [Finite K] [Field F] [CharP F 2] [Finite F] [Algebra K F] (Su : Setup K F)
  (b : Module.Basis (Fin 3) K F) (R₀ : Reg K F Bool K F ((K × K) × Option Td) Zd 8) (hn : R₀.n false ≤ R₀.n true)
  (h : Bool → Hsh (Fin 8 → K) (Option (Vw K F)) (Coin F) (Fin n0) K Zd 55 8) (Fn : Td → Tau) (stm : Form → ℕ → K)

/-- The same for an adversary that mines a remix (an epoch at which the plan was not released):
again P_stop = ε* = 0 for any N, H, 𝖥 and seeding; on the toy hash the game runs to its end. -/
theorem privacy_remix {Wd Dg Seed Sd Tb Key : Type} [Finite Tau] [Nonempty Tau] [Finite Td] [Nonempty Td]
    [Finite Wd] [Nonempty Wd] [Finite Dg] [Finite Seed] [Nonempty Seed] [Finite Sd] [Nonempty Sd] [Finite Tb]
    [Finite Key] [Nonempty Key] (N : ℕ) [NeZero N] (H) (R : Rows (Tau × K) Unit Wd Dg Seed Sd Unit Tb Key _ _ 8) :
    let Nd := Toy.nodeB b R₀ hn h Fn
    let w := {toyW Su b R₀ hn h Fn stm with A := fun _ => lift mixer}
    let Z := PrunedLedger.cZ 99999 90
    (∀ τ, (Nd τ).R.app = branch Toy.app w.Fn τ ∧ (Nd τ).ZSC Su) ∧
    (∀ td i, (w.base td).w (some i) ≠ 0 → ∃ x r, (Nd (w.Fn td)).R.Valid (true, r) x ∧ i = fun _ => simIn td x) ∧
    (∃ prf col prg, w.Terms PrunedLedger.ToySizeRuns.P PrunedLedger.ToySizeRuns.S N H (tbl Z).atom R (stray PrunedLedger.ToySizeRuns.P) prf col prg 0 0) ∧
    (∀ td i D, w.B 8 td i D = mixer) ∧ (∃ e e', Ledger PrunedLedger.ToySizeRuns.P PrunedLedger.ToySizeRuns.S N H mixer (PrunedLedger.cQ 90) Z e e') ∧
    ∀ τ a s, ends w τ () a (stray PrunedLedger.ToySizeRuns.P) s mixer = some true := by
  intro Nd w Z
  have v : ∀ τ r, (Nd τ).R.Valid (true, r) (kid b R₀ hn h Fn τ r) := fun τ r =>
    ⟨trivial, .cons ⟨trivial, rfl, acc_true (Nd τ).R false 0⟩ .nil, rfl⟩
  have bd : ∀ f : Bool → Bool → ℝ, ∃ c, ∀ s t, f s t ≤ c := fun f =>
    (Finite.exists_le fun p : Bool × Bool => f p.1 p.2).imp fun c q s t => q (s, t)
  refine ⟨fun τ => ⟨rfl, (toy_branch Su b R₀ hn h Fn τ).2.1⟩, fun td i e => ⟨_, 0, v _ 0, (Option.some.inj (supp_ret e)).symm⟩,
    ?_, fun td i D => prog_lift w (fun _ => trivial) _ _ 5 0 mixer_moves le_rfl, ?_, fun τ a s => ?_⟩
  · obtain ⟨a, e⟩ := w.pr0_eq PrunedLedger.ToySizeRuns.P PrunedLedger.ToySizeRuns.S N H (tbl Z).atom R
    have z : ∀ g ≤ stray PrunedLedger.ToySizeRuns.P, ∀ s (u : End 2 Unit → Bool), (∀ b, u (.bit b) = false) →
        w.pr0 PrunedLedger.ToySizeRuns.P PrunedLedger.ToySizeRuns.S N H (tbl Z).atom R True g s u = 0 := by
      intro g c s u hu
      have n : ∀ ω a, ¬ u (w.fin (cap := 8) PrunedLedger.ToySizeRuns.P PrunedLedger.ToySizeRuns.S N H (tbl Z).atom True g s ω a) = true := fun ω a => by
        obtain ⟨x, q⟩ : ∃ x, w.fin (cap := 8) PrunedLedger.ToySizeRuns.P PrunedLedger.ToySizeRuns.S N H (tbl Z).atom True g s ω a = .bit x :=
          no_halt' _ _ w PrunedLedger.ToySizeRuns.P_ok c (fun hon B n m Y an _ q => ⟨_, by simp only [w, toyW, form_same _ _ _ _ _ _ _ q], v _ _⟩)
            mixer _ _ _ _ (Reach.init.iv (S := PrunedLedger.ToySizeRuns.S) PrunedLedger.ToySizeRuns.P_ok) nofun (mixer_free _)
        rw [q, hu]; nofun
      simp only [e, Pr, n, Bool.false_eq_true, if_false, E_const]
    refine ⟨_, _, _, (bd _).choose_spec, (bd _).choose_spec, (bd _).choose_spec, fun s => le_of_eq ?_,
      fun s => (z _ le_rfl s _ fun _ => rfl).le⟩
    rw [z none' (fun _ _ _ _ _ _ => False.elim) s End.isStop fun _ => rfl, w_bind, zero_add]
    exact (E_congr _ fun td => by_contra fun c => by cases supp_ret c).trans (E_const _ 0)
  · let A := fun o s => mixer.side PrunedLedger.ToySizeRuns.P (·.tx H) o s
    have sh : ∀ o s, PrunedLedger.Short 99999 (PrunedLedger.play' PrunedLedger.ToySizeRuns.P PrunedLedger.ToySizeRuns.S (A o s)) 90 :=
      fun | o, false => mixer0 _ o | o, true => mixer1 _ o
    obtain ⟨e, e0, he⟩ := bound_list (fun x : Bool × Bool × List (PrunedLedger.Nm Z) => x.2.2.head?.elim 0 fun K =>
      KeyedHops.redAdv N H PrunedLedger.keyPos x.2.2.tail K (PrunedLedger.vacant K.1) ((PrunedLedger.gameG PrunedLedger.ToySizeRuns.P PrunedLedger.ToySizeRuns.S H Z (A x.1 x.2.1)).pg (!x.2.1)))
      ([false, true] ×ˢ [false, true] ×ˢ (PrunedLedger.keyList Z).tails)
    obtain ⟨e', -, he'⟩ := bound_list (fun x : Bool × Bool × ℕ => Hide.avg N fun y =>
      (PrunedLedger.gameG PrunedLedger.ToySizeRuns.P PrunedLedger.ToySizeRuns.S H Z (A x.1 x.2.1)).find H N y (some x.2.2)) ([false, true] ×ˢ [false, true] ×ˢ List.range Z)
    have bl : ∀ s, s ∈ [false, true] := by decide
    refine ⟨e, e', e0, mixer_keeps, fun o s => ⟨fun K => K.2.1 ≤ PrunedLedger.cB 99999 90, PrunedLedger.keys_low,
      (PrunedLedger.counters (sh o s)).1, (PrunedLedger.counters (sh o s)).2.1, fun K T q => ?_, fun j q => he' (o, s, j)
        (List.pair_mem_product.2 ⟨bl o, List.pair_mem_product.2 ⟨bl s, List.mem_range.2 q⟩⟩)⟩⟩
    split
    · exact he (o, s, K :: T) (List.pair_mem_product.2 ⟨bl o, List.pair_mem_product.2 ⟨bl s, (List.mem_tails _ _).2 q⟩⟩)
    · exact (PrunedLedger.counters (sh o s)).2.2 _ T K (Nat.lt_of_not_le fun q => ‹¬ _ = true› (decide_eq_true q))
  · have r := (run_lift _ _ w (τ := τ) (fun _ => trivial) (ξ := ()) (a := a) _ _ 5 0 _ _ _ mixer_moves le_rfl).trans (mixer_run s)
    rw [ends, byte_eval]
    rcases w.run_mono _ _ (le_over PrunedLedger.ToySizeRuns.P) (lift mixer) _ _ _ 0 with c | c
    · exact c ▸ r
    · generalize World.run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = x at r c; cases x <;> cases c; cases r
end WalkPrivacy.WalkResults
