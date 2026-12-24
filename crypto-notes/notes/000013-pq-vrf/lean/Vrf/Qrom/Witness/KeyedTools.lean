import Vrf.Qrom.Witness.KeyedClaims
import Vrf.Qrom.Proof.Keyed.Glue
/-! # Tools for the small games -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Vrf.Qrom.Keyed.Witness
open Classical Common
open Quantum hiding mean mean_mul mean_const mean_map mean_bind
open scoped ENNReal

theorem parts : Parts := fun _ _ _ _ _ _ _ _ _ => by simp [Bad, part, Fin.exists_fin_succ]
theorem Case.refutes {q d h b Q ε η real ideal} (c : Case q d h b Q ε η real ideal ∅) {bound}
    (lt : bound q d h b Q ε η < |real - ideal|) : ¬ Within bound := fun W => by
  obtain ⟨K, Sec, T, G, α, M, U, RG, _, _, _, ν, test, E, a, A, V, c1, c2, c3, c4, c5, -, e1, e2, e3⟩ := c
  have := W K Sec T G α M U RG ν test E a A q d h b Q ε η V c1 c2 c3 c4 c5
  simp only [parts _ _ _ ν] at this
  simp only [Set.mem_empty_iff_false, not_false_eq_true, true_and] at e3
  rw [e1, e2, e3] at this
  linarith
section
variable {K Sec T α : Type} {M : K → Type} {U : T → Type} [Fintype K] [∀ k, Fintype (M k)] [∀ k, AddCommGroup (M k)]
  (ν : PMF Sec) (test : Option Sec → (x : T) → U x)
abbrev none₀ : Empty → Type := fun _ => Unit
abbrev host₀ (real : Bool) (P : Fam M) (s : Sec) := ans (RG := none₀) (σ := Unit) test (fun _ _ => .pure ((), ())) real P s
theorem mean_game {G σ : Type} {RG : G → Type} (g : (x : G) → σ → PMF (RG x × σ)) (w : σ) (real)
    (p : Prog (Call M Sec T G) (Call.Reply U RG) α) (φ : (α × Sec × Log M Sec) → ℝ≥0∞) :
    mean (lawWith g (game ν test real p) w) (fun r => φ r.1) = mean ν fun s => mean (unif (Fam M)) fun P =>
      mean (lawWith (ans test g real P s) p ([], w)) fun r => φ (r.1, s, r.2.1) := by
  show mean (lawWith _ (sample ν >>= _) _) _ = _
  rw [mean_lawWith_sample_seq]
  refine congrArg _ (funext fun s => ?_)
  show mean (lawWith _ (sample _ >>= _) _) _ = _
  rw [mean_lawWith_sample_seq]
  refine congrArg _ (funext fun P => ?_)
  show mean (lawWith _ (Prog.serve _ _ _ >>= _) _) _ = _
  rw [mean_lawWith_seq, mean_lawWith_serve, under_host]
  simp only [mean_lawWith_pure]
theorem chance_closed (real) (p : Prog (Call M Sec T Empty) (Call.Reply U none₀) α) (V) :
    chance ν test Env.closed real p V = (mean ν fun s => mean (unif (Fam M)) fun P =>
      mean (lawWith (host₀ test real P s) p ([], ())) fun r => ind (V (r.1, s, r.2.1))).toReal := by
  rw [chance_eq, wt]
  exact congrArg _ ((Env.mean_law _ _ _).trans ((mean_pure () _).trans (mean_game ν test _ _ real p fun r => ind (V r))))
end

variable {m : ℕ}
abbrev Z (m : ℕ) := ZMod (m + 1)
abbrev Blocks (m : ℕ) : Unit → Type := fun _ => Z m
abbrev C (m : ℕ) := Call (Blocks m) (Z m) Empty Empty
abbrev Rp (m : ℕ) : C m → Type := Call.Reply none₀ none₀
abbrev noTest (m : ℕ) : Option (Z m) → (x : Empty) → none₀ x := fun _ _ => ()
abbrev req (z lam : Z m → Z m) : Req (Blocks m) (Z m) := { key := (), z, lam }
theorem point (c : Z m) : mean (unif (Z m)) (fun y => ind (y = c)) = ((m : ℝ≥0∞) + 1)⁻¹ := by
  rw [mean_ind_eq, unif_apply, ZMod.card]; simp
theorem hit1 {_ : Fintype (Fin 1 → Z m)} {_ : Nonempty (Fin 1 → Z m)} (A : Prop) (c : Z m) :
    mean (unif (Fin 1 → Z m)) (fun y => ind (A ∧ y 0 = c)) = ind A * ((m : ℝ≥0∞) + 1)⁻¹ := by
  simp only [ind_and, mean_mul]
  rw [← point c, ← mean_unif_congr (Equiv.funUnique (Fin 1) (Z m))]; rfl
theorem hit2 {_ : Fintype (Fin 2 → Z m)} {_ : Nonempty (Fin 2 → Z m)} :
    mean (unif (Fin 2 → Z m)) (fun y => ind (y 0 = y 1)) = ((m : ℝ≥0∞) + 1)⁻¹ := by
  refine (mean_unif_congr (piFinTwoEquiv fun _ => Z m) fun y => ind (y.1 = y.2)).trans ?_
  rw [mean_unif_prod]
  rw [mean_comm]
  simp only [point, mean_const]
theorem load {f : Z m → Z m} (hf : f.Injective) (a : Sigma (Blocks m)) :
    ((unif (Z m)).map (fun s => (⟨(), f s⟩ : Sigma (Blocks m))) a).toReal ≤ 1 / (m + 1) := by
  rw [← mean_ind_eq, mean_map]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((mean_unif_set {s | (⟨(), f s⟩ : Sigma (Blocks m)) = a} 1 ?_).trans (le_of_eq ?_))
  · exact Set.encard_le_one_iff.2 fun s s' e e' => hf (eq_of_heq (Sigma.mk.inj (e.trans e'.symm)).2)
  · rw [ZMod.card, ENNReal.ofReal_div_of_pos (by positivity), ← Nat.cast_succ, ENNReal.ofReal_natCast]; simp

/-- One batch, and then a tree whose output on the family P is the set out P y of secrets. -/
theorem toy {S : Regs} {ψ : S.Basis → ℂ} (hψ : mass ψ = 1) {n} (c : Fin n → Req (Blocks m) (Z m))
    (k : (∀ i, Blocks m (c i).key) → Tree S (C m) (Rp m) (Z m → Prop)) (out : Fam (Blocks m) → (Fin n → Z m) → Z m → Prop)
    (law : ∀ real P s y u, lawWith (host₀ (noTest m) real P s) ((k y).shadow ψ) u = .pure (out P y, u))
    {q d h Q ε} (hε : 0 ≤ ε) (caps : ∀ y, (k y).Caps Call.counted (Law.Plain (Call.oracle fun _ => false) · 1) q d h)
    (calls : ∀ y, Law.Calls Call.batch (k y).skel 0) {real ideal : ℝ} {skip : Set (Fin 4)}
    (e1 : ∀ p : PMF (Fam (Blocks m)), (mean (unif (Z m)) fun s => mean p fun P =>
      ind (out P (fun i => (c i).turn s (P _ ((c i).z s)) + (c i).lam s) s)).toReal = real)
    (e2 : ∀ (p : PMF (Fam (Blocks m))) (_ : Fintype (Fin n → Z m)) (_ : Nonempty (Fin n → Z m)),
      (mean (unif (Z m)) fun s => mean p fun P => mean (unif (Fin n → Z m)) fun y => ind (out P y s)).toReal = ideal)
    (e3 : ∀ s y, ∀ i ∉ skip, ¬ part (unif (Z m)) Q ε s (Log.push [] c y) i) : Case q d h 1 Q ε 0 real ideal skip := by
  have val (b P s) (φ : ((Z m → Prop) × Log (Blocks m) (Z m) × Unit) → ℝ≥0∞) :
      mean (lawWith (host₀ (noTest m) b P s) ((Tree.ask (.keyed n c) k).shadow ψ) ([], ())) φ =
      mean (if b then .pure fun i => (c i).turn s (P _ ((c i).z s)) + (c i).lam s else unif (∀ i, Blocks m (c i).key)) fun y =>
        φ (out P y, Log.push [] c y, ()) := by
    refine (Common.mean_bind _ _ _).trans ((Common.mean_map _ _ _).trans (congrArg _ (funext fun y => ?_)))
    exact (congrArg (mean · φ) (law b P s y _)).trans (mean_pure _ _)
  refine ⟨Unit, Z m, Empty, Empty, Z m → Prop, Blocks m, none₀, none₀, inferInstance, inferInstance, inferInstance, unif _, noTest m,
    Env.closed, fun _ => false, ⟨S, ψ, fun _ => .ask (.keyed n c) k⟩, fun r => r.1 r.2.1, Lifting.tabled_fixed _ _, hε, nofun,
    ⟨hψ, fun _ => ⟨Nat.zero_le _, caps⟩⟩, ⟨le_rfl, calls⟩, fun _ u => absurd u.1 (show ¬ 1 ≤ 0 by decide), ?_, ?_, ?_⟩ <;>
    rw [chance_closed] <;> simp only [Attacker.shadow, val]
  · simp only [if_true, mean_pure]; exact e1 _
  · simp only [Bool.false_eq_true, if_false]; exact e2 _ _ inferInstance
  · simp only [fun s y => ind_neg (show ¬ ∃ i ∉ skip, part (unif (Z m)) Q ε s (Log.push [] c y) i from
      fun ⟨i, a, b⟩ => e3 s y i a b), mean_const, ENNReal.toReal_zero]
end Vrf.Qrom.Keyed.Witness
